import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s25351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080949679992307736) (lf 57349) (lf 57349)) (node (lf 15302197380) (lf 6789068428839538032652) (lf 15302197380) (lf 15302197380)) (node (lf 64327135158293) (lf 909828284765110320) (lf 64327135158293) (lf 64327135158293)) (lf 2105473)) (node (node (lf 11342520455) (lf 783712100559470620) (lf 11342520455) (lf 11342520455)) (node (lf 62125695639569) (lf 9002947933666353479692) (lf 62125695639569) (lf 62125695639569)) (node (lf 193522637078560) (lf 7748515314347014651954) (lf 193522637078560) (lf 193522637078560)) (lf 3309875)) (node (node (lf 114908697059469) (lf 117655797940276) (lf 114908697059469) (lf 114908697059469)) (node (lf 94905178124558541550600218) (lf 7453367392674450538516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389501029) (lf 1098986069003108412) (lf 8389501029) (lf 8389501029)) (lf 3260781)) (node (node (lf 1946378251) (lf 7453250292487068925960) (lf 1946378251) (lf 1946378251)) (node (lf 5436432453) (lf 7674755353052736733222) (lf 5436432453) (lf 5436432453)) (node (lf 134706416615636) (lf 1098992666073170000) (lf 134706416615636) (lf 134706416615636)) (lf 1135020368882270286))) (node (node (node (lf 1597579) (lf 954858784151683096) (lf 1597579) (lf 1597579)) (node (lf 1035923583082487942) (lf 765688909715030028) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 990909030104334484) (lf 909834881834975280) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326211)) (node (node (lf 11476885643) (lf 963856090218020892) (lf 11476885643) (lf 11476885643)) (node (lf 133053390676114) (lf 6789167512429386874900) (lf 133053390676114) (lf 133053390676114)) (node (lf 1925315) (lf 7748569357542543196210) (lf 1925315) (lf 1925315)) (lf 3195205)) (node (node (lf 5570453523) (lf 9298239990318203011150) (lf 5570453523) (lf 5570453523)) (node (lf 2097336) (lf 9002947938064399990804) (lf 2097336) (lf 2097336)) (node (lf 8855513644349823500462) (lf 14764834876) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869)) (node (node (lf 33537050976269) (lf 7305712368694143107080) (lf 33537050976269) (lf 33537050976269)) (node (lf 12322920481182758518798) (lf 93465468076074) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8121131113) (lf 927820693310210064))) (node (node (node (lf 13221601413) (lf 1080963973643681816) (lf 13221601413) (lf 13221601413)) (node (lf 11342766217) (lf 9002812825677532119052) (lf 11342766217) (lf 11342766217)) (node (lf 8120885273) (lf 1098989367538040880) (lf 8120885273) (lf 8120885273)) (lf 3277077)) (node (node (lf 10537279629) (lf 8855392010868080934952) (lf 10537279629) (lf 10537279629)) (node (lf 93696104730989123407855638) (lf 120956211560468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047274567) (lf 1098979471933276216) (lf 7047274567) (lf 7047274567)) (lf 3490127)) (node (node (lf 46731190542357) (lf 6789032397843495747592) (lf 46731190542357) (lf 46731190542357)) (node (lf 1026937276495052932) (lf 91263492030502) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140753663541456) (lf 945863681135755332) (lf 140753663541456) (lf 140753663541456)) (lf 107214866432024)) (node (node (lf 990878240020267148) (lf 828737105475076104) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 62127843434513) (lf 7674728333653995716650) (lf 62127843434513) (lf 62127843434513)) (lf 16846315707) (lf 783705508053106704))) (node (node (node (lf 11208417415) (lf 1080980466318344216) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 7453367388276404027404) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 828760191998033970) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309863)) (node (node (lf 13892706439) (lf 954858786567913518) (lf 13892706439) (lf 13892706439)) (node (lf 31339772715033) (lf 7453313349478921994260) (lf 31339772715033) (lf 31339772715033)) (node (lf 13282196226605860028456) (lf 936849884542795832) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3473761)) (node (node (lf 3691192343) (lf 666607518889443336) (lf 3691192343) (lf 3691192343)) (node (lf 13960265924) (lf 828753597881057318) (lf 13960265924) (lf 13960265924)) (node (lf 2007157) (lf 936859780147445834) (lf 2007157) (lf 2007157)) (lf 107214061633582)) (node (node (lf 1318945) (lf 9002893888271801679880) (lf 1318945) (lf 1318945)) (node (lf 133605092925651) (lf 93465736970282) (lf 133605092925651) (lf 133605092925651)) (lf 139105000128732) (lf 954842293893496848)))) (node (node (node (node (lf 155655) (lf 92362466721816) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 666609717644263436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 64327135043605) (lf 101162049536048) (lf 64327135043605) (lf 64327135043605)) (lf 8658034801)) (node (node (lf 11342585993) (lf 85769960456220) (lf 11342585993) (lf 11342585993)) (node (lf 1466419) (lf 120955675181068) (lf 1466419) (lf 1466419)) (node (lf 942183) (lf 9002893911361545863218) (lf 942183) (lf 942183)) (lf 3408183)) (node (node (lf 114909770817677) (lf 1135039055815114804) (lf 114909770817677) (lf 114909770817677)) (node (lf 137451504287898) (lf 882786897804951572) (lf 137451504287898) (lf 137451504287898)) (node (lf 7584211023) (lf 936859778536783932) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 10537361555) (lf 828737101985349640) (lf 10537361555) (lf 10537361555)) (node (lf 5033730061) (lf 936839988938145830) (lf 5033730061) (lf 5033730061)) (node (lf 8121147479) (lf 115455969525842) (lf 8121147479) (lf 8121147479)) (lf 1135026965952036954))) (node (node (node (lf 872488965) (lf 95665565057048) (lf 872488965) (lf 872488965)) (node (lf 31339370061863) (lf 882782497342357516) (lf 31339370061863) (lf 31339370061863)) (node (lf 1761367) (lf 107759119401008) (lf 1761367) (lf 1761367)) (lf 3227913)) (node (node (lf 1155085) (lf 1134992876326813724) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 7674611227969055965204) (lf 64325255864371) (lf 64325255864371)) (node (lf 7315726437) (lf 9002947954557074407474) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 14161191059) (lf 1135023662652391508) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 9002956945263654748180) (lf 565315) (lf 565315)) (node (lf 62129722695761) (lf 891820485338775620) (lf 62129722695761) (lf 62129722695761)) (lf 3383707)) (node (node (lf 10478020867438799962124) (lf 990889783683596296) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 131405666967751) (lf 7453286339975785627690) (lf 131405666967751) (lf 131405666967751)) (lf 113643749955258445950943288) (lf 1080943082922508304))) (node (node (node (lf 1105927) (lf 963872580610506776) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 7453313345080875483148) (lf 1400875) (lf 1400875)) (node (lf 1549304248285167640) (lf 114356457701424) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3375389)) (node (node (lf 1140973579) (lf 1080956277599633448) (lf 1140973579) (lf 1140973579)) (node (lf 101717107957911) (lf 6789203541226405904404) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040911047) (lf 7748515317645549535288) (lf 16040911047) (lf 16040911047)) (lf 3293523)) (node (node (lf 83418980840616371656237074) (lf 7674476113383164837896) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12027736546106338197510) (lf 945847186716229670) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852679219) (lf 1098999268511744068) (lf 7852679219) (lf 7852679219)) (lf 119859854393368)) (node (node (lf 221207) (lf 909801896486076424) (lf 221207) (lf 221207)) (node (lf 7583965201) (lf 7674755355251759988778) (lf 7583965201) (lf 7583965201)) (lf 2072701) (lf 954842291477315600))) (node (node (node (lf 1122313) (lf 117655797940248) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 882782500026875916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 139103053766869) (lf 828760194950823986) (lf 139103053766869) (lf 139103053766869)) (lf 3195179)) (node (node (lf 26939175854093) (lf 1080959576134516782) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524279119913) (lf 828743702276407316) (lf 66524279119913) (lf 66524279119913)) (node (lf 7181262891) (lf 9002956965054864048184) (lf 7181262891) (lf 7181262891)) (lf 3162467)) (node (node (lf 12282159239) (lf 6789149491433807593480) (lf 12282159239) (lf 12282159239)) (node (lf 13960249480) (lf 891803990382575654) (lf 13960249480) (lf 13960249480)) (node (lf 66528305913909) (lf 120959835897930) (lf 66528305913909) (lf 66528305913909)) (lf 131954482479156)) (node (node (lf 2214797329) (lf 909801898767892488) (lf 2214797329) (lf 2214797329)) (node (lf 133604958691475) (lf 882803388063301680) (lf 133604958691475) (lf 133604958691475)) (lf 1007727) (lf 981863891657768976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963862685005709336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 6789149493632830849036) (lf 100617059377319) (lf 100617059377319)) (node (lf 134704470319301) (lf 108856349261872) (lf 134704470319301) (lf 134704470319301)) (lf 2105597)) (node (node (lf 5033271307) (lf 8855274910680699322396) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 747678905225494548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1892581) (lf 990900781618610226) (lf 1892581) (lf 1892581)) (lf 3326265)) (node (node (lf 936836693155233932) (lf 1135007169977974838) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 68723570860061) (lf 9002902902068126203924) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175194343) (lf 945870276460675132) (lf 16175194343) (lf 16175194343)) (lf 3277173)) (node (node (lf 12550627475) (lf 909801896485978120) (lf 12550627475) (lf 12550627475)) (node (lf 7315529741) (lf 120957419978790) (lf 7315529741) (lf 7315529741)) (node (lf 7986667575) (lf 134155183489128) (lf 7986667575) (lf 7986667575)) (lf 1135039060579942512))) (node (node (node (lf 4630618117) (lf 113254932578328) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 945832893065068556) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568553951430) (lf 936857579513495600) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244301)) (node (node (lf 1946296333) (lf 819747494782468136) (lf 1946296333) (lf 1946296333)) (node (lf 33538930286613) (lf 801722100888240148) (lf 33538930286613) (lf 33538930286613)) (node (lf 7315693637) (lf 120958225285170) (lf 7315693637) (lf 7315693637)) (lf 3293511)) (node (node (lf 14161240211) (lf 1135039055815180400) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 81371109064724) (lf 1614019) (lf 1614019)) (node (lf 111225898279995991999184976) (lf 909834884116725828) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 79172890550288)) (node (node (lf 121506572230805) (lf 828737102253850632) (lf 121506572230805) (lf 121506572230805)) (node (lf 8781650092566125265038) (lf 7453313361573549899818) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389615707) (lf 7600761199080276983824))) (node (node (node (lf 4764803079) (lf 954876376337989656) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 828739304229896204) (lf 11745452171) (lf 11745452171)) (node (lf 12765696388194831515674) (lf 115455969345584) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522845)) (node (node (lf 5301985295) (lf 954858784151732270) (lf 5301985295) (lf 5301985295)) (node (lf 1107986675685277862) (lf 7674647256766074994708) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15503777959) (lf 9002893914660080746552) (lf 15503777959) (lf 15503777959)) (lf 3359067)) (node (node (lf 117108525670547) (lf 6124985639985762959368) (lf 117108525670547) (lf 117108525670547)) (node (lf 13893165191) (lf 1098969576328527910) (lf 13893165191) (lf 13893165191)) (node (lf 16443662547) (lf 909835983359918150) (lf 16443662547) (lf 16443662547)) (lf 13087211544)) (node (node (lf 1319067) (lf 74773770502152) (lf 1319067) (lf 1319067)) (node (lf 131955422773392) (lf 909820590465564714) (lf 131955422773392) (lf 131955422773392)) (lf 14020102025499227619388) (lf 7822239221555506102288))) (node (node (node (lf 79790579942186610048679940) (lf 1135026961187029016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131403384971431) (lf 990902978091761676) (lf 131403384971431) (lf 131403384971431)) (node (lf 138553297944788) (lf 891810587452342322) (lf 138553297944788) (lf 138553297944788)) (lf 3326251)) (node (node (lf 44533509398541) (lf 1135007169977434164) (lf 44533509398541) (lf 44533509398541)) (node (lf 11511308765289750265880) (lf 891794094777925652) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16846250155) (lf 101162318364728) (lf 16846250155) (lf 16846250155)) (lf 3342691)) (node (node (lf 1677910037) (lf 7748380183268449107976) (lf 1677910037) (lf 1677910037)) (node (lf 99740291233317385788735498) (lf 91266444918822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 112434676557187077582258228) (lf 1098989367538319434) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 138551552344116)) (node (node (lf 1319069) (lf 9002947931467330224136) (lf 1319069) (lf 1319069)) (node (lf 8929206032956583854226) (lf 945853783786012720) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2105591) (lf 756690501989793816)))) (node (node (node (node (lf 1597573) (lf 95661001654296) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 747674510937079820) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510330671253) (lf 14764441648) (lf 121510330671253) (lf 121510330671253)) (lf 3195139)) (node (node (lf 11476770955) (lf 8855392004271011168284) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 7674593213570546450452) (lf 133603213598867) (lf 133603213598867)) (node (lf 1925351) (lf 7748542335944778924082) (lf 1925351) (lf 1925351)) (lf 3178813)) (node (node (lf 1543675923) (lf 9298239979323086733370) (lf 1543675923) (lf 1543675923)) (node (lf 516151) (lf 909808495837659156) (lf 516151) (lf 516151)) (node (lf 16040943791) (lf 1098992666072973372) (lf 16040943791) (lf 16040943791)) (lf 3449251)) (node (node (lf 14698373275) (lf 74773770403848) (lf 14698373275) (lf 14698373275)) (node (lf 1495254455284170764) (lf 1098969576329019430) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 16577781943) (lf 783705503086870544))) (node (node (node (lf 1122437) (lf 131948911951896) (lf 1122437) (lf 1122437)) (node (lf 57728185999369) (lf 1098955282677366796) (lf 57728185999369) (lf 57728185999369)) (node (lf 9076798001593970114710) (lf 936859778536783920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375377)) (node (node (lf 9731940491) (lf 92367030222888) (lf 9731940491) (lf 9731940491)) (node (lf 11363716799950966136882) (lf 891794094777827348) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1876165) (lf 1098976173398753330) (lf 1876165) (lf 1876165)) (lf 3375437)) (node (node (lf 15944596496403) (lf 107759119401023) (lf 15944596496403) (lf 15944596496403)) (node (lf 1613893) (lf 7453250308979743342630) (lf 1613893) (lf 1613893)) (node (lf 111225898279994892218925104) (lf 936856481880997956) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 107214061027352)) (node (node (lf 121506572181645) (lf 7674674271766769500168) (lf 121506572181645) (lf 121506572181645)) (node (lf 7583965263) (lf 120957688053802) (lf 7583965263) (lf 7583965263)) (lf 16980599019) (lf 756683905725431824))) (node (node (node (lf 11208302727) (lf 113257751363608) (lf 11208302727) (lf 11208302727)) (node (lf 15771984011) (lf 909804095509331980) (lf 15771984011) (lf 15771984011)) (node (lf 138003542139083) (lf 134155183489072) (lf 138003542139083) (lf 138003542139083)) (lf 3490079)) (node (node (lf 13892722831) (lf 819750797746552878) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 9002812830075578630164) (lf 1515577) (lf 1515577)) (node (lf 13282196226605860044900) (lf 990902981044551736) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3318163)) (node (node (lf 116558232961156) (lf 666607515668217864) (lf 116558232961156) (lf 116558232961156)) (node (lf 14027382981) (lf 801732000116785190) (lf 14027382981) (lf 14027382981)) (node (lf 16846315731) (lf 108858899759174) (lf 16846315731) (lf 16846315731)) (lf 878304192388087836)) (node (node (lf 1269911) (lf 7674728314962298044424) (lf 1269911) (lf 1269911)) (node (lf 102157552558725185994768402) (lf 936842188229836842) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 141304224719069) (lf 837748703581650960))) (node (node (node (lf 9740061028098951421958) (lf 756690502795198492) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 130853629116558) (lf 7748569336651822268428) (lf 130853629116558) (lf 130853629116558)) (node (lf 138553297895580) (lf 1098976173398392882) (lf 138553297895580) (lf 138553297895580)) (lf 3244337)) (node (node (lf 82209907429036952849072140) (lf 113257751363636) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33539064487979) (lf 120956211658772) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389501035) (lf 936856480001851452) (lf 8389501035) (lf 8389501035)) (lf 3309929)) (node (node (lf 3825410057) (lf 9002758780282980319240) (lf 3825410057) (lf 3825410057)) (node (lf 981897982089117834) (lf 7748515307749944885286) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104664576213) (lf 120960238551120) (lf 139104664576213) (lf 139104664576213)) (lf 1135014320695902262)) (node (node (lf 417827) (lf 74774039298056) (lf 417827) (lf 417827)) (node (lf 7852433491) (lf 1098976173398310960) (lf 7852433491) (lf 7852433491)) (lf 2056431) (lf 927827290380009496))))) (node (node (node (node (node (lf 155653) (lf 85769960259608) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 666609714691473420) (lf 1368103) (lf 1368103)) (node (lf 7852433477) (lf 936849882931986480) (lf 7852433477) (lf 7852433477)) (lf 8658067577)) (node (node (lf 92918464454789) (lf 783712105122873372) (lf 92918464454789) (lf 92918464454789)) (node (lf 1369155862660497448) (lf 945832894541742092) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 843877) (lf 990899682106966066) (lf 843877) (lf 843877)) (lf 3375413)) (node (node (lf 114908697059465) (lf 1080983764853276724) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816351084699) (lf 7674728321559367811092) (lf 102816351084699) (lf 102816351084699)) (node (lf 13429788193594314408036) (lf 936857579513495612) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3285391)) (node (node (lf 3959660571) (lf 765686710423339016) (lf 3959660571) (lf 3959660571)) (node (lf 7315529803) (lf 909818391173873702) (lf 7315529803) (lf 7315529803)) (node (lf 1135041812513980628) (lf 1098992666073202768) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 116561319755860))) (node (node (node (lf 1597587) (lf 963865983540641816) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999046) (lf 801717702841729036) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1098999269653364884) (lf 936856480001851440) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3350935)) (node (node (lf 13624369291) (lf 981870488727535644) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376620322962) (lf 765693304540315668) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1990851) (lf 990906279176831026) (lf 1990851) (lf 1990851)) (lf 3227973)) (node (node (lf 10134659219) (lf 1135020364117508174) (lf 10134659219) (lf 10134659219)) (node (lf 17181376672) (lf 990907376675209236) (lf 17181376672) (lf 17181376672)) (node (lf 1974385) (lf 134155183489084) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 85835946946058649289785356) (lf 7453286321284087955464) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 114912858300615) (lf 1098971775351783466) (lf 114912858300615) (lf 114912858300615)) (lf 66528306077753) (lf 954842291477086224))) (node (node (node (lf 1220741) (lf 100063611633688) (lf 1220741) (lf 1220741)) (node (lf 101716168335497) (lf 828739301277106188) (lf 101716168335497) (lf 101716168335497)) (node (lf 991317) (lf 945870276460675120) (lf 991317) (lf 991317)) (lf 3293461)) (node (node (lf 10537246853) (lf 954855488033030184) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 81370840170516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047274535) (lf 7305793459875714990136) (lf 7047274535) (lf 7047274535)) (lf 3162451)) (node (node (lf 46732801155093) (lf 630578718649188360) (lf 46732801155093) (lf 46732801155093)) (node (lf 1630279) (lf 882796790993518630) (lf 1630279) (lf 1630279)) (node (lf 17181843664) (lf 9002956971651933814852) (lf 17181843664) (lf 17181843664)) (lf 113262784528408)) (node (node (lf 990879889489035404) (lf 9002839845076273135624) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 925777) (lf 882798992432857130) (lf 925777) (lf 925777)) (lf 16846250203) (lf 9297942718657935556624))) (node (node (node (lf 13355901063) (lf 116556286296088) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349415) (lf 7674728317161321299980) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029675162) (lf 7231952437086679138354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326247)) (node (node (lf 13892968591) (lf 963865985822670894) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136297) (lf 7674674278363839266836) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925227) (lf 936849884811231288) (lf 1925227) (lf 1925227)) (lf 3490145)) (node (node (lf 5838921751) (lf 9002677715489687502856) (lf 5838921751) (lf 5838921751)) (node (lf 114362498449544) (lf 828753598149492774) (lf 114362498449544) (lf 114362498449544)) (node (lf 68727597867109) (lf 936859780415881290) (lf 68727597867109) (lf 68727597867109)) (lf 107214597963828)) (node (node (lf 2214830105) (lf 891787499989942280) (lf 2214830105) (lf 2214830105)) (node (lf 118211795902611) (lf 1098971775352274986) (lf 118211795902611) (lf 118211795902611)) (lf 140754468896988) (lf 9298113855443775946768)))) (node (node (node (node (lf 286727) (lf 819747494782369816) (lf 286727) (lf 286727)) (node (lf 88859811120685952419553314) (lf 666609717912698892) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 121510330785989) (lf 101162317971504) (lf 121510330785989) (lf 121510330785989)) (lf 1056889)) (node (node (lf 756683911430455428) (lf 1134992876326256668) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32439284441139) (lf 76973062553612) (lf 32439284441139) (lf 32439284441139)) (node (lf 942187) (lf 7453376416366379712562) (lf 942187) (lf 942187)) (lf 3424567)) (node (node (lf 114909770817673) (lf 138546787582004) (lf 114909770817673) (lf 114909770817673)) (node (lf 137451504222362) (lf 882786898073387028) (lf 137451504222362) (lf 137451504222362)) (node (lf 7584210991) (lf 120959835652156) (lf 7584210991) (lf 7584210991)) (lf 3506545)) (node (node (lf 10537361547) (lf 74770817613832) (lf 10537361547) (lf 10537361547)) (node (lf 7315480589) (lf 936839989206581286) (lf 7315480589) (lf 7315480589)) (node (lf 8121147447) (lf 1098993765584797778) (lf 8121147447) (lf 8121147447)) (lf 131949449314339))) (node (node (node (lf 1409359877) (lf 1135002771930857496) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 891789696731316236) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151175) (lf 107759387836464) (lf 5839151175) (lf 5839151175)) (lf 3260681)) (node (node (lf 15944059559947) (lf 783718697629237288) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538661834773) (lf 765693307493105684) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852597349) (lf 990907378688475186) (lf 7852597349) (lf 7852597349)) (lf 3162439)) (node (node (lf 12013723795) (lf 1080981566367072342) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 120956212019220) (lf 581699) (lf 581699)) (node (lf 62129722695729) (lf 7674755369545411149892) (lf 62129722695729) (lf 62129722695729)) (lf 3441023)) (node (node (lf 10478020865789331144716) (lf 801715507442368520) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 114912858267791) (lf 7674647268860702900266) (lf 114912858267791) (lf 114912858267791)) (lf 2056315) (lf 79172890460176))) (node (node (node (lf 1006706695) (lf 1080966172666970136) (lf 1006706695) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 7674674273965792755724) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794139) (lf 1098992666072973360) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 1140973575) (lf 1134999473396580392) (lf 1140973575) (lf 1140973575)) (node (lf 101717107859607) (lf 801722101559345172) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040911015) (lf 990899682509619256) (lf 16040911015) (lf 16040911015)) (lf 3342675)) (node (node (lf 83418980840614172431630340) (lf 990868892962357256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12027736550504384708614) (lf 120957419520038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7718199347) (lf 107759388131396) (lf 7718199347) (lf 7718199347)) (lf 131948911812632)) (node (node (lf 221199) (lf 936823494652952584) (lf 221199) (lf 221199)) (node (lf 16174948559) (lf 7748542331546732412970) (lf 16174948559) (lf 16174948559)) (lf 68727732084845) (lf 1080943082922737680))) (node (node (node (lf 13745036271623) (lf 1135024762163740696) (lf 13745036271623) (lf 13745036271623)) (node (lf 91277957943850287122137102) (lf 9002893890470824935436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510733455517) (lf 828760195219259442) (lf 121510733455517) (lf 121510733455517)) (lf 3244331)) (node (node (lf 26939175854089) (lf 1135002771931463726) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524279119897) (lf 828743702544842772) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040943819) (lf 120958627938360) (lf 16040943819) (lf 16040943819)) (lf 3195235)) (node (node (lf 14429642887) (lf 747672308961034248) (lf 14429642887) (lf 14429642887)) (node (lf 1663051) (lf 909818389160493094) (lf 1663051) (lf 1663051)) (node (lf 68727329300533) (lf 120959835930698) (lf 68727329300533) (lf 68727329300533)) (lf 8053489699)) (node (node (lf 270361) (lf 990906276358258696) (lf 270361) (lf 270361)) (node (lf 120410953375891) (lf 891810587452260400) (lf 120410953375891) (lf 120410953375891)) (lf 974959) (lf 1080943083460100112)))) (node (node (node (node (lf 1106053) (lf 1080956277062172696) (lf 1106053) (lf 1106053)) (node (lf 96218610196615) (lf 7231871351402665394188) (lf 96218610196615) (lf 96218610196615)) (node (lf 117112149942421) (lf 111055640952880) (lf 117112149942421) (lf 117112149942421)) (lf 2105585)) (node (node (lf 5033517067) (lf 837755300651417628) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 6789149498030877360148) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1925349) (lf 891810589734125618) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 936836693155233928) (lf 954865383637680186) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723570810909) (lf 7674755343157132083220) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175194319) (lf 120960238354492) (lf 16175194319) (lf 16175194319)) (lf 3309941)) (node (node (lf 14698111123) (lf 936823494652854280) (lf 14698111123) (lf 14698111123)) (node (lf 7315431437) (lf 120957420011558) (lf 7315431437) (lf 7315431437)) (node (lf 16577880279) (lf 134155183489132) (lf 16577880279) (lf 16577880279)) (lf 138551552344184))) (node (node (node (lf 4630683653) (lf 116553870114840) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 120955674689548) (lf 31339370061833) (lf 31339370061833)) (node (lf 999917328870719638) (lf 120959567183920) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260685)) (node (node (lf 1946263557) (lf 837761893560385576) (lf 1946263557) (lf 1946263557)) (node (lf 64325524332597) (lf 828743699055116308) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852564549) (lf 120958225317938) (lf 7852564549) (lf 7852564549)) (lf 3342663)) (node (node (lf 14161436819) (lf 7248273456) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 1098959680724336660) (lf 1630403) (lf 1630403)) (node (lf 111225344864161882050265136) (lf 9002920942854914785348) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 79172890812432)) (node (node (lf 121506572230797) (lf 7231952413996934955016) (lf 121506572230797) (lf 121506572230797)) (node (lf 8781650092016033906830) (lf 7674674290458467172394) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389615675) (lf 7822122127965194256400))) (node (node (node (lf 4765048839) (lf 963883575726948376) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 828739304498331660) (lf 15772016811) (lf 15772016811)) (node (lf 121510733439179) (lf 1098993765584617520) (lf 121510733439179) (lf 121510733439179)) (lf 3359007)) (node (node (lf 9731956875) (lf 1080959575597154350) (lf 9731956875) (lf 9731956875)) (node (lf 1107986675685277846) (lf 7748434233061047418900) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1108016365720617126) (lf 891813888537444408) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391835)) (node (node (lf 117108525670533) (lf 666607514862911496) (lf 117108525670533) (lf 117108525670533)) (node (lf 15503909063) (lf 7231925408891845099558) (lf 15503909063) (lf 15503909063)) (node (lf 16443662515) (lf 936857581124190278) (lf 16443662515) (lf 16443662515)) (lf 138551552344088)) (node (node (lf 1319063) (lf 74774038937608) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 9002920928561263624234) (lf 1728595) (lf 1728595)) (lf 14020102025499227553852) (lf 819734305072136208))) (node (node (node (lf 9739988966106397196292) (lf 131949449314328) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218677297294) (lf 909804097522712588) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510666338460) (lf 936846584397135922) (lf 121510666338460) (lf 121510666338460)) (lf 3359023)) (node (node (lf 26940249612297) (lf 1080966172666970164) (lf 26940249612297) (lf 26940249612297)) (node (lf 12416639145) (lf 909808493555843092) (lf 12416639145) (lf 12416639145)) (node (lf 15772246187) (lf 1098979471933636664) (lf 15772246187) (lf 15772246187)) (lf 3178857)) (node (node (lf 31337759285257) (lf 990883186613731336) (lf 31337759285257) (lf 31337759285257)) (node (lf 129207314800843) (lf 91266713354278) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434528969722038816768052) (lf 990907380701741136) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 878304194132918326)) (node (node (lf 1319057) (lf 945830695518486536) (lf 1319057) (lf 1319057)) (node (lf 8929206034056095482002) (lf 120958224842800) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105583) (lf 783712100156669976)))) (node (node (node (node (lf 1138823) (lf 819750793317302296) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 747674511205515276) (lf 127005875364007) (lf 127005875364007)) (node (lf 134705007206549) (lf 6979813424) (lf 134705007206549) (lf 134705007206549)) (lf 3219847)) (node (node (lf 13624254603) (lf 954848890963263516) (lf 13624254603) (lf 13624254603)) (node (lf 102266796662930) (lf 747678908983590932) (lf 102266796662930) (lf 102266796662930)) (node (lf 1990887) (lf 990902980641898546) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 1812111379) (lf 1135009369001230394) (lf 1812111379) (lf 1812111379)) (node (lf 516143) (lf 9002920916466635718676) (lf 516143) (lf 516143)) (node (lf 16040911055) (lf 120960372588604) (lf 16040911055) (lf 16040911055)) (lf 3187075)) (node (node (lf 1286173) (lf 74774038839304) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 882798990016774186) (lf 1695823) (lf 1695823)) (lf 16577650871) (lf 79168327057424))) (node (node (node (lf 13221568645) (lf 8053489688) (lf 13221568645) (lf 13221568645)) (node (lf 10920724719606218145800) (lf 6789203536828359393292) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 712789) (lf 120959835652144) (lf 712789) (lf 712789)) (lf 3457297)) (node (node (lf 10537246859) (lf 1134999473396023336) (lf 10537246859) (lf 10537246859)) (node (lf 1499191) (lf 909808493555744788) (lf 1499191) (lf 1499191)) (node (lf 1892455) (lf 1098976173398786098) (lf 1892455) (lf 1892455)) (lf 3391821)) (node (node (lf 29138736029715) (lf 14764834879) (lf 29138736029715) (lf 29138736029715)) (node (lf 11953940565910645915652) (lf 765703203097755686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140753663541456) (lf 9002947964452679057476) (lf 140753663541456) (lf 140753663541456)) (lf 4496719896)) (node (node (lf 720662262378037388) (lf 7748461248061741924360) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5436465169) (lf 93465468174378) (lf 5436465169) (lf 5436465169)) (lf 16980599003) (lf 8855193839290336739344))) (node (node (node (lf 13355786375) (lf 1135020364117164056) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422538) (lf 936825693676208140) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510733373595) (lf 7248609328) (lf 121510733373595) (lf 121510733373595)) (lf 3162407)) (node (node (lf 11745222795) (lf 8855274920576303972398) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813353) (lf 828743699323617300) (lf 31339772813353) (lf 31339772813353)) (node (lf 13282160193960349040680) (lf 909828286778523704) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375457)) (node (node (lf 954848892909928580) (lf 7231790284410349322248) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13356277897) (lf 9002812839971183280166) (lf 13356277897) (lf 13356277897)) (node (lf 16846315699) (lf 1098987168515031110) (lf 16846315699) (lf 16846315699)) (lf 963877533110681628)) (node (node (lf 1269903) (lf 990899679288393736) (lf 1269903) (lf 1269903)) (node (lf 102158438002440724053245970) (lf 9002947950159027896362) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1153060609606975708) (lf 8855364976076177129488))) (node (node (node (lf 9740061028098951421956) (lf 7822176177757792567324) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 26941189333009) (lf 990906276626694156) (lf 26941189333009) (lf 26941189333009)) (node (lf 1827035) (lf 7305793456577180106802) (lf 1827035) (lf 1827035)) (lf 3326257)) (node (node (lf 82209907429036952849072136) (lf 1080980466318344244) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33539064487963) (lf 81370840268820) (lf 33539064487963) (lf 33539064487963)) (node (lf 68727060930661) (lf 120959432949820) (lf 68727060930661) (lf 68727060930661)) (lf 3342697)) (node (node (lf 84626873552489231146975240) (lf 765686706665242632) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1053955576127045770) (lf 882796793409601574) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104664461525) (lf 120960238583888) (lf 139104664461525) (lf 139104664461525)) (lf 107214866939962)) (node (node (lf 1384581) (lf 1098953083654569992) (lf 1384581) (lf 1384581)) (node (lf 5704933397) (lf 101159096746032) (lf 5704933397) (lf 5704933397)) (lf 2023663) (lf 954848888546885656))))) (node (node (node (node (node (lf 286725) (lf 1134992876326060056) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 7231790286609372577804) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704818709) (lf 945857082320945200) (lf 5704818709) (lf 5704818709)) (lf 8658067569)) (node (node (lf 9731907717) (lf 963856087936040988) (lf 9731907717) (lf 9731907717)) (node (lf 11216124826914795094032) (lf 945832894810177548) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 942181) (lf 882803390479368242) (lf 942181) (lf 942181)) (lf 3424565)) (node (node (lf 88520417976457) (lf 119854821228596) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816283967642) (lf 7748515297854340235284) (lf 102816283967642) (lf 102816283967642)) (node (lf 1957999) (lf 120959567183932) (lf 1957999) (lf 1957999)) (lf 3375473)) (node (node (lf 6107144219) (lf 765686710691774472) (lf 6107144219) (lf 6107144219)) (node (lf 5436432397) (lf 909818391442309158) (lf 5436432397) (lf 5436432397)) (node (lf 138554908639444) (lf 120960372768850) (lf 138554908639444) (lf 138554908639444)) (lf 117660831383638))) (node (node (node (lf 873778601320824964) (lf 981880382318559256) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1035927981531652230) (lf 828739301008605196) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1098995421161226388) (lf 945863679390810160) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178761)) (node (node (lf 13624500363) (lf 1080949680529866780) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286643) (lf 7231889370199221420052) (lf 33538930286643) (lf 33538930286643)) (node (lf 1089999768121016514) (lf 936846586007912498) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3260741)) (node (node (lf 10403094675) (lf 963886876543598676) (lf 10403094675) (lf 10403094675)) (node (lf 2097312) (lf 945837292588253204) (lf 2097312) (lf 2097312)) (node (lf 62129856946281) (lf 7248609340) (lf 62129856946281) (lf 62129856946281)) (lf 3506557)) (node (node (lf 10477894764999764770828) (lf 7674647250169005228040) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 131405666967755) (lf 7231925411090868355114) (lf 131405666967755) (lf 131405666967755)) (lf 8121131065) (lf 963849490866044944))) (node (node (node (lf 13221666949) (lf 927843783054671896) (lf 13221666949) (lf 13221666949)) (node (lf 12416524425) (lf 7231952416195958210572) (lf 12416524425) (lf 12416524425)) (node (lf 696345) (lf 120960238354480) (lf 696345) (lf 696345)) (lf 3326229)) (node (node (lf 702640716170477700) (lf 9298113868637915480104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730988573316399126) (lf 81371108605972) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7986798631) (lf 7453367412465659838520) (lf 7986798631) (lf 7986798631)) (lf 3195219)) (node (node (lf 46732801187861) (lf 7231754255613330292744) (lf 46732801187861) (lf 46732801187861)) (node (lf 12027736550504854511682) (lf 891803990382477350) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990771) (lf 120959433244740) (lf 1990771) (lf 1990771)) (lf 116561319460888)) (node (node (lf 270363) (lf 882780298319200264) (lf 270363) (lf 270363)) (node (lf 663569) (lf 882798992701292586) (lf 663569) (lf 663569)) (lf 16846250171) (lf 819734300642934800))) (node (node (node (lf 13356032135) (lf 1135023662652096536) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 990899679556829196) (lf 61026184060967) (lf 61026184060967)) (node (lf 9224371956933029609626) (lf 7305739413381651562546) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424553)) (node (node (lf 7600842263877932630150) (lf 9298122879135705120814) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 7748461254658811691028) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315742795) (lf 9002947957855609290808) (lf 7315742795) (lf 7315742795)) (lf 3514795)) (node (node (lf 12282159251) (lf 6272640657369000624136) (lf 12282159251) (lf 12282159251)) (node (lf 13289160840) (lf 9002839861568947552294) (lf 13289160840) (lf 13289160840)) (node (lf 68727597867093) (lf 945866979402203210) (lf 68727597867093) (lf 68727597867093)) (lf 107214866432052)) (node (node (lf 2214830097) (lf 7674755336560062316552) (lf 2214830097) (lf 2214830097)) (node (lf 133605361361107) (lf 828760191729549360) (lf 133605361361107) (lf 133605361361107)) (lf 1056879) (lf 8855401004873196158992)))) (node (node (node (node (lf 155659) (lf 837761893560287256) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 9002677717688710758412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 134705007206611) (lf 1098979471933243440) (lf 134705007206611) (lf 134705007206611)) (lf 1056881)) (node (node (lf 1138699) (lf 8855256896282189807644) (lf 1138699) (lf 1138699)) (node (lf 32439284424723) (lf 1098955282677825548) (lf 32439284424723) (lf 32439284424723)) (node (lf 942115) (lf 7674737345251296985138) (lf 942115) (lf 942115)) (lf 3506487)) (node (node (lf 720655664502898824) (lf 837769594302578742) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064504349) (lf 9002893894868871446548) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449731119) (lf 111057654333500) (lf 7449731119) (lf 7449731119)) (lf 3539313)) (node (node (lf 12550643867) (lf 882780298319101960) (lf 12550643867) (lf 12550643867)) (node (lf 7315529797) (lf 9002947947960004640806) (lf 7315529797) (lf 7315529797)) (node (lf 7986896951) (lf 1098993765584830546) (lf 7986896951) (lf 7986896951)) (lf 131949449314371))) (node (node (node (lf 4630585349) (lf 100059182432280) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 909804095509233676) (lf 57727649128487) (lf 57727649128487)) (node (lf 135804116164807) (lf 1098986069003108400) (lf 135804116164807) (lf 135804116164807)) (lf 3293449)) (node (node (lf 1946263563) (lf 8855220874082240544808) (lf 1946263563) (lf 1946263563)) (node (lf 64325524299827) (lf 765693307761541140) (lf 64325524299827) (lf 64325524299827)) (node (lf 7047258181) (lf 945853785262669874) (lf 7047258181) (lf 7047258181)) (lf 3211591)) (node (node (lf 14161207443) (lf 1135024762164019286) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 120956212051988) (lf 614467) (lf 614467)) (node (lf 62129722499121) (lf 990902981849858116) (lf 62129722499121) (lf 62129722499121)) (lf 3506559)) (node (node (lf 10478020867438799912972) (lf 801715507710803976) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8781650092566125297862) (lf 9002812842170206535722) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8389615731) (lf 1134986279256260624))) (node (node (node (lf 1543577607) (lf 102262634922008) (lf 1543577607) (lf 1543577607)) (node (lf 10994736881380117200906) (lf 7748461250260765179916) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1558312547387064346) (lf 120960372588592) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3440925)) (node (node (lf 3154255887) (lf 819750793317351470) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 7231925398996240449556) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577781959) (lf 882806689014251576) (lf 16577781959) (lf 16577781959)) (lf 3277145)) (node (node (lf 83418980840616371454885892) (lf 630578721601978376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 14430101703) (lf 91266444820518) (lf 14430101703) (lf 14430101703)) (node (lf 16577896691) (lf 1098986069003403332) (lf 16577896691) (lf 16577896691)) (lf 131948912074776)) (node (node (lf 516123) (lf 945830694041911304) (lf 516123) (lf 516123)) (node (lf 14027448465) (lf 990902980105027626) (lf 14027448465) (lf 14027448465)) (lf 68727329366077) (lf 79172890689552))) (node (node (node (lf 13745036271621) (lf 1080983764853276696) (lf 13745036271621) (lf 13745036271621)) (node (lf 91277957943849737030778894) (lf 891789699013197836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 139103053766813) (lf 9002839868166017318962) (lf 139103053766813) (lf 139103053766813)) (lf 3260715)) (node (node (lf 26939175837705) (lf 1080963973643681844) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279021593) (lf 9002839851673342902292) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040943787) (lf 120958627971128) (lf 16040943787) (lf 16040943787)) (lf 3260771)) (node (node (lf 14429905047) (lf 7231871349203642138632) (lf 14429905047) (lf 14429905047)) (node (lf 6107553867) (lf 936839987327369254) (lf 6107553867) (lf 6107553867)) (node (lf 68727329169461) (lf 111057923014730) (lf 68727329169461) (lf 68727329169461)) (lf 8053612596)) (node (node (lf 270353) (lf 936823496263729160) (lf 270353) (lf 270353)) (node (lf 133605092909203) (lf 909824986230177840) (lf 133605092909203) (lf 133605092909203)) (lf 14093889000144529899582) (lf 9298239956233342550032)))) (node (node (node (node (lf 1138821) (lf 92367030124568) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 7305658327697637818380) (lf 127005338443943) (lf 127005338443943)) (node (lf 134704470319253) (lf 114354578489392) (lf 134704470319253) (lf 134704470319253)) (lf 3162371)) (node (node (lf 9597722763) (lf 8855364982673246896156) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 747678906030800916) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990885) (lf 9002902918560800620594) (lf 1990885) (lf 1990885)) (lf 3506491)) (node (node (lf 936836693155217544) (lf 981886981401952314) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1423205656064114740) (lf 990902978628632596) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 16175194287) (lf 114356189265980) (lf 16175194287) (lf 16175194287)) (lf 3252619)) (node (node (lf 12550627467) (lf 945830694041813000) (lf 12550627467) (lf 12550627467)) (node (lf 1495239061718728716) (lf 91266713714726) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16577880247) (lf 134148204101736) (lf 16577880247) (lf 16577880247)) (lf 702640708586242064))) (node (node (node (lf 9463472261) (lf 117653515960344) (lf 9463472261) (lf 9463472261)) (node (lf 57728186064937) (lf 76972793659404) (lf 57728186064937) (lf 57728186064937)) (node (lf 1108007568553951382) (lf 108858899480624) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293453)) (node (node (lf 9887580933094851559428) (lf 954855485616848936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864341) (lf 81367887380500) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443547845) (lf 1098999267303784498) (lf 16443547845) (lf 16443547845)) (lf 3162443)) (node (node (lf 7748434236364146507923) (lf 882803388063408178) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663171) (lf 1098959680724369428) (lf 1663171) (lf 1663171)) (node (lf 111225898279995991998988336) (lf 990906280384790596) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 107212048367632)) (node (node (lf 88521223348365) (lf 7305739390291907379208) (lf 88521223348365) (lf 88521223348365)) (node (lf 1712209) (lf 882798990016872490) (lf 1712209) (lf 1712209)) (lf 8255135803) (lf 8855139796094808195088))) (node (node (node (lf 9597689991) (lf 981897974504865816) (lf 9597689991) (lf 9597689991)) (node (lf 12550758539) (lf 9002839847275296391180) (lf 12550758539) (lf 12550758539)) (node (lf 138003542139091) (lf 14764802096) (lf 138003542139091) (lf 138003542139091)) (lf 3440927)) (node (node (lf 9731956871) (lf 95665565106222) (lf 9731956871) (lf 9731956871)) (node (lf 1107986675685179542) (lf 990889784488902676) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66527500754985) (lf 9002902921859335503928) (lf 66527500754985) (lf 66527500754985)) (lf 3473755)) (node (node (lf 85771907383428) (lf 6567707497755597504520) (lf 85771907383428) (lf 85771907383428)) (node (lf 14430036103) (lf 7305712385186817523750) (lf 14430036103) (lf 14430036103)) (node (lf 16577880275) (lf 945864780378947654) (lf 16577880275) (lf 16577880275)) (lf 107212853116956)) (node (node (lf 1319055) (lf 1098953083654209544) (lf 1319055) (lf 1319055)) (node (lf 63227757764691) (lf 990906278639960106) (lf 63227757764691) (lf 63227757764691)) (lf 14020102025498824900668) (lf 7822257235954015617040))) (node (node (node (lf 9740061023700435124228) (lf 1135039055815114776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130853629149350) (lf 909804097791148044) (lf 130853629149350) (lf 130853629149350)) (node (lf 1135028616763703452) (lf 120958224924722) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3506479)) (node (node (lf 44533509398537) (lf 102262634922036) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416630952) (lf 936830091722719252) (lf 12416630952) (lf 12416630952)) (node (lf 1126030764498567338) (lf 1098979471933669432) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211625)) (node (node (lf 1677893641) (lf 747672311913824264) (lf 1677893641) (lf 1677893641)) (node (lf 129207314768011) (lf 7453367402570055188518) (lf 129207314768011) (lf 129207314768011)) (node (lf 112434676543674628493180980) (lf 945870277937086544) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1080971125167358006)) (node (node (lf 319523) (lf 120955406712840) (lf 319523) (lf 319523)) (node (lf 1744981) (lf 97863514603568) (lf 1744981) (lf 1744981)) (lf 2105567) (lf 85765396856856)))) (node (node (node (node (lf 1204359) (lf 837765192095219736) (lf 1204359) (lf 1204359)) (node (lf 819750800968704134) (lf 7231889365801174908940) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 134704470204565) (lf 7248248880) (lf 134704470204565) (lf 134704470204565)) (lf 3285391)) (node (node (lf 11476787339) (lf 9298113862040845713436) (lf 11476787339) (lf 11476787339)) (node (lf 133053390700723) (lf 747678909252026388) (lf 133053390700723) (lf 133053390700723)) (node (lf 1892547) (lf 909824988243640370) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 3422724115) (lf 963883578008715342) (lf 3422724115) (lf 3422724115)) (node (lf 17248493729) (lf 936830093333495828) (lf 17248493729) (lf 17248493729)) (node (lf 16040911023) (lf 115455700910140) (lf 16040911023) (lf 16040911023)) (lf 3219847)) (node (node (lf 33537051025429) (lf 1098953083654111240) (lf 33537051025429) (lf 33537051025429)) (node (lf 12322920481182758551622) (lf 909820588183650346) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1112522164304265398) (lf 819734300642705424))) (node (node (node (lf 10000375941) (lf 138546787024920) (lf 10000375941) (lf 10000375941)) (node (lf 10920940896786848227366) (lf 7231925394598193938444) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 991319) (lf 111057654333488) (lf 991319) (lf 991319)) (lf 3522833)) (node (node (lf 86321394720901) (lf 819747499211669544) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772796967) (lf 936830091722620948) (lf 31339772796967) (lf 31339772796967)) (node (lf 7449944167) (lf 936849882932019256) (lf 7449944167) (lf 7449944167)) (lf 3359055)) (node (node (lf 29139004465171) (lf 6124949611188743929864) (lf 29139004465171) (lf 29139004465171)) (node (lf 15369674949) (lf 801731996492890150) (lf 15369674949) (lf 15369674949)) (node (lf 17181843694) (lf 990907379896434756) (lf 17181843694) (lf 17181843694)) (lf 13086654488)) (node (node (lf 990879889489084564) (lf 990893082218528776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7583965263) (lf 93465736609834) (lf 7583965263) (lf 7583965263)) (lf 16980598971) (lf 756683910288834576))) (node (node (node (lf 11208351879) (lf 963886874261880856) (lf 11208351879) (lf 11208351879)) (node (lf 1400973) (lf 76972793757708) (lf 1400973) (lf 1400973)) (node (lf 138003407855819) (lf 134148204068912) (lf 138003407855819) (lf 138003407855819)) (lf 3211559)) (node (node (lf 13892706443) (lf 837765196256067630) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813337) (lf 7231952420594004721684) (lf 31339772813337) (lf 31339772813337)) (node (lf 13282196222757368004648) (lf 909828287046959160) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408225)) (node (node (lf 116558702747780) (lf 990873291008933896) (lf 116558702747780) (lf 116558702747780)) (node (lf 14027382921) (lf 7231952430489609371686) (lf 14027382921) (lf 14027382921)) (node (lf 16309182643) (lf 1098987168515063878) (lf 16309182643) (lf 16309182643)) (lf 107212853674012)) (node (node (lf 1237135) (lf 882780300735184904) (lf 1237135) (lf 1237135)) (node (lf 102158438020455122562727954) (lf 945849387216158762) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 140754468946164) (lf 927820696129224720))) (node (node (node (lf 92918464454791) (lf 8855193845887406506012) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688745) (lf 936825695286984716) (lf 62125695688745) (lf 62125695688745)) (node (lf 1827031) (lf 7453367409167124955186) (lf 1827031) (lf 1827031)) (lf 3162419)) (node (node (lf 82209907429036952849055752) (lf 116556286296116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 94905178124558541550665770) (lf 81371108704276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7584194661) (lf 107759119401020) (lf 7584194661) (lf 7584194661)) (lf 3178861)) (node (node (lf 1269787) (lf 6567806576947399835656) (lf 1269787) (lf 1269787)) (node (lf 1053962173196812426) (lf 882796793678037030) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554908754148) (lf 1098999269317050448) (lf 138554908754148) (lf 138554908754148)) (lf 1135014320964337722)) (node (node (lf 1876137) (lf 1098953083654602760) (lf 1876137) (lf 1876137)) (node (lf 64327135158341) (lf 882806686598234160) (lf 64327135158341) (lf 64327135158341)) (lf 1958111) (lf 963856087935844376))))) (node (node (node (node (node (lf 90119) (lf 783718697226534936) (lf 90119) (lf 90119)) (node (lf 56628540203047) (lf 7453151215494289850380) (lf 56628540203047) (lf 56628540203047)) (node (lf 7852433429) (lf 120958627545136) (lf 7852433429) (lf 7852433429)) (lf 1056893)) (node (node (lf 11342520453) (lf 1080949679992504348) (lf 11342520453) (lf 11342520453)) (node (lf 1369155862660448272) (lf 120955675148300) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 876647) (lf 882803390747803698) (lf 876647) (lf 876647)) (lf 3359031)) (node (node (lf 114908697043081) (lf 131949449314356) (lf 114908697043081) (lf 114908697043081)) (node (lf 137451504287914) (lf 990899680093700116) (lf 137451504287914) (lf 137451504287914)) (node (lf 7584211047) (lf 108858631045180) (lf 7584211047) (lf 7584211047)) (lf 3457393)) (node (node (lf 6107389979) (lf 801715503818473480) (lf 6107389979) (lf 6107389979)) (node (lf 7315480645) (lf 990906278371524646) (lf 7315480645) (lf 7315480645)) (node (lf 2023543) (lf 1098999269451268178) (lf 2023543) (lf 2023543)) (lf 119859854639194))) (node (node (node (lf 1089541) (lf 1080959575597105176) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 76969840869388) (lf 1384489) (lf 1384489)) (node (lf 1098999269653250196) (lf 120959432949808) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3211529)) (node (node (lf 7453250302387237781643) (lf 9298239962830412316700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 7453250299084138692628) (lf 31339638579221) (lf 31339638579221)) (node (lf 1876069) (lf 936846586276347954) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 12013707411) (lf 1080980466855444564) (lf 12013707411) (lf 12013707411)) (node (lf 17181376672) (lf 945837292856688660) (lf 17181376672) (lf 17181376672)) (node (lf 62129856913457) (lf 134148204068924) (lf 62129856913457) (lf 62129856913457)) (lf 3359103)) (node (node (lf 10478020867438799962132) (lf 7748434226463977652232) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 114912858300559) (lf 7305712387385840779306) (lf 114912858300559) (lf 114912858300559)) (lf 8121032761) (lf 981863889643962384))) (node (node (node (lf 1613957) (lf 954865381221548056) (lf 1613957) (lf 1613957)) (node (lf 101166412513416) (lf 7305739392490930634764) (lf 101166412513416) (lf 101166412513416)) (node (lf 991257) (lf 114356189265968) (lf 991257) (lf 991257)) (lf 3424537)) (node (node (lf 1171471) (lf 963862687287787560) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 1098959680723877908) (lf 101717107957927) (lf 101717107957927)) (node (lf 6912794663) (lf 7674728341350577111096) (lf 6912794663) (lf 6912794663)) (lf 3277139)) (node (node (lf 83418980732527781374738436) (lf 7453115184498247565320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12027664488512300269574) (lf 936839987327270950) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852679251) (lf 120959433277508) (lf 7852679251) (lf 7852679251)) (lf 117660831105048)) (node (node (lf 270351) (lf 891787497708158984) (lf 270351) (lf 270351)) (node (lf 7583965201) (lf 7453376411968333201450) (lf 7583965201) (lf 7583965201)) (lf 16846119099) (lf 837748699420852240))) (node (node (node (lf 7305658333200028598407) (lf 1080981565829988376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 882782499758440460) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956382669815962) (lf 7674674294856513683506) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162411)) (node (node (lf 1187857) (lf 981880384332185646) (lf 1187857) (lf 1187857)) (node (lf 31339638497305) (lf 990893083023835156) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315742763) (lf 945857084065988664) (lf 7315742763) (lf 7315742763)) (lf 3539297)) (node (node (lf 14429642899) (lf 747672308155727880) (lf 14429642899) (lf 14429642899)) (node (lf 13960265864) (lf 882796790993616934) (lf 13960265864) (lf 13960265864)) (node (lf 68727597867061) (lf 945866979670638666) (lf 68727597867061) (lf 68727597867061)) (lf 113262784528436)) (node (node (lf 270365) (lf 909801898499457032) (lf 270365) (lf 270365)) (node (lf 120410819158163) (lf 97860561813552) (lf 120410819158163) (lf 120410819158163)) (lf 1007735) (lf 963849493148254224)))) (node (node (node (node (lf 286739) (lf 954855485616750616) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 747674507178983436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510330785941) (lf 107756703416368) (lf 121510330785941) (lf 121510330785941)) (lf 17249050865)) (node (node (lf 2885787659) (lf 819740902141902876) (lf 2885787659) (lf 2885787659)) (node (lf 63225878470707) (lf 1098955282677858316) (lf 63225878470707) (lf 63225878470707)) (node (lf 106994141370981130044981282) (lf 7748524321546269409330) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277113)) (node (node (lf 936828446616682632) (lf 1080963974181027894) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 68723570860085) (lf 891794097059708948) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175194347) (lf 111057922768956) (lf 16175194347) (lf 16175194347)) (lf 3178869)) (node (node (lf 14698127515) (lf 891787497708060680) (lf 14698127515) (lf 14698127515)) (node (lf 5436383245) (lf 9002956955159259398182) (lf 5436383245) (lf 5436383245)) (node (lf 7986798647) (lf 14764834920) (lf 7986798647) (lf 7986798647)) (lf 131954482544752))) (node (node (node (lf 1409392645) (lf 102258474123288) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 936825693676109836) (lf 57728185999399) (lf 57728185999399)) (node (lf 118211661586583) (lf 909835981346619440) (lf 118211661586583) (lf 118211661586583)) (lf 3326217)) (node (node (lf 15944059559941) (lf 783718702192640040) (lf 15944059559941) (lf 15944059559941)) (node (lf 64324987412501) (lf 9002776801278559600660) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852630117) (lf 9002956961756329164850) (lf 7852630117) (lf 7852630117)) (lf 3260743)) (node (node (lf 12013756563) (lf 1080983765390327898) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 1098999265290518548) (lf 680003) (lf 680003)) (node (lf 62129454063665) (lf 909834883848290372) (lf 62129454063665) (lf 62129454063665)) (lf 107212047581200)) (node (node (lf 86322065875085) (lf 9002812823478508863496) (lf 86322065875085) (lf 86322065875085)) (node (lf 8781650092566125297806) (lf 7231952432688632627242) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389615723) (lf 702640710196887568))) (node (node (node (lf 2617319431) (lf 1135009369000722456) (lf 2617319431) (lf 2617319431)) (node (lf 12550791339) (lf 990893082486964236) (lf 12550791339) (lf 12550791339)) (node (lf 1558312547386998810) (lf 115455700910128) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3490077)) (node (node (lf 5301739535) (lf 837765192095268910) (lf 5301739535) (lf 5301739535)) (node (lf 828762948696850582) (lf 7305712375291212873748) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16577781927) (lf 882806689282687032) (lf 16577781927) (lf 16577781927)) (lf 3293529)) (node (node (lf 83418980840616371656237060) (lf 630578721870413832) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 15503843527) (lf 91266713255974) (lf 15503843527) (lf 15503843527)) (node (lf 16846332147) (lf 1098986069003436100) (lf 16846332147) (lf 16846332147)) (lf 131954482479128)) (node (node (lf 10551816850932691550222) (lf 120955406352392) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 16174948497) (lf 909820590197129258) (lf 16174948497) (lf 16174948497)) (lf 14020102025499227619436) (lf 1134986279256490000))) (node (node (node (lf 22541666230281) (lf 119854821228568) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218744414351) (lf 7674755338759085572108) (lf 96218744414351) (lf 96218744414351)) (node (lf 139103053717661) (lf 882803388063383602) (lf 139103053717661) (lf 139103053717661)) (lf 3309867)) (node (node (lf 44531361882121) (lf 100063611633716) (lf 44531361882121) (lf 44531361882121)) (node (lf 94300641405253634983526424) (lf 882786895388966932) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16846250187) (lf 1098999267706437688) (lf 16846250187) (lf 16846250187)) (lf 3309923)) (node (node (lf 963870385950048390) (lf 7453232278088559411208) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5302214667) (lf 120957419618342) (lf 5302214667) (lf 5302214667)) (node (lf 112434676557187077582389332) (lf 1098989367538286666) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 13087211572)) (node (node (lf 10805813393) (lf 936823496532164616) (lf 10805813393) (lf 10805813393)) (node (lf 8929188018558074372242) (lf 936846584397054000) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2105595) (lf 1134986279257047056)))) (node (node (node (node (lf 1204357) (lf 1134999473395925016) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 7674593209172499939340) (lf 127005875314855) (lf 127005875314855)) (node (lf 134705007206597) (lf 115454224334896) (lf 134705007206597) (lf 134705007206597)) (lf 3187075)) (node (node (lf 10403029131) (lf 927827293198991388) (lf 10403029131) (lf 10403029131)) (node (lf 133602945163411) (lf 7231871355800711905300) (lf 133602945163411) (lf 133602945163411)) (node (lf 1876163) (lf 7674755359649806499890) (lf 1876163) (lf 1876163)) (lf 3522875)) (node (node (lf 1204243) (lf 1080966173204283450) (lf 1204243) (lf 1204243)) (node (lf 516155) (lf 909808495569223700) (lf 516155) (lf 516155)) (node (lf 16040943823) (lf 114356457701436) (lf 16040943823) (lf 16040943823)) (lf 3424633)) (node (node (lf 14698111115) (lf 120955406254088) (lf 14698111115) (lf 14698111115)) (node (lf 1495254455284219916) (lf 1098969576328986662) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 16577781975) (lf 756683904919994384))) (node (node (node (lf 10000343173) (lf 119852807651352) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 76973062094860) (lf 57727649128457) (lf 57727649128457)) (node (lf 1108007568553853078) (lf 1098987168514752560) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326221)) (node (node (lf 86321394720907) (lf 1080956277062271016) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299797) (lf 882786895388868628) (lf 64325524299797) (lf 64325524299797)) (node (lf 2007269) (lf 97863783481394) (lf 2007269) (lf 2007269)) (lf 3260747)) (node (node (lf 1220629) (lf 1004410480989077554) (lf 1220629) (lf 1220629)) (node (lf 1728707) (lf 765703199339659302) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991730552880) (lf 936856481612562500) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 107212852920344)) (node (node (lf 121506840682637) (lf 7453313342881852227592) (lf 121506840682637) (lf 121506840682637)) (node (lf 663631) (lf 909820588183748650) (lf 663631) (lf 663631)) (lf 16980599027) (lf 702640714760290320))) (node (node (node (lf 10134560903) (lf 1080977167783411736) (lf 10134560903) (lf 10134560903)) (node (lf 15772115115) (lf 882782497342455820) (lf 15772115115) (lf 15772115115)) (node (lf 121510733439131) (lf 14764834864) (lf 121510733439131) (lf 121510733439131)) (lf 3473695)) (node (node (lf 11745239183) (lf 1135002771930906670) (lf 11745239183) (lf 11745239183)) (node (lf 1107986125593821334) (lf 801722104512135188) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66528037642281) (lf 7674755362948341383224) (lf 66528037642281) (lf 66528037642281)) (lf 3490139)) (node (node (lf 116558702747794) (lf 6789068426640514777096) (lf 116558702747794) (lf 116558702747794)) (node (lf 8486466157489704943750) (lf 7674647266661679644710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880243) (lf 120959567462470) (lf 16577880243) (lf 16577880243)) (lf 878301993364799516)) (node (node (lf 1826977) (lf 7453367386077380771848) (lf 1826977) (lf 1826977)) (node (lf 102158438020456222141603906) (lf 936842187961401386) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 139105067245789) (lf 8855274904083629555728))) (node (node (node (lf 9740061028098481635332) (lf 138546787581976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130853629149326) (lf 9002920912068589207564) (lf 130853629149326) (lf 130853629149326)) (node (lf 138553297944732) (lf 97863514685490) (lf 138553297944732) (lf 138553297944732)) (lf 3178801)) (node (node (lf 82209907356971112272592904) (lf 1080977167783411764) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1531963) (lf 945837291111677972) (lf 1531963) (lf 1531963)) (node (lf 68727060930667) (lf 909834881834975292) (lf 68727060930667) (lf 68727060930667)) (lf 3228009)) (node (node (lf 3825410069) (lf 747672312182259720) (lf 3825410069) (lf 3825410069)) (node (lf 1053962173398212802) (lf 7674728331454972461094) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434676557187076642734132) (lf 945870278205522000) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 107214598504502)) (node (node (lf 352291) (lf 120955406745608) (lf 352291) (lf 352291)) (node (lf 5704933445) (lf 97863783039024) (lf 5704933445) (lf 5704933445)) (lf 2056439) (lf 837755296490422296)))) (node (node (node (node (lf 1204363) (lf 927837185984806936) (lf 1204363) (lf 1204363)) (node (lf 1035927981531660455) (lf 7674611223571009454092) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1098999269653364932) (lf 134148203708464) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293443)) (node (node (lf 13624270987) (lf 8855401011470265925660) (lf 13624270987) (lf 13624270987)) (node (lf 133053122240658) (lf 9002758786880050085908) (lf 133053122240658) (lf 133053122240658)) (node (lf 1990891) (lf 9002920932959310135346) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 5570207763) (lf 1080977168320561230) (lf 5570207763) (lf 5570207763)) (node (lf 1507488) (lf 936830093601931284) (lf 1507488) (lf 1507488)) (node (lf 16040714415) (lf 14764802108) (lf 16040714415) (lf 16040714415)) (lf 3375485)) (node (node (lf 33537051025421) (lf 7231925392399170682888) (lf 33537051025421) (lf 33537051025421)) (node (lf 12322920481182758551566) (lf 120957687955498) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8121147497) (lf 837748699420622864))) (node (node (node (lf 1155205) (lf 954863182198259736) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 801717706734059532) (lf 12416524455) (lf 12416524455)) (node (lf 712729) (lf 111057922768944) (lf 712729) (lf 712729)) (lf 3178773)) (node (node (lf 9731940485) (lf 837761897721184296) (lf 9731940485) (lf 9731940485)) (node (lf 93694038668630720082395158) (lf 945837291111579668) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986815079) (lf 101162049568824) (lf 7986815079) (lf 7986815079)) (lf 3457359)) (node (node (lf 29139004497941) (lf 630578717843881992) (lf 29139004497941) (lf 29139004497941)) (node (lf 14295801989) (lf 828753594659766310) (lf 14295801989) (lf 14295801989)) (node (lf 16175186128) (lf 945863680867319876) (lf 16175186128) (lf 16175186128)) (lf 107214597963800)) (node (node (lf 990879889489084556) (lf 828737105206640648) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5436465169) (lf 7453367404769078444074) (lf 5436465169) (lf 5436465169)) (lf 16846315739) (lf 8855220860888101011472))) (node (node (node (lf 13355835527) (lf 981901273039798296) (lf 13355835527) (lf 13355835527)) (node (lf 1392780) (lf 76973062193164) (lf 1392780) (lf 1392780)) (node (lf 9224371956933029675210) (lf 134148204101680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943)) (node (node (lf 11745222791) (lf 927837188803641390) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136309) (lf 7305739396888977145876) (lf 66524279136309) (lf 66524279136309)) (node (lf 13282196226605860044840) (lf 990906279579484216) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3440993)) (node (node (lf 1237015) (lf 666607518621007880) (lf 1237015) (lf 1237015)) (node (lf 14027366537) (lf 7674674288259443916838) (lf 14027366537) (lf 14027366537)) (node (lf 9224480056519836713138) (lf 990906280787443786) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1135014318951071772)) (node (node (lf 999887088542466190) (lf 882780301003620360) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 120410953392339) (lf 120957688447018) (lf 120410953392339) (lf 120410953392339)) (lf 140754468946140) (lf 9298086833846011674640))) (node (node (node (lf 9731907719) (lf 756690507358601244) (lf 9731907719) (lf 9731907719)) (node (lf 62125695688721) (lf 936825695555420172) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827023) (lf 7674728338052042227762) (lf 1827023) (lf 1827023)) (lf 3227955)) (node (node (lf 79724190736521) (lf 1080981565829988404) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558541550665754) (lf 1098959680723976212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389533805) (lf 107759387836476) (lf 8389533805) (lf 8389533805)) (lf 3244397)) (node (node (lf 1946378259) (lf 765686707470549000) (lf 1946378259) (lf 1946378259)) (node (lf 8634058124478159274122) (lf 9002893904764476096550) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554908754132) (lf 114356457898064) (lf 138554908754132) (lf 138554908754132)) (lf 113262784872526)) (node (node (lf 1876101) (lf 666609713886167052) (lf 1876101) (lf 1876101)) (node (lf 46734814781461) (lf 891813885987192880) (lf 46734814781461) (lf 46734814781461)) (lf 1153058960071049438) (lf 981870486713761816))))))
set_option maxRecDepth 524288 in
private def p25351 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca434982af05fd39de022841906810bfe18b82fe86030c5c18043dd865e0f720aec47b02b939ce1208e769cdb17e47364d9986623662738c3311ce5390619b8e709c37134470d4e2f83da38ba719c4e91c81388e0f98e329c330cd470c4e0d8aba388a701c3351c0537e618b8df89c030cd4706471d86561c726dcc47b1c0111b62368db88cc712e433143b388fe0eca75ec3351b31117e23d845e86830cc41a0437f866a0dfa1bcc33506f10dde19a8376875b11fc1d643b188fe0ec21f9c33707e510e623e8438886f11f421b443588fa10d26d9c0db1b650d5e199835686f70cd41bd437d866a0df21f8c33707e110c623e8430886711f4219446788f6119a231c47b08c5118623d846088cb11ec2324e9786663a5a75dc4b71c493ae60f88e309bcb11f46f24dc9808a372275bc14111f93ad6089805d0441191e38c86469d6736dc1b24eb18252056a06fc27301be035c0454eaf91fa111441d4ead80660cea755c14d1d5338e419d4ea7893615f2332c7190cc91a2e38c868a9bb7376c1484ea58a2a14f2751c18d03753a862b98e9f86761a9c3894e9d823a3a1a74dc6430e253a6602c806506c93a5e03284d106ad3a5606f80db00490cee194833a9b4b06546d24b0587f2101c2018b049d27101c2018a969d23060c0d34d3d880234f2328c1e70dce069c34e86509d1f144428784a49d1b1b7c38bc7190e2d3a2e02c8e89806e022a53bc387072629da6a1cb0d07f6350a6c3cb2f1a920ffc6c34e87865200cc0a58e3906753a1602c8e77004a07bc069818b03bd3a0e0c580bb03753a0630785dc9cff11f42cb8353086d39f623e8db71cd6165c21b4e7b86ca0da41d183569cf302c43d54e77807201640454e7589ce023c247824b0de219c634d86709ce7011c1a04e7182520fc2737c01d011539b62f985de9cd7016411144cb899e132c2ff429183f20a421f7c33702520fba734c5bd061137de3078df6864718441914e67866e0fba732c4c100a21374731c0770d6b1be4316c6d90c5919ce35a867284d703341354e618b7a0c2a72fc18d037d397630185670ba1396e0f780c1022139660f8831e9caf12b426e451d84ea146628e8519094929c60fb808f04990ea61b4836507520d5a532ca7114ca0e1c5444e55895a0cea729c23f05a60892728ce51131203bc5124e5181e203d44a04e4f956605d44c44e4d80860552725c237045628624bbc977133608b44fc4e498c0a1742723cb43046230a2722c3891a8d390e2a78553060d39060fb809304991a9e36c86a69c7f12e402382009c7b12dc2be46438db2190a71dc2ed0ae538e635486458d3619126dbc4d11b6d38de30885de9c6b142c18d827f019a09a2719c0d7022138c630883249c5f18341e484809c5b07cc19245e3818202ec2f1805d004938ae199847f08fa0d5a714c175080e052a713c093049519f6128825306f9045638d867c821f04540ea810e9c4b010c1004e2382660fca160c3190581388631386a09c3f0ccc02f80e306ad38760fb81f91755386e1638db6852f00940b2829705a5386604d83789c2f11f46dd80250312077a70ac7290ce5384e24081a51c231b74707c7230c9516de2dc85b70949383604d837a9c1731241c38c389c0f382c69c8e071a55382e7058389070e29fa705cd63072629ba4f2c9d913de0e1c4f24e09839603e2703c38b070e298a702c50b04fa14da102c50b040a09aa1d7c47f01c60eba701c09b06f938062df83e508c537fe5c58393142d37f653d8d7b072634d2371c6e50dc537ee0f981129bf316d40c382fe9bef143c2ff4df58aba04cc14f4df381ae37c60f9810c838715342c041c1838207440e14def855e102408e814c8e3b131c029834a8c4f1c743134ded807a055237fc7150dfd37ae2e685749bd3166c0b682d29bcf100408f814c9bcb166c0b684348c831c0c3204de38a2615026f0c1d503a609e42fd82d482bb16ec231415782ba005c0ab4ddf866a377a2a1cddd02a914fe29f85f30a85377e27980a506f53776092812303bd376e33e871b0e1d374626e865b9ba2196a1d7c51f075d376628f82789b3b11fc28f83b28bc706bc0da80bb03be048c6ce45e18bc217bc2f14d9d818a00940d781b51b39375e03180249bab1bcc26e470588fe0eba331c4b71a99188e31186628d631b6435846b58e521c12355c71b0d69185e30b86aa800b001400084c30419374e3558dd18e361bca6e4c3311b91199e38d86668d23188c34846c789ce13945df461d8c3a1b1a37ac4dd0c37186c37a4dcf89ba12242b746ad8c361ab26e6c3591455372e2d08a388cbb1c7432e4dc9896a10741a04dc78cba1c74334467f8e36196a335c67f0e2a19aa6e2c4c309b9370e25c8a669b8307ac1e2806f090236fe07e8dbd8dc218ee384863a9b77059c0b5802482cb05a40b280249b7316ec0c784629b6f01941114db583e20c92041c6930e521c7a03ec07d010600926d9c5f30b0b094413b457f8b0a12542bf443b888a110c21d88689b6314bc2968cf09b5f049c2a9829e9b5b074c0ec81be9b5736ac66e8393198936ae1c58389199d36a61c98cf69b4f07540ed81be852b126c14a82249b4b17bc12a830a9b4717bc0c683089b43368429685291835368660e852f1a49367e02e8d9d80c2077a6cdc5f50bde06642314d9980820d026cbc03d02b5) (q (ReplayFast.packedGroup 6 0x23bc36e87030d761b7c345817d030a060c48288f506120a246fa82c108ce179c1b585d3033e0e5a3b5ced70ed6241a3b6c1890316009232ac0d10ca91dae01385eb1112183475c890b09fe120437087070a6a142432ac3cd11f117ae30684810dba1b84381870703e60a34192890b0be613fc29a85e90a12142c2e988f911aa0c4406c8ee88b1f090c13c42fb86223bfa146c1f31c6106960c781be819718ec32a40c9831205440de406d8be217dc2ef402780da3bbc0d287cd03da01b43b7876d0ed6241c306828104fe22e446a81f11cb23ae419282d905e6242c2f98f051b6623bc41d88f5063205842d983d109fe038c7178e8504f21b7c36d86dd0dc2080c109868b0e061c1c16182bf0b9e17ac2c8858f05f60a3429889010c4212ac26e8e170196032437980270c293c5e307853c9e2b0e246154f138c1e177c2fc853c9e23164c2ff41a580da3bbc0d24f0f86da3c36286839e9e17170418485578aae17fa777c1f11cbf184c192423b83e2397a0d2c06d034a3ae448541a5920e1f340f681a500da0f44071851f04f2080c30684ff1c5e1b7c37086650d161c1c29a8e590bd60b6477788b9107601bc11d4eef85b2080c10888ef107605841614dcf8be609e20d2c1a511a913c6278825a8e5b171418541a5920e1f340d2806c8e1b03e431d86e11c5d06963068eb9121609ac05484ff034909ae71786db1c2a38d4124825e834b0334285870c80db069403688b911121f3405881e50c260c9419081d103a620ec17a826b0e5937060f28f070bcb0c44777426b80de09ec0668dc101fa1794303863912163854134826b0492080c222843f1cc223f46e78900834b01b445c88890f9a02c448382810c1a370441d406d834a01b2784c60f1d493ba677488f4834b22243e686130e5a184c41d832105e623bc0b08319064a074405880cd1e12242c0d281850306241447a85bb1cd239846fa84671bbe0e9429e41a583ca1954310863b0c9203dc0ba81a49e13033447781610632079478386db0d7a18841e58185030623e448288f50a1a0e7c2e3836b1df913f66fa846680db22243e6890707a201ae780890b044e184419283211076075416c82f311de01ac13f88d50a3e08fc13c406b82c238bc37087070c761b7c345860d016207943b6876b1b7e03e4036806b03960324066871911aa04e428f861504f21bcc10182c30bd6163c29a853709fa1372780ce2f0dc21c1c31d86dd1c1e1b6c3498e150c1a02c427f8f0904fe2354071851f1dd223d41888f009e13079470480f90a6a0c4406380cd0a0a23d477488d49e0f181c2404f05849e17bc2f9830b03b63ba2781cee90bf20c2a780c1831da202a412f82491c6a235412788f503063bfe2d983009dfb119c77dcdf506113be606381cb0a713a163068e851c5d3bde2da836d089d3bd606883a09de7171c233417f82fe069a778c0bf01720092777c18303ce1b7470780b103513b3e2848ece9ddb00f40624eeb81ae3ba612782769dcf0ed429f4ee5830e16d41804ee3830e113a76cc3b5076e23e428980d907620d3476c4ee180b2088276fce850901382670481a89dbb16c42274ed183ce3b4276dc1990b8e119229cc301049209da299c5390bca14ca76cc901087e20ea76bc1eb10753b5606b82769da700e41004ed19c5e38440d44ecf819e0e7a766c38d14513b2e0d48e1109013b262408ec78dc61c2a762c6bd0c713b0e28a82769d83147c13b4ebf931a100c4ce4ea18b621132742c5d31cf71c0c36e4e759c5e36f407d4e558d4e195a32cc6710cb1394e6058bfd07262892722c1f1064d38a602a805703bd389e30f86569b7f0f246df8e2e8bdb073c2f6470d81f214d431ec63d0e19384e00d808a9bef12cc7504def869a10da6e7c59b1bca0f8416b813305411b9e1e7853e8d2f1a5c3734d4382661574150472d9d4a2352395c5d1095e174a394c2411d09178e01e85e28e4f0cd473d472383ee39d2390ce5304411c6e2558dce8e33079c7094715960a350a388c02b1c51081613e82048e130e2c72246e5805a39522dcc5b91bed09ae18d826a8db313a471346d78c26150233ec3350cf91a760198dee84d30c6c134424d83ee0932125c1f704950dc61968370868b0cac1a2434b86560d2a161c3190585083e0fa820e841707d4105420d83ea0832104c1f504110b1618c82c4857f0c6415f42fd862e0bf2136c31b04d90a4e0fc829287b70cbc1ed434786560d1a1a4c32b06910f5e19783d687b30cbc1ec46978d3a1a5a31ec69d0c79073e37281ce8c9f1b9432746c18dca1b0234dc6e50dad004634d80108cf71a6c33d46378d3618da317c69b0c5d187e36c861e8d9f1b6436746358db218d2364c6d90d911c1e38487068d7f1c2435f46858e321a12381c7230e411b4e39186d28d771c8c35d46ed8e521bb2310c7290c411b4639486d08d7b1ca435e46938e521a4a343c7290d0d1bc638187108d9b1c0c366468f8e061a3a33cc7150cf118c638a86308dd31c6c37446158e361852361c71b0d8517b639685ec8ddf1cac2f646ed8e4e17b2247c6ed091d1bae375848e8dd31ba424746598de2123a32bc6ef091d073e32c81ce8cab195c0e746538caa073a310c653039d004631080108c3f187c00846198c32004230ac6150021192e0f384810dba1c8c3258183034e1c842d985d10db6) (ReplayFast.packedGroup 6 0x166416b45918b22058c1614e859cf617526fcc23713a5366e223843f125934b66dd843694cb0b940b0858b058524be4978cf10b4a3652497c5a10b4e33d248fc16d0871245e0c481ba8e1329943848d2d072635aa096c131025a077a48ac3e708ed244e1ef843092170f141db87dc91df06340ef48d5831a0c2a444c7ef077e248a41dc83b0fd60efc48f483b87920ef43ee478d8a3e038c1d8478b82c6242a399c08902251cc62da8ee28ca70edc48f4639878a0f0c3f5458f831a39a22c6c5530b0115ae05881e5078a3c1c298cdbd01f10c0634682c084cb17bc44440cb819603e20b8c1ed01f618e40b8862083470f7c21a40e983060c5c0f28265034603a407686530c8e05ea132c64d0c92191c31080eb02f5081e027820e81fb147c48a40b3816603f4103831f09fe307427f8db50c0a009c7178e850dba16c438185d50ada19f413f8da31d82238447382f308d637d46cd420789fe009c3028e2f1d0a1b742d988f90e0617542b68265122503f6059802701fa06346da831f1b4618042f881ed078a1204370863b0602081c60c867d11d2033407c80a9072606ec60784f9897239da180c4810dba1c0c6d985d50b6215b4497892704cb11ac690420783da0f1424086db0d7a1b7c345828905b21e2c3c6850109f219f447480cd04f62324179890f1bea21cc0b082bf0582099410385910b1a195c49586b108621c741a683a1123d03f648b85b3004e181c0f683c5090236cc36f86db0dba1b8432386930e0618ec2e8856d124e03f4487828b1bf224bc235883b18e903f618f82d9064a17cc1e281ed05e62324439806f060203f460a898b07260d7c607430180de1a4c18b827b11d23be407b80a904be163c12481c9060102ce0138ec511aa1edc27f87310e6618140f383c31c1236cc36f86dd0dc2179c2f485ad0b5e191c3458e0f0e061c1c29a85310baa15ac18f82d91dbe1f4c3d5813d027e05840d6817b058602cc05688ee9dbf0b6417987ab0f7a04fc11b8ed9834e07240bd4e0983ce0f0c78348d59d8a009c704860511aa0f1c27f8e2f1d0a1b842f4867d0e0e220c13f853491ab13fc60e81e51c5e1b7c36e86471c1e2352760c28104fe22ba704cec51c12009a47ac8f5034d382630281ed079238bc7048ed90dbe1b7448688930d16383c38184ff01623a142ea81ad0352179c15a82af03920b02704c1ed079238bc36e86e11c1e18ec7608ed9112602c47044ed98b663b5e27f8db29d830f24302828104fe3b5c45c887f1d8222fa76bc8830c962372762c0270fd6229405881e5078a3c1c36e8e0f035a04fc4394ec1878a181c3254eb78d7e1b82757c28b1bf1389e093829a9c2f05b421b4e0b9cf617426dcc0cf019a237a6d9c6071dbd252674a8278922b038c13c490b8b220b02483c01d02a924160c981de92033b1407d48f98b6616c448a48b985e60c9c2f885f3117123d6327869491df013c2618e2691ab09fc140831f0cfa0b6445782f31052236409f8161035a03b40bd48b9842209e40ee82d49113066477d8d9a90770a7414d812f1b711f361ef8de482ff038c760413d827a05fa3b7c61b0d411dae01b8e2900491aee714808a833f076c08940278d76241c0cf8ed9004d1aee1e18026833f1f341e2802680d7049c0ac4027833e01ac06081ef004e396c0ed81bb0ede0354069810f006e00940a88eae8cab0664184419f80d60a340cf45eb9c16308a1ccc493093e16020cfc88912160e640f3806b004e17ac18888f503e638b4373831f0cfa18042f7890705b2235424084ff063609f436d88b905e623bc41d81610112067c6fd80c70c4117ae485806b004e1b9c48384ff1a2d0e660f3806b0dce17ac483439782ca0bd21b1c18d04920c2a135c6d30db901ae3e6806b03e23bbc4838eb91216396416c81ed004e09ac140827f1172235417988ef10760c640b08397015213fc71786db0dba1b8435e86bb0c760d8a1cbc27f11aa242c0138e2f0dbe1b6c36e86e10c8e1af435d863b0b1e13fc1b1c399072e0ce41b583af11f2142406783a101ee0d0c03483628b1f03a4076862102f605f409b81ba84d73bbc4838eb91216009c27f8c4880d701ac48380270a7d01ae3e6888903da09ac46a8655050222e42c780a90cfa23d40c18e2f1da21b6c3b580cf00d623e233ecf05049e0c940e881d51e05163e14088b904d623540f680270cfa23d40c180b11da238bc18886db12161dac30880c7019e03ac19088f91292147c2c7467d9e0a19f447ec1d506491dae18b818306221884485861110760c840b082f311dd19f6782824f064208fc1394655911209ac46a860d03da009c32a80a91c5e3114370863b01f2031c0e580cf0e3223e41d78f010a3e242c13b867d107611a475b4655804e22240588a2e84d707b4066827f04d602a43864027804e0f3c32a418b8312062c03e46559dae241c013876b03e60c942fa85f3063e1dbc32a8889018223f446a80d704ee09e46f982510486016417a82cb03be0624042802491fb183424086db0d7a07cc13e88b91076022408680c71b4e036447c8f0f120a111423588fc8cab1834013828d1216120436d869303e60c942f9865511aa035c775827711ea092417dc18305f519563068027051a242c24086db09fe07cc19285ef063e0b6418d827d11720bcc41d88ef02c2067c32a8620833f))) (q (ReplayFast.packedGroup 6 0x23b41728838921f243c17582df1081243e48782dd10e541766d88ce30a5633825b0c061044525a65b089bf045a25a25b0c23704562d8282dc3e300494166498844710e9249e8288873088a249a82bc2af004d415622388c8a0a70194110503581b640d232dc4c31f7a196c26d47db876e1f6a828c44708862182059c0b31261413e3f5904d888e1ea2825c447004d41262958d38a08f411c297852d1661411e58f852b1639411614482b8a0870d7421b45ed8b1605842f6504180b2015c16b503f9d32088a81ec2f50596077a81dcdc7041940e633086b10e3940de07a8f62a06b026413950338986136a818c66708f540be0ee810ca05b1ad403a502b83e60c9a814c51f07a1409e1e6811292ef08dc4bb4b97972e08ac4fd4a5981ae09ca52bca59070e295a812c38914bd408e15b8f30a04307440ed810c9ae3353c6b88389151d407e1318fd51b8e3ef280ec02d009e3ef47eb8074a03707bc0dd5019874a380280bcdf5086940560f7810c9eef013c34f86a90d4219fc317861b1eed404e24a8491058e3e1c00e82a29bcf10046f34291856a0a42780c5191e010a5e2518296a003164c800420b845a082a6f5c2b71bd53e262578f889f3712a47cd464b861e192a808c40320091c360f6870c9d5b12b47564ddb855e376a7cfc4c31f3d3e5e0178f969e8b0c6c7a24f0f81a23c3a77bc1871ded081618d82049f07184c1934f1f84623e0a2adc5930ab53b161888ec48dcb079c78346d986521b9223dc1f70db1105620a8f1e88db11ec236500f97ae098c5c4500d83a2076c088500b811e4026273824aa00f101419d500589660cea801c45306f940062518dbb004a0d5421b4e178b36385a7ffc58b05813ade04c809504ed0e862408eb707413ff630684ff1d0a38227fdc01f002e04240db80c49ff3063c231405f80be077a7fbc40916553fd6261820c88ff11fc06c81de8e8f1d1c2524d0b99f60e1c6854ff39006050c44d45178a2e1292386c27f019a0f243864ff1819e0f0428483a09fdf028c22d837c920b11ec4824fab8a123eaa29cc17d03b614e27f6c1851fd7079c0d44fe988563c9a7f3c55107e53f962a9857c9fc712dc11f8200891f123c1ed4ddb823a15246ed8f409ce312e41fa8e709ebb0ad47ae4f69823e0fec7b44fe1880215ca7efc2411e393f7671f83649fb708fc71f4fd9848639aa7ebc67f0c493f560fb82630db13f4e31786b29fa310f422388349f9f0b1c14e4f958e1e3e526dfc1ed1b7d3d460fb84a91ea1082e2618263057a082a7e6c22704013f2e27b84d89f93039c1e84fc784c60a127e2c01f02a93f0e09381549f8312e47384fbf806e39bc0ac4fbd8986013c118820c9f770be47194fb9824e0a827dbc2451da53a6e30b86c307b60f64244836d06890d2602984c70691379e2a38e9b1bcd2476223891c86ff0294279837e9f6b154c1504fb38786215a7d8c14b1d373a6c2ba48698b4a21a2763cec709013ebe71c81469f5b18c43144fab8c1a0f247178ec79d8e14da0ebc5f503ae0c927d4c26304193e9e1228eba9f4b049c7264f7b8a92047419d869f0d521a9408a86451ef5383619b8e0c9eef136c7bb80749f47171c0cc830a9f4327fc55d8389156d3e7e2568f9d8b4e08bc26e4f9b846e3d4a6ccc4470fcd1b262558d988883190c364844102953e66029820c8c671904319414d829a0f74361863e9f2f0adc0d08de69f2b15bc27f84d89f2712641104f9189e60df27c7c471031e11e27c6c18f08cd3e2e260805106913e2615b8deb03421c4c3218de69f0f0b1c1114f858b7a17727c1c4c3040d3e0626084dc9eff197430c4f7d80f602c40a3491f858e0a7a33cc17513cd197e2cd891e850b083414286790cbd3dee37882930d3a0c442ba4f79801a0a4a7bbc27f04193dd604d8f7388a60de2311c6230d513dc600b801f01893dbe0278f629bd710042a38dea888311041ed428384c60a0a7b6c0751ed71ad426d4f6982ee052a7b3c4c109b5399e2a88e669ecb05e47af4e219c420cea7b1c02d0676388403a46578d62195a7adc0291eb53d8609086149d3b102474e4f5f80a201da7aec5a3004d3d6e07680749eb3127c2be4f57802600740ac4f5589e6029412d4f538a56136a7a8c4e70dd13d3e11f8e249e9b3a6c3884f4189560abc7a04f4b87b6187630e86ae8fcf1f9c21f87aa9e93089c71f4f47895616847324f4581a2073a7a1c17500ed3d062a48d989e7f134403282249e7b006c0624f3b8746377a71dc4531c0536662d084070ae51a0625a84171b310b86099855d05450a462a4811d05c20a4434081150c861c3c71d814a85c30b841718f3982963a6c2b94f378aa60a7279ac1b902ad3cce00f815894e3139c5384d978372365a798c5a1004d3cbe2608f2d80a20d2a795c4c11cad3ca62d280269e4f152c09083da9e4b1054791c12902b13c862a485729e3f15447204f1d80723c6e25b82009e330c5c2d986ec8ab70fb421c45578ab6155a2e9c5b30ba516160128e950b093c3605881e503513c0e2bc857b0a313c0613b827904a608542524eff81a23c32247c61d091d3bee1e883689df317c42fd853c9dd30f2c29f4ee38dc61a6c24081c5089d382e2d8860703ce3c1c1898e0a9baf077c0968dd69dbf06642e384628303034c06a8024815b02b40c081a89d8b060c2d982fe9d83) (q (ReplayFast.packedGroup 6 0x39fe73f84a4a1cb111c290d0b70166429c2f985fb21e20c940e9825f09da148285fc34d087142de85380b30be60c940e9825f09da42da290c43f217e148488050bf887e37bc88050b78bf61f9c85b85219cfe148285bcdef0fcd429601a80c4a0a314bc2968d949dfb04fc8724ef5870e2c3231ccce10b423392059cef5078a17cc19085f31b6a3bf4288850f0166182c85385f90a0a17ec17981fd04ba14fc192863903a2074c1858447088621248468435094a0f8441f8833163e219442390b70ff53bd677e8ee71de918e60fd90f50c713fb61c38d609dfb3bf41e28efd1fda02cc305843d214a414447b88270e9e17cc0f685fb09021b6c35e81fd064a42440e9885703463c3c43650a584fe208c2f985fb1c5e1b6c35e832503a610dc6f783431fe2207a7f6c44701653bf605990a7088e1ea41e18ef5a14e02cc22387990fce17cc6da879503ce182c28285fb09021b6c35e832503a610dc6f783431dea1e82437c7030b9d18e628790190bf217cc0fd81fd1d02177c0628e8f012e42fa059c0a9214e17e42f980b30f5643c43a888290a2636d41e28859063621dc71b90f306420c9434081d31e7a09142fd90a507510c6e2f98db51006009c2fc86070626192c372884d0db61b7435e8e0f06420c9477f8fed05e607441b58efd10dd02ce2f98db50be602cc31c831b21bb0b6419050bfa18a154423384728c7317cc19281d321e617ec21f84450c724234852c43503fa154474746398f0a24948629102863718e405983c50be60c6c17983208637144c6dc850f03d602a42fc8e01202e225c3ae88831152223c18d860702c2120422286db11361af431081fd1e1e05f474790a51145405e0f580270bf217cc2fd813f20be24440b080e91236437419281d103a6405c18440b38c7202a485385fb016617cc19281d30bf610fc8808def086a427c85f8e6d21e610342c0510191ee09fc47140b383d6009c8808931114a0c4c82f80b31076074c6f788f68c7317cc6da80a9214e18e428980270f6e1cd40f585f90be6242c82f84450fde1f8486285dd220715ec7474639a14e1fac30687b7004e04fc05485f30bf611143f0832503a618e43f38719034606143f440f781ee1202880c27f0792220c82f88eaa1ff3dc46f650fd869a385a550c263154143ee09983f0a1f3181c1d050f78ace15a43f150f580420312879c5f90be617723f3cd990fce10f43d250f190e620a413f87aaa12317ec8488516a1df0f7c23b50ed888e10fc47150eb8252107a874c35100cd439e0e982d49e7b004c79e50e5851623d2142c0530509438e122824105a941fe7da907ea1c3028486650df8a5a363a853c5f31c5923de85388f6909310f47e8886b1092192c3fe50dd887e228482f892ca14f111c85350db9a2e14ac68a50d987122c2a86bc5f90be617748618580a18f435c23349efa18e14bc29589eea18f27b429689f89fe7431c7f950d788ca0f9c23c50d581aa019a869c4c11f3543460998434a19f11e423b840b08cd4336276825aa19707bc060810ca05f074c81750bf892242fa864c2ab18d931866608adb055e3182863c627028a218a58fc5690aca2192589cb13163e0e1c58150c58bf217cc2bc85dc9a5b4234696509b83a6426a861c5f90be611a42ef43a9875213241b250c184be0c2412d50bf8926148285ec4eb06f542ee2a98e3ca173025c04a81dea16f162c38f50b5887a2172859c43d0e8d42c621e8822833f07440cf50af8842109c2a8857ca0b70cdc82d509983a64262856c5f90be6177472f855303a239a2813c0d90112409a466c2e5119942ae0a088b4a1533ae439b50a7887a219a852c3e508cd0b0e0f384810dbe1b743458e0f058607247f5508f88d6423a851c43d20a2425c433472f888e1cba850c13f004d427e24d849f0a4142760e9843482d30b4c16881690441426e0ee8112a133077408840e9861a03a284bc3e1086942560e8832482bb07640ae5093869a10c238fcf190b660c4438f85d091eb3b14188818311e942461a690848a2f146c28b50259a1e409467f4b27964e0fdc585508f87ca3fe2846c337066610c2845cfff05120c226f0c3370aba129245cc2f3042322e41088de0a11316d40c3844ca10f0d5c1b2508587c210c2841c4a507c23792072c0e503bd23162b48567118921ee0a1887a8acb15942b38832a103159c2b288b49d6b3b8475a507f9a86109283ec4b9096e353a82fc13f20bd41ee00f801d01c941e60f4813f0162417a83bc16d05ad417e189905ea0eb111c3cb50738c16159c742c6e506263a1244cd0731132221a839c13f028223ea44cc143113119463288480a0e3111444d48c7887e231a837c0511e5e3f4c03a4f99a0723e62313c13f1fe518663138618a05b40b47b3506d825e077a835d00f0a5a2e541318be09b5736ac5298a45070e29222e5c5cb0dd941a61318f991b8e11ea833c19903220fc2832c11f1b11418e379867f1f3136f60b682d481ef36f407b4f99898e3e62830cd6d15160e246a54fd79fae3ef20d6c175101106ae0d581c503593a362b386e51d1a16a276cc1e50dca417c36f86dd01da191c7078ed8a0bf1b9470881ac9c3f181c325492b9d2e387c13948f790e610fc49547d391ee0efc3e547c58fa61f143cd82df0f391f1617282eb0f891f4e3e9802705ba1eaa476c90f004e) (ReplayFast.packedGroup 6 0x44a618782b886c736d42f781f11cbe218475c8865104209fc419857f0aca307c18790b5108e0d8c71a407b888e1e8c41f880f10420f2403d5081a10222ea893d127151e29ac1c68a80a24f449c1c783931b05449e6a783911a754496892838f072635fa892cd4b072234da891c4b1095a12cc6ca51219bca36da88fce8f0a793dfe7bf820ca23b0ce46fe838f15112c9e593840507f6350288dc1f7011e185288cc0ed2059445e2158f2ea22b0f0c86351138a8e0f7281dd03b15b20ff4569503b88120ffc657487d808203120c9c19302691a0e81d824a89fb204c43e813f116d0ae616f828b0b66159c27e868305711a1e309853c89fb1a1c34984fca223074c193510983de03040df473383e61cca0cbc197221143d601a90f4a21f07cc18f510d8332171c184510b869a3bca884c19300493f1600a8fc492270f7c8088913086617dc2cb81d91b7612941ba84669de710cc21881dd0bf60ec22e1c1991de516fe2df85c30949441e30e83468a83183c2a051058082026c0625103807e0802880c2611e7d43ee00680b49c83103c72050f581360092878c0990049439604a809b0e0943860948024a1bb169c27050d78c220c82866c02900e9431e3068480a16f173425785029dc33b4c2488ee088f707dc23d50b58cea1b8c7174f91814a3e426cfcd9f0449155e2ab829ca167315c61d838b146542b62ac85550bfd429e6e98f6681b7036c13b40838c0616cc17d80830ba115362a7854d0bfd428e25b85828ce7380c2e284f3061508161a6836680f7135c30480cd1c0a19cc102407980f6000403c508f899a17fa462c8c5211d425e1228e3ea11f009c461856d11953f9e2138fe7084142166138c5908122b02839c46f0bc141c66d08c14829f17e42f7853c8293053c0018148a05b014429584a9046e40b2763c60d03ce3b1a0e5c1cb073d414e08f811d1901411611a822d16b940767c7901b08f140666148a35071230f2803c02b200d37ae2578dea9f1300bc7c448a38372228a80bc593212d40462c990849db300b48084ecb8b7e423a6dec59b1b79381e26890529baf13ac80c455b82ce156a59fc3331bad1ca601c87288883047c22043a98fd20ea2524c39107062922530ce07167e0e341c8838314c13b267648ecb071a0e445224ecb94960e4c6634ec999c6333c1c78a52998b0e0c66245ad88a616b2758c5a50b4e317274fc42f07e53a3622390b29cff111c85a4925924a100c2028ac69cf72b1462d8bf71bb6317a705c4eb06ed2cfe59f8385071e34c259fca69070229d2582c5a10cb11c5638a8b05080a0fdc5944659896600cc2048e9f0aed13a606b810c88f713a432c847a8a6b18347648534918f102c7e04811918e205421e8810918f111c4634989931230241188b3e9647098c5914d998bba1a042ef4d8d93ca0e041c689e8970b0e045c24b2384624072492cc2d080e2ada451c03d081e3ac2450c1751581225e2a38574911322246a783f91a8122261fb84031b1921c601984091bed216e028804f168921562ae90fa908b0e0c1c68c20906b294c1c28cdc90470ee478747ff96460ff458347fd924a10fc43147f9888e110c85a47e986660cc41b247dd826610923e6c24f11a91a5e094855e8d0b1b9434b82fa8cab068c23b464b8326431a142c4c70509179e1e186528bcb11dc21345db87ca11e22d7c9c301da29522d6c4eb074a0dda27ecfff03920bfa276c4690bb510e634a80f10c9e3faa18dc1ed09f9002e2f98db5001502ce73d8e5c801713b400580b304be07f42fc8e370a2614442878ddf0636433421c802108e64314252431b8be60c940e8832105e642b418d8e6900460a7a27ec0b11d950c6e288850f0bf207f4740831b094910e605985f903fa3a0412f90d721c21544233431b8be617e42ef90c50aa6195423940d1949603b44dc400b89da1f3406884fd06360f1430381ed0a26148c00587f90fe6033c28987f90a0a17ec21e84430ffa1fec24083a10db60d0c35e89131e1e1ffa005c60703da17cc11385050dca1b7c34284390ace0c4c3258e0b0bca033c1d090dd06560c4c37286dd0e0639742d785ad0bce41cc303843d1d1a13042548f670de6185c374800b069517962fc85f3108a21540cc832106120b6482244398dca1b7c345860703da17cc2fc85050bf620c42f280cf074220bc1a18321064a0b6417981d103a620b418482891bea1e2c21c8834863713b428990a7078a200c41488591cf20c6a27ec0d103da13b443b882b078a0334305851310b614142fd843d088621ac43283a109020d0c36d89130d7a3c3c43840d189da144c85387950f321e6c3d587ad0f42159c30580d1076e17cc3cd85f90a0a1b943258e0b0db61e7c3d386bd03320e7c190830906d60bcc27e47cd888e1f742768513004e36e43e683c50fd2220c28988970c0e07ac28285fb087e41c4450848107421b6c1a186bd12263c3c45147e9827e0c4c2f990dd1db11f3628985f30166429c44490dd115210fc222892d125202c480b82f30f9a11dc52747dd888e13b485387b70f821fbc28987dd01a2181c0f585050bf611143f08d9912161b941d086db06861af44898f0f0fd11d3e029820e8a4313fc2e944ed8a4242dc0fe80b321ca17cc19281d30bf6097c276882304fe1d3c8518e7f11ed208e2fd8739087a110c4118821212e)))) (q (q (ReplayFast.packedGroup 6 0x328c1af89a887b33f041c8838b07b217d41af86651352102c4d3466587160e441ec85f50d7e3f040178665082e102c64c8caf02ea0dec1d18c8f008e0f74656466587160e441ec85f50d7e3f0464d8cab06f6104433283a3192205d401785d5808e32c41eecfcd1e8d0f667e083f507220e2c08f83dd1936328c1be837b06be112c1cd83a313523244028842b07b10f7608f8fc107ea0e441c5841707ba1b541af8359135e268c4d589a10a8e0dec260842b073617541ed46d5934a325c654835b06fa0dec6528c8d08960e6c260842b0baa444a1eecfc1082e047c1fa802f07220e2c1ee8c970dae32a21eecfc1082e047c1fa838b0e161b542a3811f08560f741ed861d1e5d1c2e1ac8fc107ea105c08f802f0716322c64a86d786fa05d422591130d9638fc322862f044e3df236ac051193e0df41bd842b08960e6c1ecd10707b11afe19e8fc08bab17543624665993e400c65a463b8c8a18bc0a380b100e517f61ac8c908beb328c64b900319410f761ac8cb1193a324c801837b06fa0144656839b0896047c215910707b9175635683448ba315442d5c45307e114e6691840919f5113618985670ba906a60c18311035109ae0f390c704d6113223ec41d02ad10e6131900a882b105c7e042ff84c63ef217dc4530829062617d828d03110bee17d887303121eac75c867d0bfa200a17ec47d1e210bee7848188857f0aa401341c785f6060c17e868483130afc3d581c710ee18ec06b82770492009c13c81f31dd62134187818910061b9417d818305fb0ed434a81110c9e02a47f5418983e61d4471690cb063e17d412182f50596077c0c48728838f0afc3d580270c76035c13c81f310ee1b6c34982fd1006071c7758e2d2196213418f85f5061e14e4121903c838f16ac2d981c685fb1b6c349863b057e1eac06b8277049221dc17d870a857f21dc30381ed0cfa21342d982bf0db61b743498e0f0e060bf4401831103063b140d390570ba10bf633e884d0b6618ec7778e5910e60b640138281061e205445c884303930a2c0e442bf8c760bf44018eef10e6009c14082bf102a22e442142fd90ee1b9471783b50dae21ca15fc8770cfa2134187828b057e200c7778e2f10e50afe372818308723b120e4c6df0db61a2c34982ff05fa072412482bf040609d21cfc3f502ae42120e3c7cd109903e61b685b5030e3bdc07c86d5038e1afc1cf463b8cca18ec43b46658cca200c28a88730a3e21641de867d109a387c013470b8cfa2132332c5f31b6918ee31d8eb9100518ee28a8873051a1eac33e85fd909a009c0c1830d1cf23b422b2c4272006109229ec547023e3ce2290c41709f712d41a0414d890a0532227c03721c10d8e1db8fb28573158c27d85ce847b0db407c4219819e24047f840f9890209ac2274083870e309a03dc86301061e8c15c88650c2201ec43080f9076a0efc6f1885081f30d8c3fd82b910ca184403d88610c16086440780830f46079424086e10c7603e4752882081f30d8c3fd80830f46079413d80cd016203e203dc2b910ca184410c880f06c61fec04187a303ca182426b8281079201ec190832505b207547d5848110a21b7c6ec8665040608f203dc0830f460f2440784d70c1220847028e7f00f61c2c2cd816d1c2e1b046f783431fe2214215cc2b910650c6e30983208573172410c880f06c61fec04187a303ca0ba458f83130afe330417a82b91cfe211c2cd816d1bde385c33e88510686208406783bf0a1a43e215cd129107e0d8c3fd80830f46387c73f83bf0b3605b46f78850843320cc1b187fb0c160ae4423867d04320c4c432861101061e8c41080cd06c61fec0f280b1078a1c3424088610dc218ec18d80f884330ae4423860b04320bcc41f82d906c61fec04187a303ca09941e281c902fa0614240885f0dbe171c345908a8a0b16f471b431b801614f215cc60b1066020c3d183630ff6060c1868265878a0c6a10cd0d710ca020c3d183630ff620cc2bf8b1f06260864423867d10420c8460f861304fe218210cc3630ff620cc04187a3078a387a041c1f3063e020c146886510c60d8c3fd82f3106620fc18982b9108e099410c40838106086637388608107203c041882110c6135c13e80831042142c1b187fb07863b1a041c863051a21943018083049207cc1b187fb0e8a035c52c82770cfa20cc2b285050bfa211c18982b90e3e20fc2c4821910ba379470b812d1de237cc1ae8e228107020c410828d10ca14840f983630ff61b9c430831f10c60bcc419857f0aca203c189827d183d020e146886506c61fec419831310c61594041867d108d1486290828d10c914861b187fb0dce2184290831104ca211a290c6e710c244bc30282650a42211a132c86306c61fec13286db1c11099633e88210a1607cc192883f0b1618142e4831906c61bb42d8885f08f20992897c3630ff61c943718e08a25b013c895c4ad1ec50d8e43181f11d7221941b187a31c5a030418f912b05e620cc41f9129108e06346d181bb024e07ec0ac512b83e2397c43083630f4644ac4108eb9101e09f4430880f09ae21942bf856518b944ae0f8831f1c5a17cc0608e5f10c23ae443280d709d219f413c88330afe15944238243061e203c26b8d2686c707c472f88611d7221941b1867d108e44ac4078281106615fc2b2830f183d44ae45c883f1066) (q (ReplayFast.packedGroup 6 0x284a1f3ca97046a14b41f3842511f60adc5b344518722284a1f3c11707a604cc5a98f411bb61524157870f11f604541f183e705260e0c47f89030b22061c2da84510da61a22394c03906ba016c199808b0e3e049c17a826711ed1c7e72681811cb51c2e01c822707ea3b4c25b870b0cc61c7c74983f91e462de238fc3f5045a0fe42038d3f1e462c22331c4b70cc608b45bf470b87ea100c38583f7080a2e3c7918a9e8e170fd4116870b07ee05640948d8a8e17101459946f788f211dc375c45308491b5e48a84788c97192c23b4171893e05c236ac33306a6420a35fc1d504f11ace06c80d306f50fb6199835302ce10d41f684a48d5f33841c78a508ccb33c41168b628c6f17c484e46358a2a002a30ac2611c0d11061fd84408bfb0be47bc824c8b5b111c40443d981ae09e2135c18504d50f3e0f3848086933aa40a442678b3641da0bec45310a905c6129851c802305c400883d90726099c631823f02f9099e1ec839304ce2fa21a2c4c31f39099e1c983d900221bec1138c85095214ac86e417187b20e4c642839307b20044113862f02e2267c5f480ed069201e45a981790da905c6008839307b23214120861480230f641c9839118fe16b44cf835d18f632140088c8102e22d4c254800f1fbe32220becb5302e30e4c1ec85fd190900461c983d9190a0e4463f85ad133e0d7463d84c106560f3c49a893719060e2c63e84531f220f745d2812d03ee023c31d8c890b4218d40be81d901463fbc1bc849f073639041f883f3159a0fd42148e17005e0d1473e86b30d5e2d4c33886370d9a0d24029900b08920044133813902e202d231ac3d907260e2c63e8c83126e0f3c1c88c7f08a616b44cf8e290c6a0df41bb8015079a022a31ac39307b20f3c2d6899f126e0e2c63e839118fe320c22983dd025a0d746428499093e0fcc70b8e6b0c2b2d4c2fec34917d116b61e7839307220f6463f893719060e2c63e80690b5a320422983dd025a0d941d1837906ee028c24f8e9f03bd16b61c983d9190a17f41ec83930b5a322419783d3005232141c88c7f071631f479d83a3174a17d40fb808f16a608c402786650c2a414c31a46658c4a01dc0ba86359d762b322d6c32f07a60e4c1ec8c8509520e4463f838b18fa151c2d68c7b1e760e8c5d285a10bea2d4c26182311ea237522fad1211d2d16b61c983d90bea3212055c3fb01550f3e1ec839317d20e4463f81d5071631f4642834916a616b41e783cb1bbe3b0c31a86bf1d2e3cfc11f8de88c6b3a64703822106ca1264332837a8b5b0f641c98be9190a0d245a9852b0952320c1c88c7f03c20e2c63e85ad044e1afc1ae8f3b133e2e94076863521ba1b5611f8c628c6b139c04780290de61be437b86670c5a18d437f8a7100f202d4281817511e91afe120836486930f641c9852b09520e4463f8c83071631f411684c309b61bcc333861708722e940528f3b069231ea2d6c1d31d3216b41ae810b18f61afc2298c81086610ac3f280b103e2227a35fc4e30ccb005404545ad990a2fa44cf83651d6603b411b8f3b07463a5c70387bb1bca16b476a43498e3a0d24215839b1ee6320231dc40d0ba117f663d85f5891e2fa22eac2631159138e1be848d1f25123e014911888b313bc22c837c891b3e440bf837887bb027c1d3837887b30f741ec848d15ae2b54254848f15a6003c20a8ad8891f0f644638ad4891b0f746e484f9196a32c4257800f19560d2e2098fc0801f10ac260832b0b420fe42a385d5001e00241a586af0c2e1ab437886f30dd63f2c2b743dd87b20f741ac8acf09f232421eec39107b2328c27c8ad087b30e441ee83d9194a0d6464943d987160e447e083d907ba123408f832f011a0fd401784a9091e0d7c1ac89a10daa322c0ba85a1014a14f45d382b503ee38fc6328227047e2fac5aa84c3009e098c7bf448f89520e2c1c88fc107b20f7424683f5005e02a46518c97191a105c052809f06b632a45d589a50b4205d429e82b51c7e319c11f8bef0a7e043c5ab827309c51236246840b0bfa328a246cc8f06b232821eecfc107ea00bc1c883dd0816123424785f519420d7c35f89a68beb047c2eac547098212bc21585a107b61b14361861b1f29123e65680ab194a0d7c4d5448d9f820f74205841707ea0e446548caf01560d7c4d743dd9f820e4465183dd196a10442fa848d19550f761c885f507b2005401784b9196205d41ee43d99f8200bc1c883d90926123c31d840b0822328c65a817506b21754648463b8cca18ec36b8359191d1b5e332863b091e00bc65686bfa2322fc231dc48f1f821afc24640ab82ea047c197802f015512360ba811f065e0fd401783590daa02ae028842b0c761234244834b0d6619143178011028e02ac03946d59922105c64a46bf891e3f041fa8f890a8e0d64638863b82ea047c017805108560f6c31d86ca8ccb123c03483d9093e124c7e083f5005e0cc41c8838b0152328c64b8ca1082e13cc6548bab095e05d465285a10a7a0ad471f8c67047e2fbc28e853f021e2d5c271c0ed0a56098c3df448f87b2138c7e083f507220e2c2fa8417081619944d28c97194232a41ad84f3065e047c2578547194a323470e848e8ccb3f041c883d90bea102c20b84e307ea0e2c1af89a7134626bc197811f09e612bc2a3835912fa26840fb89ab091f10ac260848e8beb) (ReplayFast.packedGroup 6 0x23dc105824102220d7400282d50a7e059c49383e3086a13662f8832085ab41740fe90d7063e0c840e981d50be217cc16a82790f8a174413f84d90afe15f480b86af888e42c22e8c0270f8a09fc414859185ba2362105c0390415136682e85a7125e16942968d808223016c01c8245011604441ae8e231c5a09742f98ed48917368486d4111848a0444769443987c61092088c2450072016c088808a872f22bc13f87bc822307cc02d84911c5609147038005003e00e419981111c5a17c41cb82f504be0b5c07f906c8453166c17a4111848a3b4c2498491000a007c1ae805b04ba08a484c900d1c5a388c0f9811101b217c42f7835721a24302114c005002e082e02d808a82fb18447c24099880a100c59a400582fa10e41c6848b06ba026400285a70b422d7c2ea8b8c800b0264245817d0a560ccc02d8039004a10e4256835d0452130c26d86f3000a199c33f84510b4e1684202820b15522f6c7d38bb284170d741ad85910e150266245817d0a5608a421c84ad09c200141fa86f30cfe199c199805b007200941ae835b07ee101410584d9013217442288aa91b2e2f522e8ca991b2e2e1a26cca61072637f431d8a78841710e4245817d0a5608a425684e1000a100c379867f0cce0d741ad8b8d08a22f6c2c89126800b1be435386f30cfe05f4199805b007200942458439095a08a41ae839306760e1c1058dff14de00140528263143d082e199805b0072009487a809917022f24131800482fb0ccc02d8039004a122c21c84ad04520d740be8b8b0986136435784dd0de61be433386a704161742357c5a70b4241742ea8d8289b3122c1ae817d1716130c21c84ad0452136c37c86a709b217462568a7f00620e2419d8d63223a0fd41fb84031aee17446c144d9891608a41ae817d1716130c21c84ad09b61bcc333833300b600e4012820ba1ea02646b18fd517b105f6199805b087205f41c78a1b21ea2e120bec48b0a5e0ccc02d8039004a10e41ae853f04520d6c1c7817d21ea026429784ad0986136c37c86a70de619fc1c08bd11ad6098c002833b07ee10146b388a3163105f625684c309b61be435386f30cfe298488e80a5013e28841398263115a0014122833b14a60fd41fb820b150a05f451f443986ba0d6c02d8333087213645e2859100721c2c01244d986b610e45be826309160d7469c852f0a7e08a402d8333007200943578a6901e2136445680890f7d1abe199805b007200941ad8b7d09860d7429f90f5206a34c44568245199e169c26f90310de5164602d8333006a43c2228c26309ce3fd4003824a8873122c114852b0952114426184db0de6199c1ae835b00b60ccc01c8025011a10e487a80990d8e1abc1c186d30b211abe6958fd5178110e629584a90986136c37986670d5e298c21c870b17811abe04686af0e17029453046af8a5612a426184db0de6199c3578391143a1b4e131824a8d5f139c1c88a1c88a30d741ad805b06662ddc1c18b7521ea11422eac2451e39164601a805b066643d40128099177d122e02d83330072009426c835d0666016c01c802506b616441ae848b0666016c01c8025045241ac2ea80890d13201c22388ae8bab00e4045824520ba17543cc90d710560f2427f8d7e8bab05dc8238e4d0176097a2c8c0a50132298226cce9504a209ca245c4d90666016c01c802506ba14fc114835b0b2217543449125091629f2344c099206a026c4568665201d17561ad835d04520ccc02d8039004a13642c882450baa026c3328fed1a6d19961c686888cc7098c55545d58baa1abc66645d58a7e23b46de88f68b2314fc6bf85d5048a33c42c88b95013202ec81a8ded1a4a2f8459882630562234a2eacb950f7603c45458099206a17545f044d98666016c1ae835b09b23bc42c8d1251515136619980390112016c012835d0a7e08a41ad8ef114c2029406f88ad201e122e892838d14cd0f9e2958b8a84530d6c385835d0a7e089c76984a7096e0f9c1148235045a122c5c58b8d16be14ac39485a1153200cc19d86a10d46186c37f84d9090e42dc5b6448b845208b411a83e7044e3b4c25b84a706b61c2c1ae853f0a5e122c5b18b990e52168454e803306761a9435086f10c3613642448573056e2dca245c38d07cd08a61f3835d04522e541c68b8884530d742c8822919c2089c76984b71b0235fc1f38495094e12441ad870b0072016c0458663163a00cc19d86a50d461bc437f8d150b9a37ac15b8d750aea122c2a490b7194a0a34716827d02660a8478288d68cc70ccc331459184520f9c2c8838d044e3b4c248803906ba016c19986650116198e38f81250246049c17a826703e611fc1ab459187ce089c76984b70926129c1ad870b00b60ccc1c68b311b2a00cc19d869f0d860e3c1c08a8b1ada363c04d90f520060df408b8d890896444a1f3c2271da612dc249835b0e160d7429f866307ce08a41168ccd1a6e352c29687291612164400f8cfd056e23ec2b28689870634ba2c8c22706ba14fc1ad83e7045a08a46668d4b1a6e14b43948ed30cc6125401c805b06660094046859105420bdc12a8bc309ce093433386fd216e33f22c8cb091a9634dc296853f190a0abc8928a6704ba40d45e1826311a50f9e1ad82271da6198c25b870b00720d7429f805b06662ddc5bd8b7d0a5a411439483e7004a0e0c1c88b750136))) (q (q (ReplayFast.packedGroup 6 0xfa61f485530269006600c894882e300640b8444f8032113a39cc01921e916fe00c85be8e6f006448947358032447a0cbc019032d1cbe00c876c831700640c546ef8032424228bc0190a2d1b0600c8f028b0b00642c241818032060234ac0191e01146600c85188d1b00643b5466b80323bc2328c0191d1d147600c851c8bc700642f145b7803216da0b2c01902c9181600c8dba80fb006403e402580320092252c019094903a628484ff0c0a16c407487250b9d193e1878eae81b7377c2468e0b01b519367e8802688ab156422a83f289db16ec276464984823b82310c0191d29186630588488bdb0ce46c641e383c6417a2c7c6071d09161e1e29078852f165414b453181c243a228fc17f125514361318bbc89ef036438244e989ee1ba2251c531090106960f881a4894317cc47e449d84e617cc0ea8326859f0b4416785f12221125e18281d110c60c1a230c46107ee0fec56e446195ca101466444218a3e42f2148c03309660a421dcc1b901363bb21cec03307390ede019811f073b3ebc19d40f783ce0f1405880f6866f119c23085bb08f10cd65168c21072630fa199c3c707721e82041cc57010630ea198ce59221e0312191cd7114ee34cc1c58a6a8583186403b40f9876e03e211ecdd31f01072e0ee83b2839312b475684c11ca9061e308902a82c307bc06084e882bf0b9c176802681d31b0434d83b906da072c76e402386223a42010c86f0db90066011833100320cdc074839d039210840aa80e9073a07243c4823d06660cdc32f84a300460a7c2c7802105b20c8a010c333066e08f421980e9211a17ec19a81dd076605842fb845f02be161c32f84970ea21ddc3c380270ef607ac0c3828b05821a347a280210ec1125e1998337047a10cc074908d0bf60cd40ee83b302c217dc22f815f0b0e197c223860b0e7e1d2439e8741063216d41458fff0d161bbc28685ec847b08f42518497094212743a384470f0908f621e823c82c305843a1429397fa30041c38c0a838f152c0e340e98946125c250849d01d23a340748785047b10fc3a840e98946008c1998335066e197c846843301d2161c2f885f70bf6057c0ec81d303ba119c14983b3047a111c0b08787053e009c184877b05160b04346869b1ded08f63a88333066e197c846843303b217dc07486210946008c14f873d06121d041459129047a1d4c23787368c4307241cec445073917b60108738873b110c3a842c581621c3211ec19b047903a619983370cbe03a439f429385b20c9a11ec44706660cdc21981dd066a42342fd83b303b217dc233815f0b0e197c21487490e7e1d443a18737076e079c0c2860b06da120411e86df0db617a434586bd1ffe0b14787839d05c63e620e4c7830e89071e09081a785f20a4c3358e3282f7131c3a741638bee1772071c25b04bd0086010816302f6035c199833703e619f419285f31daa09240e480e30eba069c32f843d0eb5038e0f983250be63b5412486010dce19f40718313061a1df2071c67d01c619243bd40e383ce07cc06b80e30306071c3c087530f220ef409f865083931d543b887650622071a0d3c7590ebe44a43ab417b851a00820b1c021092e00640bd849d01ae38b48658e590be63f6413c40218042058c31081a70e5e07243b48eb90ee2009c2c5860501c61d9c284867d0eca3c6436d8e2e83930aec39780e3066a0cdc33e8e591d7236d416c85ef0be63e342f6864d0f1e1dec47c8e2f061e0722326d1290c93111c3a0464785ea3962310ceef034f1cdc223875c82c700843978163034e1cdc33e873d1dde191c31087748c8f38bc36e87030c421de43b987770b660c3c72e46218946125c250849d06660cdc32f8747087a1d420d3d0a902c7125c074801902f503a6223877680431cbc0f280210cfa058c07486210d2a1d8c3b9830f027e060c2d981a70c9e1c9472e87768c43125c00c877902f722e410040e982c619f439780e301d10586223877e81d3008c25182bb0546066c0b080e90ef905860b081e50c421d94189813f05ba05ec05881aa82f71934323817b00d21fa2310c161063207940c183111dfa1d9c06786210c923c320b1c72f01c6058c067874282c71cbc0b1873f0d2b22e424b80190401058e33e816303061d020b1c67d063207943a9874102c6073c34a8ec505161cf20b1c4a3092e128424e8333066e057c0b184330e8d00863088ea50336008400c80c501c60cc419a83d114c11cbe39787348f13128c24b8331066e15f420f432383e20c8a2f6c7910efa1e043c487930ea61de42848609062e061c06785b503d217b244fc3871abd218e2f7832490c3184c75240e98ee20a2c3af802300321d4c0aa8161027e0b740748ab090bf184484a8e688ba70c442e9485d816236fa071c51f06660cd407183b290a307640e981bc8f07111c3c1484781c6367241fcda31b69203e6858d208a6b0f0c27f853488bb17fc22e880e8cab195423c480fa15a0fc2403c1e71b65039685c80e48f2f201c13f87968d7f1afc19247fba0aa204a3f2c8b505021f2238fc4430e3d1f3644c8801028a20e2394c5ef0abd1c7e407844711850b5607e90bd05a91c2e2498f588da704cc6f246c783aa17cc13b45d1870e335a16acddf04e9082e1e287ca822304442979048822334dc2968d4a800b0444887835d0222082c12082d50a7e) (ReplayFast.packedGroup 6 0xa0447b4397872e2322633c517076100be514802f156d2e3e00b8e6e971b381c268851e8fd31b9c3a9853f06ba0d7c1e5825f1bbe3be40a786131d4a36d45c78e5f063600e42ea81d3011634b43b38323171a1f9c3f4827b0c9a239447588830b0e20a2472c43d0ace23923f4cfa12032408c3f44c6583a606ea3afc04f0ebd1d262008748822b0ab408a44df846e137a1dbc3ff076d1a76019869c852310241484171892605c25d5c04317550f061e08ece98c7114c205849306fa007c24a83f08c33021c04080248c13111c30c453d880214f215cc60905711136301844c88f70cb423d4c3b8472437232dc2310cb5174661d838d0ba130ee66e838119c53006012829983220a624d3c9a7160d2fc67d18e0c94b3100c52c4beb884a109c23583f296ab154c5aa4bdba0822b4a5dec16505a52ece2338465081611e25d5cfb9092a08025d3cba7146e3b345174ba7974e308c1c98c48974f0e441c78c2a914711e423b845708490fbe23383ef11452e96233840b11452e3e78e8e8085330a641854b8d90221c7c696843506aa416a5c5c12f03bd29265248b8a970b32fc5fd823713612e0602784c31f8d2dfe4d98393138126261c58cd892d325a44c445a98c06159c2d44b798af6194214cc25705320c225bac6050869253e0f7846b037d251e5ba8947070e253a5bac393071227a23f4cb7916e90286050825a8fab361c3ea8d3d0fd129de53b842696f30cd41c38c0e96eb0cd45afcf15146d0086303802109010a16131828496af042c08181de85fb0bf42ff4b558aa204d25a9c0a306f121264248220817b02dc05e8024967f0e0c4eb465f8b7617fa10fc4cb043d099e1338e070cbd2b4e0b2802503be04bc16b4acf894a1f462cb87d08a77183c29d85f91b312aa63be812d08492a6624c835695170e0c53947b384621eca3a4c02b0e912a161aa802494932ddc1c38b80906b292441a4a5794ae0e2c6d44a799836262c1188b4094ef11542124a719ed601e2537c4ad095230aa535c18120292286450899694cb288c0088bf6944305dc0bc89528b2b165416948cd83e23e0a2c8c8cd14420bac2c84a21944220a2530c4f50949156e80083ed0ab5176e2ed847694b7210443a88732252212a52cc9a7165d28fe04d83b28da71b4c6f44a2185be206a50fc88311d61a1446e49a18036268250ec54d1c79286e084810103bd282e3258024934b00141b0473f9bea1cfa3f1c9a51b251f563f484091b0d0bf617e859709491f461a984d28f931f8c3e487e10fa244a43ea48f1804e20f453288f0940f436458c4a05940a282c1c38a069353111c3f049a7880a101c6a445958b32165425247db87861f6a277c4ef0bfd1f6e1e287da9067009c2238832934b10246a349a1803e05ba4cfc1350c41226687b87c88f9b22643e6807a922705e44894937926e169c2d28d2692fb448c7b14949863e0c840ea8dce926f33042d08cbe926b09141b4492ba042406a48ecddf14c1245652d80f101da272a489c17712b10cde19b84728447088c397890782ca077a481c1db03aa06f2480c1b70366077a47fc3eb08e91dd62028175200e0e7435480090ee9216676c85a110b21a8214cc29909491afe30886be91fb0ecc1e8471b8b42100c38d8ed891f3153425247b3809e130c7b647af824e00920a0c7b302821e6c0a28794828305040a187ae8f671e8c3e4813f0f65233601388cd103123d60cb846291df095c27a48e18b7e117a469c49904b522d676f8f54915b181421948a38b7e1192437cd431db63832431c42b023e151c7a58756832b06540c8802490b3186c24145eb8bd6211461f83811855214e1d18e969093018402e81de8abb04cc2ae891e8fff014411c87fe904312ac6e247ff82e600ac03b47fd846e130c7bb469d88121a7471c900482cf10d40b381588ff300dc2a147e98ffe2cba3c9c0a103bd1e460f88ea28b87077c397854283af066418583091bbe37842e1405f83ae017a35dc1d70d7513260eb84c88aaf075c2ab40e583ae039222ec1d708b91e3e0eb90b88f13075c856454d83ae15323c3c1d71b3d1e160eb8b3e8f07075c477412d83ae04b2346c1d70d191e060eb8f0a8eff075c71445b983ae16e2265c1d70995178e0eb85e28a87075c2a1477d83ae37722ffc1d70bfd077e0eb81de8ef7075c0d78542801f12ac007477982ea1d8625987608eef12cc74347758c5e1cf23b9c5471ea11dc624d85808edb1514150476b8a563f1a3b4cfd30ead1d9e00989068ecb14ac47b47638086106c0354761855e3a723afc22b206d187621587570c3a3c9a3aec03702a91d6e00982228eb30b1c17a434980660d223abc42b0e391986330862d0e791d5628c80188ea7005470946bb806a1aea3a8c7511042111c470475188861114414471f8e3e230c22288148e9f381c70b45fd8bfa216421e88528bfb10fc48e41158a9212bc2e684e70aea1c3c33381150bf91d2615a81730a791cfe39f816708651c6e35286a10de2186c38d47478a1614d229bc60d0a6d1d160c78fe68e8711ac1be443b8ff210ec3fe405f80c6017a070c0e10049068e06180bb0c0905761ef81a308d205723a0c3c903da39d239fc4311c2e164c14f44e1847e404c10043ef881e0fba0bdd03902f5137e29780f500f218bc37d848389c2120c26f473d80563d0a264c4c9211d)) (q (ReplayFast.packedGroup 6 0x59416b40858bf20212513c01d1f0d15662f882fc860f3e8c42a8307060a156483345398a722be2299c4d70a650ff66b98d7d07fa34d2510c8551f46350a17ec5f70bf60bf250fc88712120c44479420b8786082a1c4c389072635b2505c5bf08cd281e4629081004d276e7d680788fd30e341c18cf68fbf013c26187e88f032fec4d880ed14850a9e15382b505522b2a153caff054e31e2396c7810fbe1cb24d3c033005a256204ec05f03be02740124915922a03c407a8942929f289c60a80ef13151e4e04e87928e5b1e0439649219bbe097a47dc3a703bd239667c8d09070e345a461c39313b522f604a8a3e916305cc55b486b814a282a421c2630cb5204e5bf89409017332c527839319d90b7e15682b71591057e0a881af00be009201bc2df02be00da3fcc86b087a21da3f4ce6309b51bae2bc857b094910be212842f0dd51e3e3c780c48fbf095c25242df85be00da3e4c09b04b213d23c1c443004d17462e88ccf198a331a2d5c3df085a16aa3b0c38b19ad1d765108e4e80cf0d5403340d19ca20344601472d8e5a1292375c425084e10b432a46018bfe13242ce45f587363f222e1c02d00e515de25684b119e115c6016803312ad12165748ccd19e61d8463443358aee12142b842df866a205416f880a866b0bac19a44cf9bca36dc2188433099e2d82174c12f06150b6e05382a082bf057c17482da89c70c34189891a88eb29644d3417b885605ea081c103077a0f243ef4465832e2d4a231cd7317aa357c0e38ca288af443423a43bf83b23192172c8ad08750b260cb8466845f16fc23140558a522b1201ace3f00aa0bd48878034825712447534037804e115c01388b105ca202201ac05505ea00dc01a875302173964062407f84ba09ca02ac037006a0154083807f020a03fc05c8e2d0cd605942f885f3025a241456984e309ee17d41b04055806e00d4045875302ca2e3c02a8f3c82071fb41df892081f32ad460f82af17cd015602a81f11b6a1e0c2f890410542125476940df80663aaa053c12b171502163e885b680af2ad46078c1f0d3a2f9a01bc6eb06be029c01b86eb00ae0214081810b0efa0562042c6eb014e015c081810b0ff2396437580a700ae01fc23281d90216040c3fc8eb90efa0f3401b8085000a1fa417a8e17045e0b2441f85d5004a38b412f80df0c02253c052864d11ee2044191827d0bfa239428488e701f22372232c10b020600dc2e1422f8596170a02bc0a7006e1d4c5c78e8b01161d7402b805503e239646da878305ea17c45d58bda814f1bac1af80a705ea08ba053c0a71179115e1768c3e845f443c11740df84a2037a22acddf0e11029e117910f05ea1bac3f4822f0216040c0428005076a385c01c8ed30baa0a3424a8425084e04b422a83f308ae114c5f58b570efe029c0b2824904aa094417a8e170c9a204447b827d0646239450f422f845e31c404280050fd2210c46190d71cb211943e288ed05021c7a232c4650e3e249c33e881305022bb456e84030f9108be78e8c71010a1fa41178427084a0f7c86b88fa940b2814503838b07262c02638c7e905ea021400288c39c2e08be3f38c7110210216042822f221e1d4a45ec6eb06ba22f2117c0850ea61bac117801f002a05643ae83cd06be3b4c249829106e611ac1bb422f9e3a0bd4375808506be1d4c1ae8e171da60a3424a843b1c2e007c2138beb045d16ae2758376845f1bdc1484085845e1bac03f8085006e042c081877d00490c0e801849f0b550b9e23c8372830f0a84181825e810b1bac1af80850dd608bc1ae82e70afe22f417a8186917b385c21d42e78dd60d7404289250876385c39f82e6810b3c74375835f0dd608bc0858103084a04b4042807f004908be3758b8f06be08bc01b8e8b1f7e1d7404581f100ae015434687830362396419285f105ea0b5c7da8d43083d08be78e822e9087435c2bf456588ee3f9a16dc2db10850cd60af82dd11790b9e17a8895004e230c1738ab3181a0abc5f2422f8dd60d7c2b28b8f066a3b4c7398495053e08ba647cab713fe0e4c562422f85ea1c7c1178e52866b1594375835f171e1fa4212842705ea435c72c90ef0669159678e86eb06ba385c21d86eb06ba385c1af8b8f0fd20cd61e8833505210dce6138c57072628ca19ac565084a127c1b983f285230a4419a481382820a043e647978f2e204a5afcb5f1a89197e308865e8dd738fc4d28ba68a9b1bac21344efa13e1532275c4eb09dd323615b8c5c99172ae461b82b7182100be0178033006227fa47dce5908ed1f963f288fa8fa70f0c3e94a2d945a35ea3eec1270fb9176e2ed842485cf0b9c03d4c3f85c620b261cc895107528b66af838b14f50e1661c8a2d070a28da516c391070628b261cca2f18720e2c6244385870a30fa63fc7e7078e23da5afcff71b21282e16a8c7e88cb1c7c493827d0ea10a461488b5e814f065c23280a714150a461c38290945342f422c85fe85230e2c514422f845e30a462e8ac305222fd25a1c0a504bd08be1178b3d16862a441488b509907302c6018529181132063c68dde81430634050437f86fe3d5263fcf91221a3d522afc5fb0bf2157c28b46d78dae06021bfd10d06fd23861f288e098fb0954012439798f60e5a44aceb11812168460647b5912a0efc3da4c7b98f609f414087c098f723a413d87ea98e3) (ReplayFast.packedGroup 6 0x1b5c5a9828d18ce0292680cc570b9a3162052c4b9008e043c817823f06b243540f98df3064a17bc301825f014a42ca633c4b9047e0f341ac892117012d4e36b84b9008e1154535810f205e408411f81f3051a0c94086847f0be217bc0c0825f1bbe2d4c3b282998bde17c41da8359086e180c14c86088ecb1b9c1ac84371a3e1d946904b8188ee102c5c08bb30c0617dc63346d788aa109c22a81fb084a29ac14686d71be12a960d08a68940b25140ba8a048f131e24326468384c6014c3414a97895e12a462e459d879a421a2aac55512b5083e261820e8aab2a9454b8b0a88ab40bc81081f3051a11fc7e0825f203a1152216c42d099a15542ce4cfb8646295c15b8a048917122c83848d3a21a234c5054cf7809e170a4a3c60b0c1a23224a2c94712892e1e6bd8d790b8e2e1a03fc23f00fd31e65618c7912a533be5d08c5d17ea30a462d8ac308120452032c0650049319e23385f918cd028e051837a8ee312443b84ceb8fc62cb2319c633028d33761578d26962b2c544cd4ca3a246328c6a684af1a95328e2548cea8ed73374651876b1ec644ac2588d248ed725ac4e8897f13a6130c3b54ca3994633fa675c4ab1a9d26ae08a89aa99c3262c5a0804f19b92a5e54b85c7161132966528b0a99bb303c4c5912b1835336662d89f904562e5266bc2b718bd329615b8d4e994733f44e28b670b8e2ed22e1c5c3005a38821f9c49f07e52f5e6c08bd71afe329408a8d1498df06046f8438987120e2c6974bf388ee0fca52bca5720492e7e5438d8f0726351259ecd2516620adc6ca4a299fae01e22e5c5250b9504d66168b9b17d2045461540dd83ba04d406e45db967a2d3c5a88115166d103e60c8c5918ae2fcc08a8b9e811707fc045853e83af075c23b408b881e1f6404586131b6a3932207c08b081e176a37bc1b921fd176e30983cb1dde397c0a78ef908ee3f140e88a2908cd0f7e6808c6f055e2bba1d4c23118b9022e04581ffa1e61a1a045ceef084a109c23b83df0dee3bbc79e85db0d0e07fc1d481fd01151bde43084251dde109c23b83df0dee1f9c357829104f620440fe85da967f2cfc4ef4b1592f6262c4ce8115130d176e77786870bb619424b9cd131afa35ec651811517a9253e4a78237045a25ca3e4c7c904b2097a4ebc387162925164ef89d707162512665c01f07c62dd239fce170e7d1e265608bf3055e3162300c7890c01331649f8231141d3306049824a9957308c2028abc9503192c211490d921a387c48842e594863c8c17249f193e22a040768c4a992700f40ac4225899608923d8c01f0532096a301c5f10f61173e30185ce974b12b45d246b993a208ac5b845db8bb611e22fec6b90d7a3bfc2fe4c759c7e0da253dcaf914f6348a633c5ff09a616fa621c895192e009a5b7cc751a36341430e8b6e8bc705442f149eb93d632ac6214bb994863c8c5ba409f813e319a2e3c22b0b8d2e960168bb888a308b422847399e7a1ce22cbc59719250fbe2df83ee8ab712542ad4b818b7e2e922e3c52b1701075e2e381d68ef707443bd41c986560722567c3e1159d1ed649883c90fdd1b1e19086c7063d0ef63da83c9077a1ed2657c72f037d0ba60a9815100490a7614f82e9053932ae07a80f1129532662c888ed04fe1f12310c6210a3209da02dc36106d2016c74446398c7216942d38d8085fb2dd430282fc992f326464b4c61804e0a9e1538c60994333bc2d08cea99372fec60682ad17c9326664c8ac70562307a64cc2b3056a2ad264bcbfb181a0adc5594c95814e0a6a649c3530861146e4378422875b0d3c28d83ac96a7076c5a990ce99233adc13b8903018931e61188a909887265c0778a3295970d6456583d08b0b372c51a42138426161247ec35911f905ee0bd8c4298e716141124c1798222d0460b861d17cd31c660d85a1183d31a609488ac98cb2b243e947ed87860f143f64c0181ba0ec2313c4470c4d18660cb8a0a810f021c30c825184a22b4217ec5f105f92fae35787e704fe23da402c24500691ce67b887388113022401a47f7900a0c3c22387f6972320e43cd827f10310fce20f87d907e5170624b830b0b820a7a4a7c9f504562e420afc1b502bd128613984a104e91ede5f587b68d5f43b435788288c13193430484e2922b24544a740a59eaa029460047d9a1d6109a3dbc7b70fde387c3ec4805888e20125f5c44717d530fe22387f495a3188413948a9968e311c118899291272b4457a8d19055e31ca271c4e311520c3c4494979845a08dc4bc489ba096111c271889a97e3111c4174ad595aa0ab45974beb8f3a1eac3cf91290f5929ee1578c7493d7311453d80ed13d52f6e16288ae97731ff436c4a6ba04229ac80d48a39146109a182c03d1bda3f0c0928304971f37b45c5d0ff0246049450d469780863d3c34b4b7f847e386a5b0c04300d52b465b08ad1056e32a25b0c2ab055a2c825abc46f0381188e3118f1e933f09cc0ed81dd133d2d4e0ed81d503750eae1b483ab06c929ae0a8815314d52c8e7038364960330645b789cf19f62ee45918d1e8d2f09d428e82730bf617e431081270d2d2bfe310827695a736dc36a8e96959703741d94ac98206159c41d40e18c16181c306893081bb03740704a5997e2350a3d8c5f309a50ef61de87b091f73fbc47d42fd85fa10d2521c0151e651c660588718947f))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc72c8fc51f4a048a2f1c6970d8d048e17984d9177903960b481fd04ba055c6498f57035e06d472c868302461df411f824509420eac07243fd8566009a0b4c1690c8e43fa0b4c16921fe097401e80bb1b6a05942f885ef05ae23545d5416984ba440c24881691c7e3aec403803d0eb243fc0dc81af036a178c4248f2302fe1f6c1e883fd12e505a672c83210d8e3e942f8816890f72fd462d8ba1022a317241acc9b054a0acc00848079dde43fa3c4c2311ba23c7a089ca3f05ae02fc81740d781ae044a3bdc1750a791d965528b0a8e5320d43944761832a3982394cce30ec2292a347c68f10f621e2347c13f215510c6130822085d31ee445b870d1155054e0f8815305d202ec65742ef8a8e3f82119c559086100de39480e704662ce402782ef1c7e2efc0168bcf046201d4312867f1e3e0aec17a803717610bbe1198069179e091c1198b3901ce2e741778bbf005a12b43d9852b17a10bbe113869905de039c7e08359083a10445e38aa7179600ac215906e85df2e741198b3901ce2f242978bd109520e343d98bbf00561d92119c233047e443a119cbb704be1a3c01f8233177e030478d8bd302ae2a9c20482ee8d1f0fd41198bbf17a212c406082ef154e3aec7d28bd3175217342a482ad0aea1c4c3538ed885df2f4401f910f05de2ea42a1910285df04741558233177e12c47f18bd30b9a152417742339fb608ca177cf4d0ae908ce5d88b9d0466039c7e081790d1e01e4553862b05de2f3420b8bd28ed705e42d384de8ecb3724553472981122602347c419179913f62d2874885df1a3c320817300560ad42d28f690e222f2c08e8ba91c7e37d411382bb05dd004665c801118da2fe465d852b06360c7c19081d30be20b4c476419f81de067a008c805135e32ec65c84a90022322471f8fdb044e2fe45ad852b0986013c32d8f9b04c61be45d6862d04ba3d6c5204011997613f4008838d148232a42fe8cb489fb20144d78cbb0e5232e425484fd19123f6c3b544fd8e522b6440289af19761d9437380a501822fe411b852b09f91d9665d84b10e5220144d78765047e1dae5ad8bf90a56196c12e826317591d9601f910309262fe411b852b070e32d464f809b1c76380c062903b08d606dc72f88c08e5332ec0088a408d73114c7c8434982ea10141a44699848a029229dc979172d12362d98311100d0b7e16f90c915d911b61b283a306d109e63338698834710d40d183be81871d9435c84b501860d6429d87290d02240c341841108da21440368435017603041ac8e6d015209e4382848d0ee509e674b82790ee5030e39486b90eca1a0448184b50d061044428806d086a15e406080a901860d9c29d80350d2a1dca061c6b9096a1d94341841108da1ca4340885100da10d473680c3018202a43b58e031f2216e4648877391ee1f9c38686ae8ed71d9435c87290d02240c73680c11e2e23f23b2c72916ae3f02394cdc90d7341cc7e046b39a5a332c54241638be2058a341c0c3068119ae3b884b711f1177e2f085df0ee212dc2db4627965a275c5834543892a1244513891e87830cbc3b9408b8dce022a133c36d078102de02181f304ce1df40ac80b70a85099e02180d301aa035c0c087af02520bd41338810822700d408945fd83722e3a2f2c1010ef6286a05bc035016e0bd22aac57f014902de0a8815303e60604086877b016e241a28dc4e70499131e263868288ff1b9c3de86e720e911c6096863a81bb076c06e442f885e0d92232ccef183511561c38c4117da04545ce429992ee33620f7c6b9046e08b44b541bf80ea1ad47c041978be21ca20b0c2e9087502960cb810f032e4084052823f04be010c0fe829902ae290c791806b03de06fc0b0886b11a60a34238429994d639347d2828d04be29ac14c886b03e60c942f7864b0e110a66535812907ea40bc73b835916de0a6471643d998be28e41c98c2c832f0f64052803d0dce039c0608ded02ae3f0c1fa823f03fa09740f983250be224d46658e77032e103a1ecc0a501822e3a098c35502610a762fc8bb283b3018c0b7419f8a521eca0c8c40b068104c630290d4814b029411f819105e607cc19285ef0be20a3401f8227018207f412e8131033e426c089847f01aa06040ec836719960d5c2f2849b0c960a743c441d983021b9c073836719961794325819791ee27bc0cb8b8717a9065e29790de826302e406081f3064a17cc1ec85ef0be20a341fa80e7076a0404098819703b20f341ac8d2d0c123e8c24b8e1908ee146a0ecc3f501ce155464a813519de176c8968b14832f338460e898b18362ad454b802b06b231c40ba8e65182104c605c80c1032e11541e683591a5a17f40ec90d50cd611940988a808bfb0ed4185860888ab02e4060855511460ed450d86050c110e5629589f4832f04041da80b9018202a422a83cd06b234b4357839503b243540cb84770ec90e56326830b192a29ec19c8b8106d617f41ca45e581aa036454c86b28aab3e8c06085e488ab042408083f501ce2aa433580490ed50646052823f044e3f0414680e70182097423c8191210a31546138997169629bc7b7419181ce0a340608479160207cc19285ef08aa01ec44d830b032219ac02486270aaa25f44ae46278c4e412a36bc44709c511563738b5f0faa33ac1838a210a561f3456a8a1e814b11545359021021e) (q (ReplayFast.packedGroup 6 0xc0208bccfd04ba2f0c6a6808d190a30a40618d3f0aba37d45bd82bb009e08ac7ea82631b8e0822046c2b7023a15240d34061870e0e2c53383831a6e00fc19680e7020e04044ee8c29005609740608bc303ee024c030910f1fc63c6c5bd8273044e013c7ea82630cde18b430f8071027204ec440406199fa35342e68cfd1a9a0adc08389dd02ea0a3441e400d806e0e0c00680610d0212e44638d811cee35d458e808d13da3454061c11f056e3d346f5408d870612e473b8b1d118e35d408f8fc107ea1a046c0835b1aa610ac74d870f1bd63452006c03707160e1c0618681001a3f041fa841908160d7c1ac895f13e627ec4f1811f08563a6c3878deb13a1003601b83870716030c020800d083206e45c5815a801b00dc1c3838b01861a040068379118e0d645928b0f0856023456b824d0e7e045a126cfdb15862a6c115825d0cc63e6208bcae902f221a2046c359161e01444638b2508563f041fa80371fd21b14356834706de231c5928359161e3f041fa8fe90d9619c412e8aab0a360be457d400d89720e1c1c580c306b201040c8802b0d0200346aa8d5b02ea12bc2a3808d0a7a11043898deb1a0d023615b8d06801b01041a083f503221a040468d8b001a0adc68e400d80a20034337862d1e921cf2006c681008206441a083f5011a362c257805109ca093431586f10c821c440068117023a32b412e8d1d17ba173428d857505ee1db2126c17500561cf4039825d189e2f7413d8cc0849738fc113842b0e7a3a6c31240c39b863f041af88c71cee0d641fa894d15062824536808d8056047c21581751d3618947a48f5e806f00dc5398d69071213e401b8a731ad20e240618d61162e0d7c4f388c706b235940558d50806f030c6b084f71ad200dc1a48d2f0bfa2c5c01984b1080a0cec34f86a90d4a199c32286f10a8235940468d0d1bd60edc6b7408d807e09740628bcf1a1a30f404684e71bd6092c1268d6f04c60c345c18f691fc6336a2a0cd2f09622c5c019840506761a7c333803f04ba03145e78d0d011a139c12682f705f215021a4c03709ee34bc0618d611ad217f458b80330962066c0d981b71a1a101401f825d179e139c2e18d6f056e173408a83491bce32744f38d6502661aec3bf8241004a089c1ae8b83011a30f42638d508b8734341db8d65081a170a1dbc405023e0edc4f385d519b60ac406f43b782ea0eda2e1c4050b86279c0ba807a8b87175466d817700f500de27b8d2f018635846b485fd162e10140618d61020e279c27b8d2f1ad217f458b80e70962401c0ba869f0d5233dc2e186670c5e2e0c003804900a201e46a8822709a20884130825d201200da27bcfc109ee2c5c20c8d688a83350c64e40c38cca0ed40308d69018619e42a08b168cf310640dc84788a830ed403083830cca13de6b486811ade231c6b28d0d023e151c20382b71bd61c3c38986c30c860f6c388842b13ce0d6c6a840c3870635a433283b501861b9c2a084f70ee62c5c044867906c51dce06087148a831a0487940c3870619946b4868121e60ed42a080c300820ed406290e50fb51c5620c815680c301841c88a8a80c3018453e455b893e156a06bc0d71d691bde19786f68c7b12b47b3454d871a227a29bc0171995061e24d853682bf00f40af412f825e061a29bc49511c10fc615a87768317062c81042958d6a1cf204fc37d013e0dda10bc295094a085c14f40fb81f618f429b43d58a863b4a194c807161a2cd4194839314190ca63b98b35158e2ccc2958849100e2c34258832900d208dc1ea838d070e2c8458d8b2f07e20cec5d286a1153e186c11f8f6711822c44236854d01b6381a1f8c3f50e2a04b671d8453093e0f741f88ffb025921264038b0d005a1dca2fac02d0a5640b42fa8848900f0de43b9c80712c51ba611c85a702f239921bcc379158d0f56599832915da169c0bc887286f32ccc11b8b35095214ac1ea80f506f22c821eacb3307aa283459a852b046e0ca43b987bb11362c441ac8b210ed62bb412e823f0dd1226e11b852b09523d9c37d867b050d1dce5998b350a5612a411b877316420d6458884c11ece29c43798617087e3cba3b9cb3307aa28343b58aed1f8201a4052833d22051ba655785c7153d0f565998b35091e2c441c8835916410ca64038963166a2b1c1948a0d166614fc2478b1107261dca194c32916362cd477a8b35166612a44038963158e08dc29f852306f30d645888f670de6185c88b8b29118e2cba194c03f0dce026c29f80c5065212e475e83cb06f211ac5974329966a1b9c29f825d155e139c0fb803f0136031459984a9100e258c56382371df2148c5868329005a2cbc0d981b711362c447b3884909821bcc37c839b0dd2185c35383791e5e0cec22983d51651226e04d83a300be0de4700845309322dd43934849895a08dc8538f8a900f2b1c01a822704822a7c59a8b33098612a429584db0de6199c33f8451155e0974506839107262c841af8b0c8ee70d6458640618716358202ecf3d00ba018448046f783f23d82168ce9705a118de18f863706411a366808c188bc7091472c42a9894206be11f8e5881cb2f9c60f82a917f5032601e80a904ba201c0b481fd01ca032420e84130bc643fc05d815f115a1dca064c6f7007a039487f81af036a02ec064815f0d1a0d9234bc2f904c62374223881c8247) (ReplayFast.packedGroup 6 0x38fc03a8fc107ea1a6420e80e715122cb401481bf02ea01ca0d6c07504bd04de20e857e816b013c39e85a104e501d625c8fb71fb638fc12e8075060a02d459889f918b62e545f0802b009e07d409b91051ada0cb40498fd505e6125c3378df520ca187a09bce3f008e1a642908d8e816b01d412e8e3f008e02d417980c51ee2025c2e040b59fb612e47db825d1f46011c71f822701ce1a642908c57016a04dc4b08aad153a407c58c4137972627dc0ba8a2904c62f7a05ace190ce60744813407584ba04da01bc0b5006e01d409bc8d50bde36d203ac075026e321c0d08d4f1a8635042a38ca3035a00dc05a8bc51a96081c5348c2b007e02ec2708b7d098608b413188ab08f60b54698420799fe01d410381ad026e321c6a181a11a9e35042a38b0b1a963e5c32187130d9104de0d68037016a2f1403a8cff05f222cc61582e904be03043e34037806e06b409b42e984f60a04467886111e506b61038b0b00ea33fc1558ca5190e068678d80171f6904de09b89df006e33fc03a80b5178a081c5858d4b035a1d940d0803f185608dc459831105f222ec643828d09c23c6c0ff90f304ea0ba20d6c879046e30aa01bc075006a081c58580b500ea33fc6a589df035a1d9418a87f50fe20aac6528231190e3c6c721803716f90c561038b0b02ea277a0d6c2071616277c67f80751a9600fc6158f1b046e32940d642ffa206097a103c0751c4a41f41038f311a95081e03a8e2520fa02d467f82ad190e097c099c16901823e9205ac07519fe352c12e8a69026e277c05a8e2520fa30ac11b80ed02660ab46438543068e2df2099c0b70f7102d603a825d19fe1d945858a69026e277c01480b51a62352c0ba8c2b046e03b418a8073055632945938c871a8e04cc31d413780ea00d205ac075016a00d44ef40b580ea09746158a69012233fc6a5823701da02d4712907d068e16845be8543190e0ab401340b594d200a4585876502ea276c05a407585fe2f141a4824513be081c0158137047e2df4027822719fe0974534876500ea18a431880b5012234c42368dde85ff09144ef82071a9608fc5be804f1856089c17f4349840e352c11f8b7d048a277c0278c2b044e03b4534825d178a0bfe33082fe840f09144ef8c2b1616081c07380ed019229a2103cb0b00860d247928d41048a08fc5be8227040e29a406480c1171e24d2103c9df1a96130c02780a9219a097c312836d0cfe36bc15d820686db321c6a589df009e4334312867f1f7a098401486f7012234c4236837e86932c2c12289df047e2df461582271a96353c34c80c914d203b41a3c04f0b424334139c6b504e50c5643c892b0f7101ce18a8073000e002431980b4862b18ac31486410c6243ec0a3430381da03d453f4301899e2e3217bc40909663dea13cc47f0f7509ce1188820849b05fc700424b87463802106c08b07a108262e68b04839f27c407780f51471071e6c0852b189506fe69081a1151106ee0f881ba837305d44c540e181c212020d3c5a1169904d609a8c0e827701440df413981e21faa08dc4b9156e124c2018ac502361c4c3538ed9200a0e1c4a9802f071a2aec5608abd1c760d7455f800f1571046e09c84b9156e100c2538ac50b42158455a85cd066a15bc64b84890a8e046a09cc4b9156e100c25385a115623c841568ab482372afc6fa855d05762a443c4880512a504661208034822f106403540f381563472075c0eb01e610546ab40f381860e440758359082a35e2075c0c30722045c07980eb02320d6427c8d7882330e4408b80f301d613e46ab40f381e604641ac8d57118e355208cc3911af2231c6ba41179b020d646ad40f39f120e4407983591a0d03ce7c48d1481d72c741ac8b0e818703ac54183391b86030c27f8501150e3f041fa80471cee14845048a8d023e151c71f80f314da10ac1ed86c50d5a1d5c50c8fdb0482294427e894c81e728d4504835906b629f429f810f129a03d40ba87a8818703ac54180470672370c0798a6d06b625345438e770a42282454680c314b903ce0758a831f820fd402383391b862a1c73b852114122a3408f84af0a8e10ac1ed86c50d861ab43878757112e286415a8fdb14a103ae4638a8680c3318c2058341002a005c1814037802e247a006c00d006e0e1c6a283831af20d646ab835f13ea3f041fa8d1f00c22cac015817501d636142088d91095e173415b80f319621cfc43740f3823a15247d840eb80a23f041fa811f049501861c18d79070e35141af89f506b2355c0288fc107ea0e2c5438dc90192104c6c88d85095e17342a3842b00c21c3c44b856f05663284038c0a51c7d018630b86c3068e0db41eb400d806e0e2c1c18387001a299c69b80610bfa2c22030c037070e0e2c53383831a6e33f4030825d178601c466682b101d612dc07985c9217632140e38d3f0aa210342c140f384ba2f0c01f80f305ee0be46428fb5003e042a079ce3304f20c52075c037070e0e2c53383831a6e33f40308071199a0ac46a68f29199901c667e825d178600fc03889dd0baa09146a68753011a429464281b3036e0f543bf8c2916f600941ae8fd5026634a43378d3f0d621d5a038c2d904ba2f0c04981f7007e24e4196802b02ea045c7f18f1b16f6089c0278c291faa098c33786690c5a187c32e80710232046c08e820d041203ac07981cf098a))) (q (q (ReplayFast.packedGroup 6 0x94200cc2130031046e08d8ac282b314fc3ed413b81ca009a09bc25f1eaa0a4208dc11b065104ce20184050651045611380350229049e89488a4822b049c099811307260a62089c133024e089c08a8137027608b4089893d081200fc78d853a827704dc099811507ea049c113894d007e3c6c29d807d0812257a09bc133022a0fd409382271c9608dc115803f1e3614ec03e8409153504ce0938227026608dc1158e3f16f504ce0938227026608b471f896c8267089c71f89dc822b049c113811503de04dc089894d12be3aec14c853b04ba04cc4d589828227049c1138235045a25a449e895102d204cc05c8112826f04540938227026e08b449e803f04ba440c14c8f1b12ca124c29583870a76139c85b896f129e17340df809b200625c209bc115024e089c4ba894d007e0a6478d800d0a760974881809b129e173415b898309260b541318e0311ae11a44684115824e089c7258237045600fc5b88b9504023c6c12e8493092a14ec59d811516b20e345c4800d1c02380c0da894e824f089c09b8e3f1c8e0564093813b146a097401f910318b629e478d8493092a21ec006838d1c02380c62a88a9036b0e9c7d182db1ff60a8209dc12718b604dc1138e3f0726391a093c137044e38fc7238231169e04ec113812718f23aec09b82311c7e391c0ac825d0266176c53c4127826e089c71f8e4702b21b6435186ff0462072409381b5141e09745a78a79166e173415b84e70cb2135c85b41b5826e089c71f8e47046206d20e4c137044e38fc7238231096e440c66281b587262d3a0acc159080a31e20acc2271d76100c0934137933626641138137133a3c6c01f8159198904de11389991c7e26342b0813718f206d401f8cc50726266a0dac22712ce266471f898d081207d41008493133606d449f825d12f6139c1c68387132626444cb8e3b049626544c78547039106d6113899b02b338fc1c9898c826f089c4cc8e3f131a3afc4cd813702770e4c662413784ba04cc58a4127933a0ea45a84123847e150c10041059846044475d8105126a3aea082ccc70a7e010c09188ec81e315346bd407d807a0324069815902ae06d43be405995f62ad402c8aef15fa03c457a810512b2049c501848f00f9049e57e805915de12e41ac825d15e22a8c19581f709ce049c57c410580b20d7c57740f1956a041454a822d15fa14ac25490330de61bec333867f0cf61144551825d140603c41434105956a2bf42958003026e256411b80f504f208fc082413780b22bbc1208e3e80b304dc4ac824d00b22bf4120824f14060e1c09d80d915e5093e1c98afc849b2ad457e8afb0a562a5411684b102762a8c81982438de60776333867f08a104ee57e839304ba280a09bcafd0962000c55a8afb072614ac501838704ba2be45798aa3026e210c54a805d047e036209bcafd0726280c1c38af301cf026c01f833081b3440c2488493049a0882001c00315de2bf406c832915f62ad429580e712b208dc42c40e781b200d434c910e81b32bec0018aef01ce2bf409b8959134e036450180bf0172097455a8aa3205a171c1c3838d15e22a545798af500ca214c1d18e19020204243028904826f175488740d995fa000c1c98aee8007000c57d407d86b22bc2001c0e715fa01f4579838307162bd45018af9020e2ad44ac823706b2000c578407d95fa01f4501839115ea2be41ac806115e22bdc57e80470a42003c194407d95fa12a4073807d06b2041c55a8af112b214ac11b84c11ece29c4379825d02f2199c33f8aa315b611447ed8a9480fb1b9c57e8af50a522be4340832900fa1684329407d826e036457c80b900fa37ea082c76b15b501f63408035020a01f412180a7126e318209bc137152a2ad40738afd0b8e0974551413781122562001cfc109820fd4205841715ee0ca42a384ab0b4204ec2158003026d076e831863c824f1304020868103220ca457b84ab0a8e195c88b4045808a3f0a06bc1d501ae00fc069818103ba076c5aa80ff9c6238f206bc0ff0202029463a40d3807e060409380ff0202034c0ea824f04e60294100849101ae044e71682f50be2044a139c24f02023aec6e48934849f075418f40e5906a039211dcc471806312c7ae8abc840f145481441458d1e01ec3f881451011075e2158136837f1c0437886fd0956151c1e084d50add04de7a58f2c822f05cc1f840ef8e7e2962039c0ef00e615e47e0407381de15442a9841500e63f6c02381371f8210740df825d022d06fe7e0841d09723edc0239021205e2d5463741ad8c6a1a1a09bc4b91f6e105409b81ad037e09cc4fb41ad81de15442a9841500e63f6c023825d0192045e4cf8c571a422e4c5ef8697196503be25c857d01de105471b40ef8bde38b42fc8fdb0bee12e407785b709a6053c20a834f06b21f6c6bd40ef897215f203aca3701de3122039c07300ea011c0d68791022e20fa0d6c1ad00e638fc17984b9047605f4127825703ae095402382fd040d093e2058df508ad075e34385130a22075a11dc4170afe163442f420780e638fc38a81ad049e1a645f5864d158a335c60e4073835a093c12a8075008e01cc103834b04763e947268125061217dc0a78b7517d6315a103c075037e01cc1398206837f06fc5964273965a0704544827301da315a139c1750f29081e25c8fb713ed01ce25c8fb713ee) (ReplayFast.packedGroup 6 0x1292114c0890b3904c6015877a8027004c098403d807a1792001c471045202dc0014229902a08a4465845f10fe119c3de40038452232c22f887f004e115c189800288e311c488787bc88e3205411488cb08be21fc233c587004d08a614687bd08ce08a4464845f10fe19f45ed4467917e08a414687bd08be21fc0c1894704ca0c3401342298c1e0c6c38f881108c2053c11485fe88c343cc2bc8b7888bf118477788c91d72232c0e487bd03da117c3a388ae88c33bbc0e4839708bf009c75c88cb0cfa22fc18785b31dde232422f881503d63b5a22fc45f078a1ef222fc6e70786232222bc815214221fa220c0890e7110ae202810687f312b4220407d86e62e9c03e8290868339640ab409981322c2c2038d4e8477151c1fc842b07b5083e0078a2a82f7138c3fb8447061a0c4c427415b928a08dc127407d9bbe13cc47d403ba12e00ec7e0807d083a104c49b808906be0d6c4858d031a32345c688800f1a2901f601d808906be056c0ac807c82b701641af8089007614fc2458873107605dc65e403b86be14fc01d8fc106be0d6c19e80d10f1a0224091cbeb18fe0002068cef30dde0f8c600407d997a169c68a400180fa3f04000407d80fa312c0008417188900061b48001157a308c0198cab00fa312c62384ad096e3edc60184411fbe2d1a03ec56100022af40688e3f0246264c03e823f188e02d45a341238002425c11d40d180022af42038c2300660da401c8c470b420a1c15786a117de186c22b8123168e04544104001800212e4021834100021064622407d98061694230802680030da462388051806117c75d822704822d1c0688c231f3e1bcc33f807d0002083c15d82bd1b5e2fba03ec8051806117c75d8241168e311c0688c231f3e1be43538c4907260a1c51783f500f9034622f8ebb04822d1c11388051806034420e835b17de056c61882bd02f5117e4028c0308be312c230c2b31829117e6238f311895056e094855102b5115e7ae8c0288a3188c36c4441868a1dbc143443598b6168462f440f85660ac4194418b8182062c88443f1a21e252464c43eb82260d920cfc0290952067a1f2c00d16610eee0348364873f014c3b4873c86af101c43140c38722030a199c3b702290c0622f8ff9220901c6044807085f30ccc42b83bb0f51076e41c84ff107903ee0f680fa832714ac006412d88ee053c5d9410795d62b9c1cf8ae3020e2b747e088c715d2105c1ac82f90651041e5758193020e15c44ab8ae9025a1a8430d8ae7073e2b8c1c98a0109622acc3fe90d3070e2a4c56f825d15c20e8c7ba830083270e4c500819301360d5a0c9c3570726280401f8107044e15c44ab8ae9025a1a8c37f86a10c360e7c57184b11566091c29590d31f362b7c24383a310a601942818e190c0a172442c83eb032642ec1944107872628041cf8ae3020e39cc0ed439f95660f9456e83b5073d0f961c68aea85ab005416a43a19bc216520edcaeb06be2b741ae8adf072628045498ae91566045429581db04ba2a821cfcae315d214bc1cf895700760d6c575853f07060e445708ae71402018404d88ad11ed0e7e29f8aeb15c603d4574852f07222b9c50086810652168488787ea86af0e1c570412d896204b419d418d83e2063217ccadf001e2b92096c3f51f822b741c98387071a28045708ae715c604b4230423d847a445a168c56d06510abe2a482af10e10a6e71f80351645075e6f48357099a0b420e6c5d70bb217fa068c41d05f1012626081d6800f0ad405a8175005616840038e3f044e3d1c0248359148e3f6c50a40499c7e089c034804909be28dc29484830df218b403c80d11fb6283a024ca171fb6292a003c0b500d20adc15782b50b4212ac203836906ca0ed41a1829b1db21a7c35486a50d421aac31786cd0c361124214839f0e361dd442c873d00f2395c30381e70dca3b4400380490096121c25d84bf097a0e8436d81cd030a1c9c1b885cb14e90e7e0348237144a288c1b28b7f141d0a6e5228a3d16fe284a05ac2310169056e02190a31d72056a089c6e71dde0d6418d83cb06ba02a412e803f018a025476183d702260a6c78d808b0e3d0a6e373825d029e00fc06280970616026c77c8f71076a07f41f283f10c26397c17981ad0c121cd40e984350caa15441cf829b081d0fc637381fd007e031404d80971df23c5c8798e6d0b72144432885510dd60cda1f2c3e507d33074607838718250f960a786e70c6a203c78b847908ee083423383e51c790f5e11f8e0686070fa42be4075860601d2078c0f11a690f56013843d11090f060448368876f132c11043a989f6005c733439586ba22f20acc3b502b10e26264836481a7369c069890286f3309c1c68c4486df2adc55d838715890db63d78bbc81b705fc06d434987a22472111c26f04450cb61e4853281a7034c064432b94fa14ac53f421f858e087a18ac45307ba11c2182c34d07650be625b858c85d31cdc1a0429980863c92143c4ad067509e601f80c484e712cc8028df70d42122437a4251895204547a9424f801a4182126c9c113720e444a0424b801a35fa0c6c18d037908b64fb8395132d08ae2238928843728ec5268a470c3a2842109c21b1d8107de19485a3158507be09f8058839303048878035016e24aa0dfc1e70dca38440d441b58f26096a0b4c2ab055a0ca200ac015003e)) (q (ReplayFast.packedGroup 6 0x224009810e807b386412f401d93c227747ae895a8027443c14681f30146022401e80a50aaa04ac1b28e3d047e07ec04682290036007406a810d00fe004c38583cd0256028c114801b06f6007471e805f0ece061c2b2405f83e6022409580a304520354086825d0e160f3400d837b06ca017c1da8477033202dc05183b50dce23dc30481090d5e0be427f850c816f18241f4408da02e117c05c902e807b0bd4046828d0afe00f4408816d202e38f2046c03d039202dc14680a3011205142178810807b028c04483b50dce089c08a80c107ea0f3488782f5058e0b2c0fc8101007a0a3486580bf0152089c12e82011e36125c2498e0102be00dc116808d1bf23492046c23112c226144fe89e9011a26b2118c237005a36541f28cb7167a0bda116c3e9162a0dbc62f8bf700560aac17b415f801a057c1f484550269057e11b852b020a057c1c389c902d2268a060d10f018207e608a8227014602246f98b2283df11cc32f84788183030408a822705ea0b2c01e83cd03e6028c373828d08f2440c12e8325092617cc70082bd1daa189c3a8827d0f99060611883468147028c0448e3f014a443a084cd9b0ff1028e0848dc9096a0d641e680890dce3f041fa8417082201cc051828d0afa151480888f7001a08b42958ac11866313408f804881470a34385812b06ee028c1174109896a3f040238dc90302042418f418181124084817828d1be20c0c0c041dd9f76329a088c5bf11e901ae2958122800b14fc000811100d634dc0028d37095234e2002c00504c2077466388b911d900161b08001000a1fec11b89d883bb091411f89d90cb62dda0dfc4bf1dd904164798887037e2422035c001022234e403582271a6e0f040828245047e27645bb81231782097453180ed209d048e14181dd0ced04161e08001198e048c0f789d901da298c0648cf9071e04145c841ef998e0f04000864906420c7c1de8c988247331c1e087cb19f2041615982b11a760414581406b86c20004703811502221fea031c53f1f8212e4023835b0112018c3c680d10245018e044835b023212e47db81ef00d60a9c0318beb03f10a9e044811900d607bc25c8fb7008e36f417487db0232435c72c806303f211dc64c8cde8317317415a8ac281cb4174641406b83de12e47db80470a7e00ec0c5806b01ca0a9c207905d124d0a9e0138639125e14b449340e583160d6c02382e480d722540138c9700d603920c5c4b91f6e07bc01a853f054e000444a8027192e039420c8fa50bc21a340c587b4854f12e47db81ef007614fc12e804706b6022415383b120ba1ca46ef80d111ed0ec62078027041618e2153c4b91f6e0d6c0f7803b0a7e097473b841307d61ca4153805283df3f0425c8fb7083a104472c90d70076443c18d831f064218dc1ad8fe503a207542f785f306120ec40f7860885a3041c1fd840719d1050e0a182d084eb39c41fa834108ea0fd486b8e5908f104ce0998d3b080e2c0a0afc3df02d2004415b8acc828b055c0a240bda1ae3f92031c49d04e9004e0af80bd0026018c02f89010e890fae64084c4877b17c487340fb8a1603341e480fa85f32dac5b9838716cd0bae3e283c911d907be41d87d3077a0be409f82eb020d040e3e983bd020607bc17c43e19d7211ca1c7c9d902e62c0a078c3d101e10e064f285ed167d0d160f684a2828b281c0a2832883df0c4c0f7432b82ae0504083430b82ea0ca215ec0831c020dca11ac3eb06d107e661c8000838f12dc88140f18fb603c20bbc27f0ea1033e067850901f504e64f780ed065502662db86110bb9014e01a813904ba022412282410bc6435c18f8949064207440e985f10bde438c1858053038e410c5f58609183d014e09c8245063e074c19085f121c60904044825d00a602640bb8c0d1b620d6c21b88f6838f33941f8800082ef02641c68cd0813317cc13a88ed1932026209cc035046a022401c8053048a02041208e5921ae04e47e28fc3089e00440e3817712922faa0e3c1f918ba303444a8a9716a2314c476834509860af4197854b0de613a4488413980a608d412282410272310c0bbc42902ee23b45b28a5519e6130c12886f30c2e1c741c98cd506b633420bbc52b07e233ca09cc053027223dc21d83f502ee14ac6068c2d005e0fe45a841398112014c1af81390f8a23b41e381c6846b00d4122823503a613642664235806a091418f4177951a0e4c6a6413994aa0e4467240998a523172029c0890132032454780531a9e425c1af892f1b063b9c62f90510271014e04c880519ea317c04480c9151e00c419c8d95046a05dc6c1835d125e0e046ae8f2b048213043798b990cfe0fe402983231f5222246c986b917c505de04c808901920e3c547409982322e6419481771a9e02640198035048a33d41fc8d9482ef0ca484b835f125e33d46c181771dce21cc8288c5e870324bc00142df8ab20bf429b83e10ea90a9e2d283fc840f0b7c15341bd840e002a0d2c8e50fd2343c1c08cfe831f07c40c781a5097e06f2269c447000513368718034898b22d47c844bf8182032225ec94b118627da247c01f18d1122615b8ab0890f05a407c42ad88f60ca402c82ad15ad11ee23d8c77056e004223dc2ab19b911c63ff86b51ecd119e01587de82d71714477406782d6019a16fc40f05bd117e2c9855a875310441d4445789de) (ReplayFast.packedGroup 6 0x522073c9c10672204c1c380e7136d00660fd801884330d0c10c43b783f6369406243b1807e0312196c99d056e254a17bc0d716250b5e06a8b8481f709fc07d4017802e123a005c00b0111088e111822085ab0f0c76b42c986721f8a153c2810659073e03481ce853703441d8413b912a04ea13dcca10b4e16946c84055a08e015456140ed8076004c29580ed14bd022e33e84a11f9e1b1a044c27b1dde0a6c04480a31c7e42ec051808b02890a6e13d829b0d0e143c72f81d303a2184c77782f51df2053c16b83d1076d022613d829b0d0e143c72f81d10c263bbc17a814f022a022416383d084fb0d543598b7511fe009213dc2c907960bdc13e827b054d0a6e1e5829b04f609fc18d87fa85370a6c001831b05a90a6e14d847f05ed0a6e14d811487971a2408a83cb0d12053c3098eef1cbe0c6c343808903a2087c28783d180360a1486043cb87961a241408827088e0b221e5c3cb05910f362238228831f0f2c0af4143822e17240ab857f0286063a1e5c447030d0f06009823700750c0e825830280bf017c11d43bd869e180a1dcd0e50189015602a800084df09bc34a4205876a081406842f7888e0bda1d8c0d700010e3e0bf8376824f22344538887024e22420dec0d7037a0d3445e412d86ce0f2c0968364853b0e3c04b8095051a04b423b829d07650e5e0bf80d6825b0e3c04b828d025a035a02fc05f1351040e02f8102871f017c43e42eb80be0baa195c05f06550dfe02f8c64837b017c0de434980be0d221bdc05f20f50dde02f8efa8603017c180415980be0562106c05f0419032602f80c880b7017c02d436180be32621a3c05f11f90cce02f8aca864b017c3c7430380be2e4217fc05f0f6d0be602f8bea85ef017c3cb42e980be1fb2105c05f04150b9602f8ac885b7017c3f242d580be31ea164c05f072d0af602f87e6856b017c44c414180be0502159c05f07710a9e02f904c851b017c882428580be3cf2141c05f21ed09e602f87c484c7017c7b840c580be031211dc05f0f4508c602f87a8845b017c3e7422980be1e6a100c05f0f7107e602f87d683e7017c3cf41c980be1f0a0dfc05f0f41066602f87ac831f017c3f0418780be1e620afc05f0f81053602f87a4828f017c3ce411780be1eaa087c05f0fdd042e02f87948203017c3df40f380be1e9a078c05f01e1037e235818e81b304fc44e40c38a52030a06ac03b0472004a068c363088e179a060c989149d01ae1a680d080c70d7c031405d86fa1c22009c9d30026271401d80d51f82273c1ac841708160172009c01312860e4c4e9401393a6004c4e4803b01aa0e1c4e289cf118e0d64340805d939a271c00789d48027017401f80d50026026c085405d80ba09744bf405d80ba25ac06089d3007601ac4c5405d81aa004c11f8fdb04ba271402e897e8183030408a40d780260f4206ac0d51396262c29689d281ab035c29f89d301aa249c20c89ce81af035c1b480470a42273a06bc36900b2275401d89cb13a638fc11380d7056a26c47ed898b12d601ac4bf839104ba250a06bc03b1e62275206ac9c5071a272a060c22700be38fc4e989c500ba25fc12e8393128501764e9824904be273c1c3805d01b22722059c4171c6d028e0ff807110c23bbc72f81d1029e3c5c12f8e370a2614442878461096e12942c6855106fe0cda038c1ff00e214fc78b8dd70a223be42dc8eb90dce3cf40a7860f1e261bac23981fd03f61cd42a882c88113053c199407184ba3c5c87984b705fd01060598f068077349402080d7007613e468f403b9a4a003468f80590076274402080d506b2341c03080f2808301c452e80df0112016406080411a4e347c03080a31a39010652e80c10082148468f40c18182297206fc00d1a49035e1c98cfc818333f406080d58a7e040468a80df00e23454080803b13a2035465f80c900b205cc06b8c1a820334940808d1481ab345469280d502030e3467e40d581aa297401f8d1500e200ec25c8e3f1fb614fc4e882271836122c12e8b7101ea2eec0278263050a3f1c3df8d0709762b440b8851d0a3e164c1f640d59a4a0e4468a40a3821e04044e8803b19fa03540a380a281ab043c08089d11a2a00ec06a8cfc821f12bc69241018802047c0808cfd029a043c08b414d820233f40a3c3931a49045e08b8cbe821f33f40518d150ef231dc0528b710ebe306a080cd25001a040452e80ab01d504060158401023e01c4882819b02ea306c0a3863f0d8608ec68383591a2a14fc06bc48b01ea1ea2038c0d70076274408080411a4a003468f80610a42347469384af021e01640388cbf126e1d22087c0d70202347c20c8f34821b05d402c410181ae004c68a80df8186349206bccfd0026345406ac38d1a4903060098d251a3e003404d80a90146349c13c8eb90afe1c2c3a140a394ba349460d801304ba2eec0648059007e1584006809b1a3e03140db845911aa028c15a847b197e029416a8b7104c61d44235837d07ba127c16d40a38026026c062819b00b2102425980a3074e24040b2869d01be31dc08f82e11a39028e0cd80590066386422584530146347205fc2b719e502e60ba87de816f0e6433540a5847e1d62051c3ff023e053406f408d8a0e1c8a044c09b037d01fe86b8e3104be075413b803f1fc643ca02fc01301120da471f801300be443c06b873280bf)))) (q (q (ReplayFast.packedGroup 6 0x2947ae8bfa80ab00240e3802f07ea09740648e3f220604d4249846500921094213811b1c7600cc143869f0cce015460f8c71055e2f9a02ac209174600447dd8c40809303e42438489002100be017804900a33ae42bf4049805e12dc01f80c50486025c02485810aa2153c19b8e36809311e4024404d803a02a448c81f9078a181c00083451bae031c066827711b500be00e802f0012014475c804d124e13fc02f4051805e013402880550d1a017e115886480ab014423c404d9f820324492802f80ee097402a807300be013413a801d019202a47e084790faa14e45af8307144201e42958105005e138a03cc03705922cb203bc05500a31784879805080bf01d400e89270ea209fc02f4075894208fc3634073803a015412e80c9011200d48818495094219f4045807f028a0f04039892705b60a042718169056a0042039c0c91c7e0134099801d04ba0e5c0444055803a3f0412e805503fa022401a838e80ab00747e080bb04ba00fc02a80d702fe022400585e31cb236d40f881af05e617bc1de88d50bde0d9423683ab06a213d464a872f094a1e140cb40559f820da44028e58809b0ed402681fd00aa3964341893480ab007412e80c900aa002c879817f0205015600e83b5007e032402a83b9020501562f0805182c607ba026c01d04ba02240bf80d0809700241da85291b42323402a40498afe18442ef403d874e0dea004c009133604645a780091336018c02580c9146e30ac018880518160124004899b00c630ac02583f70806314414c8c5e8013012c01e8dc9001100f621a80090096032451b8c5b009a302c7ed8073169e317c0c0803d00e90136025804d16c2106462b404d80962fdc6e482bf18bd012e026804b0012266a026c04d158a012c4cd80731fb6316c62f80b5169d0136025899b001200740268c3506b200046058c5b0b4e012c562899b02e6045c1e38872809b316c562804b1336302c0b9802b0dd208e47af8f4714de189462f86171e5e445c21483a918a1012e0318ac5185610145628033006a20146058241169e01261fc8c5a801330ac00480c9174e0a441b9804918be3b6434f86170096314435c825e8097316c00e91170099012600e804b05f61d8c6288bf70242152c62d8049009b30d41d180d68097100c1fb8c5f05f63142004c01d158a05d40048001017200b61e18230801301e41da8ac502ea30ac202802d02260cec02886a9186a18bc62d800900ee089c08a82391b6e302c15d82c71cf62fdc0e3811d146e02c41ce4009985610140ba89330012012c026839d033602c40f28a37019600fc121819d07d101e600e8ac502ea30ac202802d0462044c19d86a90c5e01e462d84d7022d044e5378c5a81730f14000405186860eea01ec0691c7e091c1ac8050803b007471f80b9007a00741488861011103060608cec81733ba46ef803d04bd028e215808e807b00f400e803480e30e345b3403d846a007471f402f8ad205a4008401f907a08b403788ba803b00740648179035a0c6c0b682270a46007c11f8ac1132e315c5a5802b0079007e777853f003a01c4089812c803b21840b68179035a007400f802f1336028c028cc35044e08fc7e08073169e317c25585a1016a08f4562841318a100be017801f035a14fc0b68051098237340b684c101460e2c61740a386b214fa028c22702da12a429184db0df218b437986170a7e007c1ac81ad02f2028c49f8a2b222e0144518873d069627fa051c22702da12a429184db0df218b429f801f06b200bc00e81ad02f20e2c8598991047e12e473b885b0e7a2aea01ec4a90171007e00f802f9dd2248200fc1ad05210076774801d02f206b400f8365097200bc44a8eef03fe42cc73b875d022e200c43b8db90ad500be0bc801f06ca011c00e81ad0a4242ca00fc53f003a06b41ac8290803b14fc1da8ee902f2091c0d68ef9029e184c0518e45064e1a1c26584eb03a642f400d801f044a1c8472682bb007a42ec12683f5003a12e410b875d112a213440181171b8221da00ec1ad02f205b4113852314de394c01781f709061be437d86a70d220cec17888b1003907de0fb85a3133a11c461b424d835a3f041734179848a0c6a0b6c1ad0a7e05e40b68a3518b6089c1c9800d185231541af80eb00c2266411f84b9189e2d3473b839f158505b629f8179022609140b64179919a3ba40bc800d1bbe07ec12f8243813603120bcc1ad18b505b61b2822704ba08fc0b68eef051905b60068c5b1ab22f846b69069172901960eb8db6807b0d741ac8e07074600f44298de51d32075c369859b01ae08d403285ab08ba18d41b940658746035c29188531bca05b4369842909a2183c85d8ca3101609ec25e8b9f03f607f461d817900ca0e8437c83750d9e21541fa8448807b0e8c4298de508a6377c01e408f849a039c04789a517f9023e073824d011e09746678ccd06ba330c2608baf17fa04645ae824304a1023e12680e7199e0d746618a450232023c08c835d198633345fe8b5d199e13041288dab10161bcc35c86170eae3322047cbaf09ce023c5ae8bfd022a131a126c06301cf270407389b3008e09344dc8359136a26fc4de88c70a4226ec00789c2849b039c4d989c1076a0e0c12689bd136e1a04030828d0566270c4dd819b020e0b442a38013056e37ac08f870f0e261b0c32183db087e) (q (ReplayFast.packedGroup 6 0x3ae41218263018a025401d804b009a000406880330e09013600e80c9007e3ae41218263009a0a143b080c5012a035c0198347117a41fc1a683d5055601545f4404d803a0134004404b803a02a4064803f04ba00bc016800503fa3ae41218263050a1d8401d80090096013655d8387156e0e0c0008ac10666105c879404b809604fc186801d109607cc386881c8097009c00e844710722064386822880770074609800907060fa4000833300f200ce8628516800b0074002802d1d72098c01b800b007e031406b88bd069a0be2002c02d1d72098c01b808903fa002c01f825d048600bc0028032806f00b4017825d007e2bfc36090f2806700dc2bc8098800b00b401f825d1d720a143b08263048600bc0648491093612ec1d686210112089c150803b034a00741fa80d1000a092c17b8033095a0cec34f86a10cce186c26d819317b207746b1403b803a00fc2488eb904c6126c310806306ce0d4c17c40378b6e2982016c04d005a012c01783f5007e032402b805900ea0ed40d2809b066208fc122803b1b42004c01b8071005603d425487b280eb012c03b82f300e901de02b804d005a012c01783f504ba02a403f8075047e091401d8013006e13fc03b801d1f46037c093810503c6296a03bc01d00fe013401783f5005a015c0258075047e0914009803b006e13fc113825d00ee020c5b68b67070e17d45b583a316d1020e5d28123176901fe03f80759cb201d203fc057009a00b4025802f07ea08fc122803b002600dc2958082806f00dc5d28b7280af0074026804b005e097401f805701760aa46da85f100fd020e00e905880ff1acc17c4077803a034406b8e19000a17b41258ba51491015e026802d009600bc12e805700eb007401f80c5009a0974025807500160c842f787c9076e17c418f81d3048600b40fe802f019201dc12090e307e217441ca80d680ef098c1238369003a035c45e907f0b2a3cfa02bc01d00ea002c01f80c5012e0a14131823f048a0bcc2e08057063a0c940b781bd06d1015e00e803f0486031413183f50192287402b810300be05ec00283810496287c5d283e680af007487288bd037a109453b8600809b0074026802d005e0fd412e803f019201fc1f4809b048630640cd80d708d606cc0db807702fe0e9c1d18e0303be12640b280570f0e0c5460b407f809a0024016804b005e097401f80c90152022c121836f010611dc0498fa300fe0c4c09f830d109d024e00e80d708ee05fc7d18a1f09fe08b438688d6811700740268009005a012c017825d0336024c03fc0c900aa2adc15582b717d242ec6164055803a035c004803f019212c402a807f15820ac4603407f80fe0dbc0838077054a2ac203fc2ab05622f9403b829280ab00241c38227048a11b41b787751321013600e8009005a00bc12e803f00020154121838d06f2303c23581b305d2082c33984ff061e013202ac00100122114016c05500fe000401680630192022c34088a081170154064806300fe0004016808b001100b600e83c50059022e00e80b905d2082c2e6830b065901fe03f802f007e02a41ac808b08160a7405d88ad014d02e60dc8058814f007435782bd0e1a23da045c01d06b20154004802f04ba0324045842301de0124049c027088e076a045c359076a00bc02a807904ba00fc0648411217638f438580dd1c86153c80883011c060ecc2f9808b0176182460c408b807e36d4062407f80aa09740bf8079803a0a6a02ac04b04ba01d400e806300aa00bc2088681009607f412e803f019242ec385849700d60bcc03c8851051a01fc1198359040a344c0bd846280ff26840624079803a01540178e3d202e0be2035c01d0c6e0be202ac01d00f200bc064842300aa012c0fe803f05f2022c03f83b500d60342045c01d060501fe00e804b005e0f8c02a800b00c6097401f80c900fe0d6406b81bd01de181401282071fb614c203fc04b03fa01e412e803f0192224c0778d4306a60d540c683b7032a1cb203cc01d00aa012c0fe802f007e102c03c80bb1b6a17c45ba82f880f30074205828d050a11dc30c859705f10156025825d00e9012e71f801d00aa0974025808902fe071c029837680ab012c0e3802f04ba015403c801d019202240bf82e501ae224a03cc01d011205fc013837f02fe0fd402f85a117ad017e00e80d680ab012c044825d22061254045404b803a071c017825d007e032402a805f192e38fc05281150ff6012c000880500f201fc15b836f00ee2b0203fc05900762d0405a801280f3032464b8805019238fc6168c97014a2d4462e8c1f2206125401783f5065a114415d864704c60a7a02fce3f00bd01ce3ae889510ed017e02a8009005e097401f80c900be2adc1b7838d00f22b0202fc1c700aa0024017825d00e6017c616803f070e0e34620807980ee000202fc03f00aa00240e3805f0b9a029c03c825d005e024c05d809b00e601fc23b4093818a066c04940a7814a045445d409387ea2ff42d283350e26190c0a48173006a263203fc01d17363084049800909ce112c7d185eb01ae0e6c1b886b70de237ac6a18c2480f300fc12e802f00aa071c02f807300120e340008077070e082461e40778136116412188d508d606dc1ee8e03014e240424f8165054501ce064842680bf00ec71f8c71183e032402c802f07ea303c0198273022a) (ReplayFast.packedGroup 6 0x1a4055867d17e2098461f808d11e208fc86b408d8d2618340d485b31d8a174c78c83110d0a0ae472485490119023e1018087863201a471786db004e162c22380fd0cfa1e0c034860d105e01ec41885091e321bb441e85b50d7e430c41b407780ee00da040c0b1068901de0fd8c7c80d3009c223807680c716ec2348e3680a7003c073403b800e0a4201cc351004900c605d818905ba2434447400f80d200ec2ea84b7007200c41fa80a30386003c21d4031810200c401d8fdf00a6175401c8069011e0014031839301de086a040c03b0baa00e425b800500c60202018c03b0baa00e425b800500c600c467380818aa21604206880a806301a401d85d50072023c0028a53006233c47ef8b6300a631ac2bb8f1d044e0fdc30e833b19a61a841ae861b01ca40ca035c073028e03ec40d40538076175402940398076175401c8053896e02f201cc03b00723c6c02982410076175403482cf1292025413c8591019a1d02029c2410076175416780c4807f135c156403b80a600fc08c8035100a252472c831f06421d4462180d703a617c413f90e30075014e01f8805068100fe01c803f100a014c72c8fc280a700fc08c88050276014c094894900d5014e4028e591c9900fe040806302322014103813b004e00fc21c8949016900fe40280350232018c043803f00a5020601b806300721f7401a808118fa41fa077c35d1d9100fe44a82cf017616842238484806f001412f40039d720424077803f0792000401b800281e30d3402f4003804e3ae422289290212000c48880ef007e0f2400080f512360a2c0788be505ea03e455884bf14c903e60ba8245130d03c61708f370e7e389c1ac8424806f20fc01b805e800703bc75c803f079207a407c88b9000601bc21f892d007e43f407840f99d7203e4001843f125a1d3c08a40f983e20bcc18f40f585b23962078c9230432385a077ceb9021d03ae0218bb881b705dc0a0409f89fe002201dc279065500b675c803b0d0211040168368807717642eb803b08d22d0c1cc845b096e02dc2c085530842430201dcf91013e0e64237803b04bd027e04f857b07c1027e01685d70bb20f842bc86eb0992027a04dcf9101b500ee04d803a803b007409340e3803a076a070c01d0205037600e82ea81af007449340d1803a1fea065c01d08ad014e00e8052819300741a440c7803a296a062c01d07e1030e00e80e0817700741b040b9803a0d1a05ac01d05f102ae00e820a815300741b140a7803a23da04bc01d121d025600e88ec812700741184091803a212a045c01d104d020e00e885680ff00744394077803a20e203ac01d10cd01ce00e884080e300744004061803a23a202ec01d0201015e00e886c80ab00743a54051803a1d32026c01d10e900fe00e8930805b3ae401f802d04bd00fe01f8242805b00b42ec8f9108d202da01dc3b104bd00b600e83a501ad00a6064802d02560a6401481570836010c3b384b702223f1423e802d0e160172016cebb096e010c014802d083615e401d86951f8a3e940aa81251cd201342db8e36809b1264071403b805a15e40ea80fe805b055c014c01d00a2106c20e8029005a03c41a88152805b014420d8eb91c7a1c2c765837d0036054a014c051100a10741b2400f80860a640b34007801200740148005009a12a402a802d1472161401d8001070a030c0308a31001e249c515841906b627fc49f8007026100ee02a8029000a00b451c804d118e0d641078a30805b0e440008055008e00a4463803b0972018c7ed8e7706b200b201dc029118e0e440008055008e001402684a90076015c25c8fdb1cee0d645a28c37016a2ae201dc04718a6168425c8fdb1cee04545a4803b157d015e02a8029000a013400780ab09f20ca202ac41500510136014800d00c2313c51a80eb0972018c73b8ac301562662014c005005237241a58054805300a40028a3280533f0403183910002265c560835918aa30cc25480290156301c6268fdb0822316405a8b4a808f018c0268001008e0024294889500e2015c7e04071803a1d74439404d808e007403885a7000a3f040048063009a0154209875d10e613fc86b8072809b00741ac80050012018c46384190eba21cc08b84ff00e63ae440180b1009a28e2038c009181a301c4638c0506b2003c5ff402980521ba2023c4b9008e3f3444a8063133212e46048c5d00122a5c0028a3501d600a47b28c550c5639dc46386f11586062c1778c4e80af107420c84130192015662c8a3300120e446268c5500020d640078c32809b28c41078a34809700240178c9700920adc05289ff15222b0c0258063065a067c00084b9008e2b0c0178ac106b20644645800f157d012e01782b7191d00de1a6873e805f00dc1948063133a00ac0028e3f044e3174017800902ea2a5c7328c37022e0d640e7403b8986013c14a84dc805f225484b8fdb133a00bc62e8329022a013c39e86250cfe3c7c15d800900562a5c0ba87df0a5200040fa8049000a37d451c8c53065e047c1cf82c1223630dc0488ba31e76310201bc00507b100be0d38b50805b263c4a98967133a0d5c4ca4005805a00fc0178f1b04ba3ae4142876104c600dc002801d050a098c06491030922125411082a1022a01243fd887904020b14455402f805a3ae40178263006d00be00e803f04ba00bc016800503fa))) (q (q (ReplayFast.packedGroup 6 0xcf4009825704aa028c17e80728147002c567807280271b5c00940819c7e0bcc7ed833f067a0014007801f007200540378071011e056402f82ff0c122452013c081006d0076013813f00390286002800f009f013c1b4409f9c4a38fc248903e8083021c02040699fe6159c58f856901b1013e027803a806701a402f400d84c20032001c033000500ae01580028137026c001408d811a000a011c0230005025613080da807b098401e408984c20222049c26f0005006600c800281230984065408f85be000a045c26107ad020e28c800281030984278407f84c206d200ac015000501ee13080a080eb09843d8407384c202d2038c171000501be07e800280170984005406d9172000a035c51f000501a60bf800280c30854001405d84a6000a02bc27100050156130821c80a3098412d40098012041a027c46d00bd01360078c74808304540004013821a004a01cc67d00050006269800080431afc001400181a2183400680210fe219f44068183000202ec1324021801a0344034867d1d72203440b85b3004100ce10880dc8057211c3258038801b000c006802b01a200041628eb90fe100ae006808901a201a4001850b0a6a205a013c04d0002024406382f31cb201c46e080a921fa029a006c003000200347188eb9006e07840ea8249012a000c00080cd00fe01c41e2860b0886020403d800b0902018c36d8f9100ae1af4787843d01060c1403a400d8002009c0268069078a3c1c36e8703001a01fc25385630a02173c2d885b300ae0244886807f009a007c7f284430b1e364c03d846b00e1003601b824900fe013400083c500d23c1c36e8e0f0db63854303805100aa033400f80331cb201c407b8313001a00ac02080ad027a17a4160804f04d900ce03f801f088601ec0268001078a01a478386dd1c1e1b7c38b860705b20bcc21e80c700e601d412a858b0b5200cc03880b101ee0c4c1618467001900ce6da883f0be237d435980430345009e00080cd0a160f1c13f8069006e092413486750dc6030a006c0b1062606aa004c17500a5000e0048033000623aa004c00d001201843068829003e01740c7813f087e238c3a8802711ce061438c405d878a063a019c0030065003600180330c22182c0c790d7006e007c75c8249088e022c3f983c90ea2018c41283cf0db61a4c006881d0a0a05f42de8257082e0312006c30d1dc9000e0c780030d1207b4006805d00c20f2472c8db505b20bcc2f8801f11b21d4406f88e71e0e1b7c36d868b0d261af432788dd107e0a246fa878b04ce238c84988de80bb017404f80a280bb028c0068e2f0dbe1b6c38b805d0a4e181c0018689088e167c3a88f19103a1abc6da8da50be207ec359405d801a000c3448447003e396416c82f30b52162c40d400d801a220c22387f2801b07b41e28f070dba1c0c02e800d1052161c00f400d89fe003202ec0a300c1002675c88828007089c004806b00ba0184414806f0112000a035c00900c2089c047400390ba000c441405d82be00261138089000e01ac02e800909fe01b40498005026d01ae11380ab0146135c35790fd00d60bd402940ab8146135c1138089088e0f0c00080cf103d01ae17682e300d5028e223808a81271a24308885f21ae16f410f811480bb0174037808a80db0724037882a80d307b40f580008067111c415402185aa0c3c00f400d889a007a000c00d00d20664010810b03ce024c88a86db0d7a0f0c05180f31c62075400080371f2200cc0c3800b10461c140df4033814600dc7c8800d0042042c0f38093222a1b6c36880f30cfa0ebc0f98ef7037d00360348199022e01b400681f300661412006c0210216079c04991150db61b4430680a301e60c5c2da873121120dac1e980af0dda1494006406d822e017c010810b03ce024c88a86db0d26028c07980bd003e00cc0f9830d1d5e10f4055403380d20664036861100be16f40be857b005a105c019816b21ae031637585d5071102f603481990042042c2828d2103e602ee186801e80d3024c1e180210216028c2e484ff08ee123449d81f30cfa01a405180f30b620084049860d02160f3c13586db07a61bb408b80af8b1616240a38de5029902ae0a390fd0299028e010810b0146066400f83130126045c2b38ffc8147018c036c23b0886045a010c0930c1a007c08b8eb90332159c27f83c300da03cc2d880e90042173c0df81c50e4a1a6c7718ea106d60af41e9834d212610cc2fd81ca80db3ae40cc809309fe007c08b8567088608ec765846b1c7a364a034c50b030d009e234806d02b9007e01383cd003e01a401b8249012b42d471a401f803e009c2238818811f022404f4087801e091a00fc087004e16b4013801f00d238bc3708707088e038c153401f8f0620cc0438005003e19f43088027006e38c471f825303a602342768f9106461684127408d8dd6068410940879172007a011c57b0af21a5200fc01f209620b200fc0870046007c17a90d6803f01a445d82810c8e222c00f885c8047021c32380690046023443c4023810e19f403482610f0602ac01188b3011b0a0404f40239c5e1b743818e0f0db61a4c0f6860d0b6606a42e980230d0a3b14188872b1c9202bc08e900b051e19bc33686430de2052c2238572810f01a471786dd0e06383c36f868b0db607b40478087004e162c223873b035e) (ReplayFast.packedGroup 5 0x214c05382bd050200ea003c0071cb2003c0038041000e435c00581fd03f6002401b831f064204ac38590bb1c7a07440e985ef0be616541848b55003231cc00d80508013002c113801f00220034004840f122500261138011001a001c0044011803e001c64b800500da0044207827901da025a008c06d0072007c0038c97000a435c083801d1b620bfc3c082b70b5d002e00390d700160c7c190812b03a617c485d82d30eb63c6a005c01f000e325c00082d70016014c0838237017d002e20780d4800f001c0058eb9000a06ec7c781c08017001c008801f00260224005823f03fa00542bf8611016d005600a86110bba021421d401581ae025413f80148027007c008800700260bcc00281fd00420e640e1857f0ee216043088e31012215440e990bf0875008602e802e802700440008035022a18547ee4011800e004c00f8037002208fc0fe80250c2238c42ef802103a243cc041802d0aa20cda012c0070026007c01b8011047e01bc1798005001e00e407080d705fe017c09c4011801e00e400082f5022a0f041638057004a184405b8169055a004411b82b712a900962bf84e3007e035a00ac3290506050c0874013800e004c179801f001e08fc0fe81fb002a0124718805d03a2074c0ea858116aa0094033843a8093001c00f80050afe00be017804b00d20162009c007003e004c308800105ea00dc2ef8115058e0b3402b81cd0091004e003801f0afe00bc4628115014a0122003c01f000a001c6da8eb90f2207c40dd85f1006e0efc741801300fe127c385812f009202240fd86b300e5004e003803701be3e4400281f1122e0efc6da85f3001e00640008e3f02b601f2003c005001e001c0098063006e013c0358089044e00347c88a0480d7001c050405d8c2205f487985570091013e0098e3103a600dc0318007000a007c01c805d00460bd4046809b19f5008e11f80228027001c002800f003e0d94035808b022a000400681fd00e204ac385857d0a9e00dc03a804f00e60d5403b801280e3003c0038365003e01ac0458115000207f485781fb05e610946fa842d006e012403980a304b209f2035c00f000e0d94002801f010208fc17981fd03f600540378071011e026409580c900d5026600a8071011e00e40078369076a00142128d4300920bfc053860901d90206007800700720da41da8365000a000417a811501021c2c25b8ad30daa11b43048a568103003c0008115003e0bd4163803900920ab41e084e302d2168400840079c7e3f6c0408023067a001c00580730fa202140598098804738c40ea802321e60082040ce3f0102007c0078007006e089c0068fdb067e)) (q (ReplayFast.packedGroup 4 0x17cc014815101be0064002893506ca03c40a881d9013a06c41f9807a800b000c6da85f3000e12fc0f88043006e00040a88019035e10640a980d31b5a14c4033807300f1000600082f51c7e389408a82cb09223a643c982228007003c00380090016021c86b804303fa3e94726876702ae3f140928003000a0d94268910103ae37a414b846d1c7a0fbc5f94005800e39340948157083a011c31b80728007001c00f8009001639340948fc502ae1d9c7d281fd000a010c86b808700c2000c1b4800d0e16106c17e87270e1100360fe80330126065c190400380da021c0308039000e3934094812502ae07f400290d7083a011c20c822f0136030413d80030061002e00480410012001c3b381571f8a002c0218fa51c7e027c7268ebb06da016c1b287d91bd217dc032885321ae00aa005cfc502ae1d9c30a805508620d942cc833f008a2ef2004c007005200240ab8fc500161844011817d004e1772005c009047e07f4003804302aa04a40928fa502ae00a401b800b126a107c1b2886b041a11dc1a78a0a801700dc004823f03fa0014003804302aa04a47d2815700521064435800d00de157c005910b13d60af2005c00b0171003602f81591459002e0ab841906b200f400b80732165002600380430002055408a8129099e00147ed804d06ca) (ReplayFast.packedGroup 1 0x1e000c72c8007000600046da85f101d6290c7ab81608003001c00181f1008600dc00082f31b6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25351 : (runProg 6 (evenMask 217) (s25351,get4 s25351 0) p25351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h46 h48 h76 h82 h86 h88 h90 h94 h96 h100 h102 h108 h112 h116 h118 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4918 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z6889,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2146,(R Z7504 u88 88),Z2146,Z2146⟩,Z3264⟩,⟨⟨(R u100 Z177 100),(R Z5088 u90 90),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1201,Z7021,Z1201,Z1201⟩,⟨(R u48 (R (R Z2478 u46 46) u47 47) 48),Z7591,(R u48 (R (R Z2478 u46 46) u47 47) 48),(R u48 (R (R Z2478 u46 46) u47 47) 48)⟩,Z3560⟩,⟨⟨Z383,(R (R Z5575 u90 90) u124 124),Z383,Z383⟩,⟨Z1471,Z7129,Z1471,Z1471⟩,⟨(R u38 Z2770 38),(R Z7696 u94 94),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3814⟩,⟨⟨(R u15 Z620 15),Z6785,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u38 Z1925 38),Z7370,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7831 u116 116),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,Z4648⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4959 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u81 81),(R Z6944 u118 118),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2184 u108 108),(R Z7523 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3327⟩,⟨⟨(R u65 Z237 65),(R Z5181 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z7070,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u113 Z2535 113),Z7612,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3633⟩,⟨⟨(R u1 Z426 1),Z5836,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z7157,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨Z2855,(R (R (R Z7728 u46 46) u94 94) u118 118),Z2855,Z2855⟩,Z3874⟩,⟨⟨Z688,Z6809,Z688,Z688⟩,⟨(R Z2002 u47 47),(R (R Z7408 u88 88) u116 116),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u44 Z3085 44),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4988 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z999 82),Z6970,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u44 Z2252 44),(R Z7545 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3417⟩,⟨⟨(R u86 Z287 86),Z5295,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1364,(R (R Z7091 u46 46) u88 88),Z1364,Z1364⟩,⟨(R u49 Z2597 49),(R Z7642 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3686⟩,⟨⟨Z472,Z6719,Z472,Z472⟩,⟨(R Z1763 u102 102),(R (R Z7309 u88 88) u94 94),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7757 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z4076 u76 76)⟩,⟨⟨(R Z722 u94 94),(R Z6827 u118 118),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2040,Z7446,Z2040,Z2040⟩,(R u127 Z3163 127),(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5039 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z6993,Z1129,Z1129⟩,⟨Z2343,(R Z7567 u94 94),Z2343,Z2343⟩,Z3505⟩,⟨⟨(R u79 Z344 79),(R Z5492 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1402,Z7110,Z1402,Z1402⟩,⟨(R Z2673 u36 36),(R Z7670 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3761⟩,⟨⟨(R u15 Z518 15),(R Z6746 u118 118),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z7340 u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2965,(R Z7800 u116 116),Z2965,Z2965⟩,(R Z4364 u124 124)⟩,⟨⟨Z758,Z6847,Z758,Z758⟩,⟨Z2112,(R (R Z7486 u116 116) u118 118),Z2112,Z2112⟩,(R (R Z3228 u94 94) u118 118),(R Z4887 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4923 u76 76) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z938,(R Z6898 u116 116),Z938,Z938⟩,⟨Z2156,(R (R Z7509 u88 88) u116 116),Z2156,Z2156⟩,(R u63 Z3269 63)⟩,⟨⟨(R u100 Z186 100),(R (R Z5113 u90 90) u124 124),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1235,(R (R Z7032 u46 46) u118 118),Z1235,Z1235⟩,⟨(R u49 Z2515 49),Z7596,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3574⟩,⟨⟨Z394,(R Z5585 u90 90),Z394,Z394⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z7134 u116 116),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u63 Z2814 63),(R Z7705 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨(R u79 Z645 79),(R Z6794 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1931 38),(R Z7380 u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3024 63),(R (R Z7840 u116 116) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4708⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4964 u76 76) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z975,(R Z6949 u88 88),Z975,Z975⟩,⟨Z2189,(R (R Z7528 u88 88) u116 116),Z2189,Z2189⟩,Z3353⟩,⟨⟨Z247,(R Z5192 u124 124),Z247,Z247⟩,⟨Z1292,Z7075,Z1292,Z1292⟩,⟨(R u49 Z2542 49),Z7617,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3641⟩,⟨⟨(R u65 Z441 65),(R Z5852 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7162,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2871,(R Z7738 u116 116),Z2871,Z2871⟩,Z3881⟩,⟨⟨(R Z695 u46 46),(R Z6814 u46 46),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z2009,Z7415,Z2009,Z2009⟩,Z3093,(R Z4748 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4996 u76 76),Z88,Z88⟩,⟨Z1023,Z6974,Z1023,Z1023⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z7550 u88 88) u118 118),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3451⟩,⟨⟨(R u15 Z302 15),(R Z5310 u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1370,Z7095,Z1370,Z1370⟩,⟨(R u113 Z2632 113),Z7646,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3704⟩,⟨⟨Z482,Z6724,Z482,Z482⟩,⟨(R Z1788 u36 36),(R Z7314 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2921 49),(R Z7765 u46 46),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u15 Z731 15),(R Z6831 u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u48 Z2050 48),Z7461,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3177,(R Z4819 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5045 u76 76) u124 124),Z141,Z141⟩,⟨Z1153,(R Z6999 u118 118),Z1153,Z1153⟩,⟨Z2380,(R Z7575 u116 116),Z2380,Z2380⟩,Z3519⟩,⟨⟨Z356,(R Z5506 u124 124),Z356,Z356⟩,⟨Z1409,(R Z7115 u116 116),Z1409,Z1409⟩,⟨(R u49 Z2719 49),Z7677,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3765⟩,⟨⟨(R u79 Z555 79),Z6767,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z7344 u94 94),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2981,(R (R Z7812 u46 46) u116 116),Z2981,Z2981⟩,(R Z4412 u90 90)⟩,⟨⟨(R u15 Z763 15),(R Z6861 u118 118),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2119,(R Z7491 u88 88),Z2119,Z2119⟩,(R u63 Z3238 63),(R Z4896 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4931 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z948,Z6920,Z948,Z948⟩,⟨Z2170,(R (R Z7513 u88 88) u94 94),Z2170,Z2170⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u1 Z201 1),Z5135,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1259,(R Z7054 u88 88),Z1259,Z1259⟩,⟨(R u113 Z2525 113),(R Z7601 u46 46),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3587⟩,⟨⟨(R Z403 u88 88),(R Z5652 u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1510,Z7144,Z1510,Z1510⟩,⟨(R u127 Z2837 127),(R Z7712 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3847⟩,⟨⟨(R u79 Z656 79),(R Z6798 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1940 38),(R (R Z7392 u46 46) u116 116),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z3037 63),(R (R Z7850 u46 46) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4728⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4971 u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R Z6953 u88 88),Z980,Z980⟩,⟨(R Z2236 u108 108),(R Z7532 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3375⟩,⟨⟨(R u38 Z262 38),(R Z5222 u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1300,(R Z7082 u88 88),Z1300,Z1300⟩,⟨(R u49 Z2547 49),(R (R Z7627 u46 46) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3649⟩,⟨⟨(R u65 Z450 65),(R Z5872 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7170 u116 116) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2880,(R Z7746 u118 118),Z2880,Z2880⟩,(R Z4041 u124 124)⟩,⟨⟨Z704,(R Z6818 u94 94),Z704,Z704⟩,⟨Z2028,Z7426,Z2028,Z2028⟩,(R u63 Z3127 63),Z4760⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5029 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1052 86),(R Z6979 u116 116),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2321 u47 47),(R (R Z7555 u88 88) u118 118),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3458⟩,⟨⟨(R u15 Z320 15),(R Z5424 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1389 u95 95),Z7100,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2636 113),Z7651,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3733⟩,⟨⟨Z492,Z6732,Z492,Z492⟩,⟨(R u100 Z1798 100),(R Z7319 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2946 113),(R Z7773 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u79 Z742 79),(R (R Z6836 u94 94) u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z7466 u118 118),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R Z3200 u46 46),Z4831⟩⟩,⟨⟨⟨Z162,(R Z5050 u76 76),Z162,Z162⟩,⟨Z1168,(R Z7012 u46 46),Z1168,Z1168⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7579 u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3525⟩,⟨⟨Z369,(R Z5520 u90 90),Z369,Z369⟩,⟨(R Z1419 u32 32),(R Z7119 u94 94),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u113 Z2744 113),(R (R Z7685 u116 116) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3774⟩,⟨⟨(R u44 Z569 44),Z6773,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1897,(R (R Z7350 u94 94) u116 116),Z1897,Z1897⟩,⟨Z2988,(R Z7817 u118 118),Z2988,Z2988⟩,(R Z4420 u90 90)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6868,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2134,(R Z7495 u88 88),Z2134,Z2134⟩,(R u127 Z3249 127),(R Z4904 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4952 u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R Z6929 u116 116),Z960,Z960⟩,⟨Z2180,(R (R (R Z7518 u46 46) u88 88) u94 94),Z2180,Z2180⟩,Z3319⟩,⟨⟨(R u65 Z226 65),Z5175,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1280,Z7061,Z1280,Z1280⟩,⟨(R u113 Z2530 113),Z7606,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3598⟩,⟨⟨(R u1 Z408 1),Z5706,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7150 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2847 127),(R Z7717 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3861⟩,⟨⟨(R u79 Z660 79),(R (R Z6803 u88 88) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z7397 u118 118),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,(R u127 Z3062 127),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4976 u76 76) u90 90),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z990,(R Z6958 u88 88),Z990,Z990⟩,⟨Z2241,(R Z7539 u88 88),Z2241,Z2241⟩,Z3392⟩,⟨⟨(R u86 Z276 86),(R (R Z5233 u90 90) u124 124),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1310 u18 18),(R Z7086 u88 88),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7631 u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3671⟩,⟨⟨Z460,(R Z6557 u116 116),Z460,Z460⟩,⟨Z1712,Z7299,Z1712,Z1712⟩,⟨Z2885,(R Z7752 u118 118),Z2885,Z2885⟩,(R Z4064 u76 76)⟩,⟨⟨Z715,Z6822,Z715,Z715⟩,⟨(R u38 Z2033 38),(R (R Z7440 u46 46) u94 94),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z3152 127),(R Z4770 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5034 u76 76) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1059 86),(R Z6984 u94 94),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2329,(R (R Z7563 u46 46) u88 88),Z2329,Z2329⟩,Z3465⟩,⟨⟨(R u79 Z335 79),(R Z5441 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,Z7106,Z1394,Z1394⟩,⟨(R Z2668 u36 36),(R Z7663 u46 46),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3756⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6737 u94 94),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u100 Z1845 100),(R Z7329 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2955 113),(R (R Z7794 u116 116) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4144⟩,⟨⟨(R u79 Z747 79),Z6841,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2105,(R Z7472 u118 118),Z2105,Z2105⟩,Z3215,(R Z4847 u124 124)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5059 u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1180 u88 88) u95 95),Z7016,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7587 u94 94),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3547⟩,⟨⟨Z377,(R (R Z5564 u90 90) u124 124),Z377,Z377⟩,⟨Z1452,(R (R Z7124 u46 46) u94 94),Z1452,Z1452⟩,⟨(R u38 Z2761 38),(R Z7690 u94 94),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3799⟩,⟨⟨(R u44 Z585 44),Z6778,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1919 u102 102),Z7356,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2997,(R (R Z7827 u46 46) u116 116),Z2997,Z2997⟩,Z4468⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6881 u116 116) u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2139 44),(R Z7500 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3254 127),(R Z4913 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4919 u76 76) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z6890 u94 94),Z917,Z917⟩,⟨(R u44 Z2150 44),(R Z7505 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u63 Z3265 63)⟩,⟨⟨Z179,(R Z5100 u124 124),Z179,Z179⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z7024 u116 116),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u49 Z2509 49),(R Z7593 u46 46),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3563⟩,⟨⟨Z386,(R Z5578 u90 90),Z386,Z386⟩,⟨Z1490,Z7130,Z1490,Z1490⟩,⟨(R Z2775 u22 22),(R Z7698 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3823⟩,⟨⟨(R u15 Z621 15),(R Z6790 u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1927 38),(R Z7374 u116 116),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z3016 u90 90),(R Z7832 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4960 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u81 81),(R Z6946 u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2185 u108 108),(R Z7524 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3328⟩,⟨⟨(R u65 Z238 65),(R Z5185 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1287 u81 81),(R Z7071 u94 94),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2537 113),(R Z7614 u46 46),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3635⟩,⟨⟨(R u65 Z434 65),(R Z5837 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z7159 u46 46),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2859,(R (R Z7729 u46 46) u94 94),Z2859,Z2859⟩,Z3875⟩,⟨⟨Z692,Z6810,Z692,Z692⟩,⟨Z2004,(R Z7410 u88 88),Z2004,Z2004⟩,Z3086,(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4989 u76 76) u124 124),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1004,(R Z6971 u94 94),Z1004,Z1004⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z7546 u88 88),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,Z3418⟩,⟨⟨(R u86 Z290 86),(R Z5296 u124 124),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1366,(R (R Z7092 u88 88) u116 116),Z1366,Z1366⟩,⟨(R u49 Z2598 49),Z7643,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3697⟩,⟨⟨Z475,(R Z6720 u94 94),Z475,Z475⟩,⟨Z1765,(R Z7310 u88 88),Z1765,Z1765⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7758,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,(R Z4092 u76 76)⟩,⟨⟨(R Z723 u94 94),Z6828,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u48 (R u38 Z2044 38) 48),(R Z7450 u116 116),(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,(R u127 Z3164 127),Z4812⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5040 u76 76) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1130,Z6994,Z1130,Z1130⟩,⟨Z2344,Z7568,Z2344,Z2344⟩,Z3506⟩,⟨⟨(R u79 Z346 79),(R Z5497 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1403,Z7111,Z1403,Z1403⟩,⟨Z2700,(R Z7671 u118 118),Z2700,Z2700⟩,Z3762⟩,⟨⟨(R u15 Z531 15),Z6747,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7341 u118 118),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2976,(R Z7801 u118 118),Z2976,Z2976⟩,(R Z4372 u90 90)⟩,⟨⟨(R u15 Z759 15),(R Z6853 u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2113,(R Z7488 u118 118),Z2113,Z2113⟩,(R (R Z3229 u94 94) u118 118),Z4888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4924 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z939,(R Z6899 u118 118),Z939,Z939⟩,⟨Z2167,(R (R Z7510 u88 88) u118 118),Z2167,Z2167⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R Z188 u76 76),(R Z5114 u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1236,(R (R Z7034 u116 116) u118 118),Z1236,Z1236⟩,⟨(R u49 Z2518 49),Z7597,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3575⟩,⟨⟨Z397,(R (R Z5586 u90 90) u124 124),Z397,Z397⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z7135 u118 118),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u63 Z2815 63),(R (R Z7708 u46 46) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3831⟩,⟨⟨(R u79 Z646 79),(R (R Z6795 u88 88) u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1934 38),(R Z7381 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3025 63),(R Z7841 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4721 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4965 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R Z6950 u88 88),Z976,Z976⟩,⟨(R u44 Z2191 44),(R (R Z7529 u88 88) u118 118),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3355⟩,⟨⟨Z249,(R Z5208 u90 90),Z249,Z249⟩,⟨Z1294,(R Z7079 u116 116),Z1294,Z1294⟩,⟨(R u49 Z2543 49),(R Z7619 u46 46),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3642⟩,⟨⟨(R u65 Z446 65),(R Z5860 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7167 u46 46) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2872,Z7741,Z2872,Z2872⟩,Z3883⟩,⟨⟨(R Z696 u46 46),(R Z6815 u116 116),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z2010,Z7416,Z2010,Z2010⟩,Z3124,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4999 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),Z6975,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2295,(R Z7551 u88 88),Z2295,Z2295⟩,Z3452⟩,⟨⟨(R u15 Z305 15),(R Z5312 u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1375,(R Z7096 u94 94),Z1375,Z1375⟩,⟨(R u113 Z2633 113),(R Z7648 u46 46),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3706⟩,⟨⟨Z483,(R Z6727 u46 46),Z483,Z483⟩,⟨(R Z1789 u36 36),(R (R Z7316 u46 46) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2932 49),(R (R Z7766 u116 116) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4109 u76 76)⟩,⟨⟨(R u15 Z732 15),(R Z6832 u94 94),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z2062 100),Z7462,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3182,(R Z4823 u90 90)⟩⟩,⟨⟨⟨Z146,(R Z5046 u76 76),Z146,Z146⟩,⟨Z1154,Z7000,Z1154,Z1154⟩,⟨Z2381,(R Z7576 u118 118),Z2381,Z2381⟩,Z3521⟩,⟨⟨Z359,(R Z5508 u124 124),Z359,Z359⟩,⟨Z1410,(R Z7116 u118 118),Z1410,Z1410⟩,⟨(R u113 Z2738 113),(R (R Z7682 u46 46) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3767⟩,⟨⟨(R u79 Z556 79),(R Z6768 u94 94),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1871,(R Z7345 u94 94),Z1871,Z1871⟩,⟨Z2983,(R (R Z7813 u46 46) u118 118),Z2983,Z2983⟩,(R (R Z4413 u90 90) u124 124)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z6865 u46 46),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2122,(R Z7492 u88 88),Z2122,Z2122⟩,(R u63 Z3241 63),(R Z4901 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4934 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z949,Z6922,Z949,Z949⟩,⟨Z2171,(R (R Z7514 u88 88) u94 94),Z2171,Z2171⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u1 Z213 1),(R Z5136 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1260,Z7056,Z1260,Z1260⟩,⟨(R u113 Z2526 113),(R Z7602 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3589⟩,⟨⟨(R Z404 u88 88),(R Z5691 u124 124),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1519,Z7145,Z1519,Z1519⟩,⟨(R u127 Z2840 127),(R (R Z7714 u46 46) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3848⟩,⟨⟨(R u79 Z657 79),(R Z6799 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1943 38),(R (R Z7393 u46 46) u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3056 127),(R (R Z7851 u46 46) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4972 u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z987,(R (R Z6955 u46 46) u88 88),Z987,Z987⟩,⟨(R Z2237 u108 108),(R (R Z7535 u46 46) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3376⟩,⟨⟨(R u38 Z265 38),(R Z5223 u90 90),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1301,(R Z7083 u88 88),Z1301,Z1301⟩,⟨(R u49 Z2549 49),(R (R Z7628 u46 46) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3651⟩,⟨⟨(R u65 Z452 65),(R (R Z6393 u88 88) u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7171 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2882,Z7747,Z2882,Z2882⟩,(R Z4043 u124 124)⟩,⟨⟨Z706,Z6819,Z706,Z706⟩,⟨Z2029,Z7427,Z2029,Z2029⟩,(R u63 Z3128 63),Z4761⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5030 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),(R Z6980 u118 118),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2326,(R Z7556 u88 88),Z2326,Z2326⟩,Z3460⟩,⟨⟨(R u79 Z328 79),(R Z5428 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1390 u95 95),Z7101,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2645 u116 116),(R Z7658 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3735⟩,⟨⟨Z503,(R Z6734 u88 88),Z503,Z503⟩,⟨(R u100 Z1799 100),Z7322,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2947 113),(R Z7779 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u79 Z743 79),(R (R Z6837 u94 94) u118 118),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,Z7467,Z2083,Z2083⟩,(R Z3201 u46 46),(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5054 u76 76) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z7013 u116 116),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7581 u94 94),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3536⟩,⟨⟨Z370,(R Z5529 u90 90),Z370,Z370⟩,⟨(R u96 Z1425 96),(R Z7120 u94 94),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2745 113),(R Z7686 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3793⟩,⟨⟨Z579,(R Z6775 u46 46),Z579,Z579⟩,⟨Z1911,(R (R Z7351 u94 94) u118 118),Z1911,Z1911⟩,⟨Z2989,(R Z7819 u46 46),Z2989,Z2989⟩,Z4424⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z6871 u116 116),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2135,(R (R Z7497 u46 46) u88 88),Z2135,Z2135⟩,(R u127 Z3250 127),(R Z4906 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4953 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z6930 u118 118),Z961,Z961⟩,⟨Z2181,(R (R (R Z7519 u88 88) u94 94) u116 116),Z2181,Z2181⟩,Z3320⟩,⟨⟨(R u65 Z227 65),(R Z5176 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7065 u116 116),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u113 Z2531 113),(R Z7608 u46 46),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3613⟩,⟨⟨(R u1 Z411 1),(R Z5707 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7151,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2849 127),(R (R Z7719 u46 46) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3866⟩,⟨⟨Z671,(R (R Z6804 u88 88) u118 118),Z671,Z671⟩,⟨Z1977,(R Z7401 u88 88),Z1977,Z1977⟩,(R u127 Z3063 127),(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4977 u76 76) u90 90) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z991 u18 18),Z6959,(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R u48 (R u44 Z2243 44) 48),(R (R Z7542 u46 46) u88 88),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,Z3395⟩,⟨⟨(R u86 Z281 86),(R Z5234 u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1341,(R Z7087 u88 88),Z1341,Z1341⟩,⟨Z2594,(R Z7632 u118 118),Z2594,Z2594⟩,Z3672⟩,⟨⟨Z462,(R (R Z6693 u46 46) u118 118),Z462,Z462⟩,⟨(R Z1736 u36 36),(R Z7304 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2906 u116 116) u118 118),Z7753,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,(R (R Z4067 u76 76) u90 90)⟩,⟨⟨(R Z718 u94 94),Z6823,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u38 Z2034 38),(R (R Z7441 u94 94) u116 116),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u127 Z3153 127),Z4781⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5035 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1075 u81 81),(R Z6985 u94 94),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2330,(R (R (R Z7564 u88 88) u116 116) u118 118),Z2330,Z2330⟩,Z3498⟩,⟨⟨(R u79 Z340 79),Z5451,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,(R Z7107 u94 94),Z1396,Z1396⟩,⟨(R Z2670 u36 36),(R Z7664 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3758⟩,⟨⟨(R Z510 u90 90),Z6738,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u100 Z1848 100),Z7331,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2956 113),(R Z7795 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4168⟩,⟨⟨(R u79 Z748 79),(R Z6844 u46 46),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2107,Z7473,Z2107,Z2107⟩,(R Z3224 u118 118),Z4880⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5066,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1188,(R Z7018 u46 46),Z1188,Z1188⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7588,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3551⟩,⟨⟨Z378,(R Z5569 u90 90),Z378,Z378⟩,⟨Z1453,(R (R Z7125 u94 94) u116 116),Z1453,Z1453⟩,⟨Z2764,(R (R Z7693 u46 46) u94 94),Z2764,Z2764⟩,Z3800⟩,⟨⟨Z586,(R Z6779 u88 88),Z586,Z586⟩,⟨(R Z1920 u102 102),(R Z7359 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3008,(R (R Z7828 u46 46) u118 118),Z3008,Z3008⟩,(R Z4508 u124 124)⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z6882 u116 116),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u44 Z2140 44),(R (R Z7501 u88 88) u94 94),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3257 127),(R Z4914 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4920 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,Z6891,Z922,Z922⟩,⟨(R u44 Z2151 44),(R Z7506 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u100 Z180 100),(R Z5109 u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1205 u22 22),(R Z7025 u118 118),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u49 Z2511 49),(R Z7594 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3566⟩,⟨⟨Z390,(R (R Z5579 u90 90) u124 124),Z390,Z390⟩,⟨(R (R Z1494 u94 94) u95 95),Z7131,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2806,(R (R Z7701 u46 46) u94 94),Z2806,Z2806⟩,Z3826⟩,⟨⟨(R u15 Z622 15),(R Z6791 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1928 38),(R Z7375 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R Z7837 u46 46) u116 116),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4961 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z969 u81 81),(R Z6947 u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2186 u108 108),(R Z7525 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3351⟩,⟨⟨(R u65 Z239 65),(R Z5190 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1289,Z7072,Z1289,Z1289⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7615 u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3637⟩,⟨⟨(R u65 Z437 65),(R Z5841 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z7160 u116 116),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨Z2860,(R (R (R Z7730 u94 94) u116 116) u118 118),Z2860,Z2860⟩,Z3878⟩,⟨⟨(R Z693 u46 46),Z6811,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z2006,Z7413,Z2006,Z2006⟩,(R u44 Z3087 44),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4994 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1010 82),Z6972,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u48 (R u44 Z2255 44) 48),(R (R Z7548 u46 46) u88 88),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,Z3420⟩,⟨⟨(R Z295 u102 102),Z5297,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1367,(R (R Z7093 u88 88) u118 118),Z1367,Z1367⟩,⟨(R u49 Z2609 49),Z7644,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3699⟩,⟨⟨Z478,Z6721,Z478,Z478⟩,⟨(R Z1786 u36 36),(R Z7311 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2912,(R (R Z7763 u46 46) u116 116),Z2912,Z2912⟩,(R Z4096 u76 76)⟩,⟨⟨(R u15 Z726 15),(R Z6829 u94 94),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u48 (R u38 Z2045 38) 48),(R Z7451 u118 118),(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,(R u127 Z3165 127),(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5041 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,(R Z6997 u46 46),Z1136,Z1136⟩,⟨Z2345,Z7569,Z2345,Z2345⟩,Z3510⟩,⟨⟨Z349,Z5498,Z349,Z349⟩,⟨Z1404,Z7112,Z1404,Z1404⟩,⟨(R u49 Z2706 49),Z7672,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3763⟩,⟨⟨(R u79 Z550 79),Z6764,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z7342,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2977,(R Z7805 u116 116),Z2977,Z2977⟩,(R Z4376 u90 90)⟩,⟨⟨(R u15 Z760 15),Z6856,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2115,(R Z7489 u88 88),Z2115,Z2115⟩,(R u63 Z3234 63),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4925 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,Z6900,Z940,Z940⟩,⟨Z2168,(R Z7511 u88 88),Z2168,Z2168⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z194,Z5124,Z194,Z194⟩,⟨Z1247,(R Z7035 u116 116),Z1247,Z1247⟩,⟨(R u49 Z2522 49),Z7598,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3578⟩,⟨⟨(R Z400 u88 88),(R Z5596 u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1506,Z7136,Z1506,Z1506⟩,⟨(R u63 Z2826 63),(R (R Z7709 u94 94) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3832⟩,⟨⟨(R u79 Z647 79),(R Z6796 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1936 38),Z7382,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z3031 63),(R Z7842 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4723 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4966 u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z977,(R Z6951 u88 88),Z977,Z977⟩,⟨Z2229,(R Z7530 u88 88),Z2229,Z2229⟩,Z3357⟩,⟨⟨(R u38 Z256 38),Z5219,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1295,(R Z7080 u118 118),Z1295,Z1295⟩,⟨(R u49 Z2544 49),(R Z7620 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3644⟩,⟨⟨(R u65 Z447 65),(R Z5862 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7168 u46 46) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2875,(R Z7744 u46 46),Z2875,Z2875⟩,Z3885⟩,⟨⟨(R Z697 u46 46),(R Z6816 u118 118),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z2024,Z7422,Z2024,Z2024⟩,(R u63 Z3125 63),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5000 u76 76) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1048 u22 22),Z6976,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7553 u46 46) u88 88),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3454⟩,⟨⟨(R u15 Z308 15),(R Z5418 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,Z7097,Z1376,Z1376⟩,⟨(R u113 Z2634 113),(R Z7649 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3729⟩,⟨⟨Z484,(R Z6728 u116 116),Z484,Z484⟩,⟨(R u100 Z1796 100),(R (R Z7317 u88 88) u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2940 113),(R Z7767 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4111 u76 76)⟩,⟨⟨(R u15 Z733 15),(R Z6833 u94 94),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u100 Z2063 100),(R Z7464 u46 46),(R u100 Z2063 100),(R u100 Z2063 100)⟩,Z3195,(R (R Z4824 u90 90) u124 124)⟩⟩,⟨⟨⟨Z152,(R Z5048 u76 76),Z152,Z152⟩,⟨Z1155,(R Z7006 u116 116),Z1155,Z1155⟩,⟨Z2384,Z7577,Z2384,Z2384⟩,Z3522⟩,⟨⟨Z365,(R Z5518 u90 90),Z365,Z365⟩,⟨Z1414,Z7117,Z1414,Z1414⟩,⟨(R u113 Z2739 113),(R (R Z7683 u46 46) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3771⟩,⟨⟨(R u79 Z557 79),Z6769,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z1873 38),(R Z7346 u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2984,(R (R Z7815 u116 116) u118 118),Z2984,Z2984⟩,(R (R Z4415 u90 90) u124 124)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z6866 u116 116),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2125,(R Z7493 u88 88),Z2125,Z2125⟩,(R u63 (R Z3247 u47 47) 63),Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4935 u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z950,Z6923,Z950,Z950⟩,⟨Z2172,(R (R Z7515 u88 88) u94 94),Z2172,Z2172⟩,Z3317⟩,⟨⟨(R u65 Z221 65),Z5169,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,(R Z7057 u94 94),Z1274,Z1274⟩,⟨(R u113 Z2527 113),Z7604,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3595⟩,⟨⟨(R Z405 u88 88),(R Z5700 u124 124),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z7148 u46 46),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u127 Z2841 127),(R (R Z7715 u94 94) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3854⟩,⟨⟨(R u79 Z658 79),(R Z6800 u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z7395 u116 116) u118 118),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u127 Z3057 127),(R (R Z7852 u116 116) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4973 u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R (R Z6956 u88 88) u116 116),Z988,Z988⟩,⟨(R Z2238 u108 108),(R (R Z7537 u88 88) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3378⟩,⟨⟨(R Z268 u22 22),(R Z5228 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1304,(R (R Z7084 u88 88) u94 94),Z1304,Z1304⟩,⟨(R u113 Z2575 113),(R Z7629 u46 46),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3661⟩,⟨⟨Z455,Z6409,Z455,Z455⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7172 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2883,(R Z7750 u46 46),Z2883,Z2883⟩,(R Z4044 u124 124)⟩,⟨⟨Z708,Z6820,Z708,Z708⟩,⟨Z2030,(R Z7434 u94 94),Z2030,Z2030⟩,(R u63 Z3140 63),Z4765⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5031 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),Z6981,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2327,(R (R (R Z7561 u46 46) u88 88) u116 116),Z2327,Z2327⟩,Z3463⟩,⟨⟨(R u79 Z331 79),(R (R Z5429 u90 90) u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1392 u95 95),(R Z7103 u46 46),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2656,Z7659,Z2656,Z2656⟩,Z3738⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6735,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u100 Z1800 100),Z7323,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2952 113),(R Z7784 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4136 u90 90)⟩,⟨⟨(R u79 Z744 79),(R Z6838 u94 94),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2086,(R Z7470 u46 46),Z2086,Z2086⟩,(R Z3203 u46 46),Z4842⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5055 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z7014 u118 118),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2397 u112 112),(R (R Z7584 u46 46) u94 94),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3542⟩,⟨⟨Z372,(R (R Z5530 u90 90) u124 124),Z372,Z372⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z7121 u94 94),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R Z2750 u118 118),(R Z7687 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3794⟩,⟨⟨(R u44 Z580 44),(R Z6776 u116 116),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1917,Z7354,Z1917,Z1917⟩,⟨Z2990,(R Z7820 u116 116),Z2990,Z2990⟩,Z4460⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6878 u46 46) u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2136,(R (R Z7498 u88 88) u116 116),Z2136,Z2136⟩,(R u127 Z3251 127),(R (R Z4907 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4954 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u81 81),Z6936,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2182,(R (R (R Z7520 u88 88) u94 94) u118 118),Z2182,Z2182⟩,Z3324⟩,⟨⟨(R u65 Z232 65),Z5177,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z7066 u118 118),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u113 Z2532 113),(R Z7609 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3620⟩,⟨⟨(R u1 Z414 1),(R Z5826 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1651 96),(R Z7155 u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u127 Z2850 127),(R (R Z7720 u94 94) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3868⟩,⟨⟨Z677,(R Z6805 u88 88),Z677,Z677⟩,⟨(R Z1998 u47 47),(R Z7403 u88 88),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R Z3068 u124 124),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4978 u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z992 u18 18),Z6961,(R Z992 u18 18),(R Z992 u18 18)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R (R Z7543 u88 88) u116 116),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,Z3399⟩,⟨⟨Z284,(R Z5245 u124 124),Z284,Z284⟩,⟨Z1343,(R Z7088 u88 88),Z1343,Z1343⟩,⟨(R u49 Z2595 49),(R Z7636 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3680⟩,⟨⟨Z465,Z6715,Z465,Z465⟩,⟨(R u100 Z1752 100),(R Z7307 u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7755 u46 46),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,(R (R Z4068 u76 76) u90 90)⟩,⟨⟨(R Z720 u94 94),(R Z6825 u46 46),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u48 Z2038 48),(R (R Z7442 u94 94) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u127 Z3154 127),(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5036 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z6989 u94 94) u116 116),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2338,(R (R Z7565 u88 88) u116 116),Z2338,Z2338⟩,Z3500⟩,⟨⟨(R u79 Z341 79),(R Z5452 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1397,Z7108,Z1397,Z1397⟩,⟨(R Z2671 u36 36),(R Z7665 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3759⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6744 u46 46),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u100 Z1851 100),Z7333,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2958 113),(R Z7796 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4184 u124 124)⟩,⟨⟨(R u79 Z751 79),(R Z6845 u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2108,(R Z7476 u116 116),Z2108,Z2108⟩,(R (R Z3225 u94 94) u118 118),(R Z4881 u124 124)⟩⟩,⟨⟨⟨Z173,Z5070,Z173,Z173⟩,⟨Z1189,(R Z7019 u116 116),Z1189,Z1189⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7589,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3553⟩,⟨⟨Z379,(R (R Z5570 u90 90) u124 124),Z379,Z379⟩,⟨Z1469,(R (R Z7126 u94 94) u118 118),Z1469,Z1469⟩,⟨(R u38 Z2765 38),(R (R Z7694 u94 94) u116 116),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3810⟩,⟨⟨Z618,Z6780,Z618,Z618⟩,⟨(R Z1922 u102 102),(R Z7360 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7829 u46 46),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z4512⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z6883 u118 118),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2144,(R Z7502 u88 88),Z2144,Z2144⟩,(R u127 Z3260 127),(R Z4915 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4922 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,Z6893,Z935,Z935⟩,⟨(R u44 Z2152 44),(R (R Z7508 u46 46) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u100 Z183 100),(R Z5112 u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z7031 u46 46) u116 116),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u49 Z2514 49),(R Z7595 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3572⟩,⟨⟨Z392,(R (R Z5584 u90 90) u124 124),Z392,Z392⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z7133 u46 46),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u63 Z2811 63),(R (R Z7702 u94 94) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3829⟩,⟨⟨(R u15 Z634 15),(R Z6793 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1930 38),(R Z7379 u46 46),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3018,(R Z7839 u46 46),Z3018,Z3018⟩,(R Z4704 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z4963 u76 76),Z35,Z35⟩,⟨Z970,(R (R Z6948 u88 88) u94 94),Z970,Z970⟩,⟨(R Z2188 u108 108),(R (R Z7527 u46 46) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3352⟩,⟨⟨Z244,Z5191,Z244,Z244⟩,⟨Z1291,Z7074,Z1291,Z1291⟩,⟨Z2541,(R Z7616 u118 118),Z2541,Z2541⟩,Z3639⟩,⟨⟨(R u65 Z440 65),(R Z5850 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z7161 u118 118),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2866,(R (R Z7731 u94 94) u116 116),Z2866,Z2866⟩,Z3880⟩,⟨⟨(R Z694 u46 46),Z6812,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z2007,Z7414,Z2007,Z2007⟩,(R u44 Z3091 44),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4995 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1021 u88 88) u116 116),Z6973,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u48 (R u44 Z2261 44) 48),(R (R Z7549 u88 88) u116 116),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,Z3434⟩,⟨⟨Z300,(R Z5301 u124 124),Z300,Z300⟩,⟨Z1369,(R Z7094 u88 88),Z1369,Z1369⟩,⟨(R u49 Z2610 49),Z7645,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3703⟩,⟨⟨Z481,Z6723,Z481,Z481⟩,⟨(R Z1787 u36 36),(R Z7313 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2920 49),(R (R Z7764 u46 46) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u15 Z728 15),(R Z6830 u94 94),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z2046 38),Z7453,(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u127 Z3166 127),(R Z4814 u90 90)⟩⟩,⟨⟨⟨Z139,(R Z5044 u76 76),Z139,Z139⟩,⟨Z1141,(R Z6998 u116 116),Z1141,Z1141⟩,⟨Z2347,Z7571,Z2347,Z2347⟩,Z3517⟩,⟨⟨Z353,(R Z5501 u124 124),Z353,Z353⟩,⟨Z1408,(R Z7114 u46 46),Z1408,Z1408⟩,⟨(R u49 Z2707 49),(R Z7676 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3764⟩,⟨⟨(R u79 Z551 79),(R Z6765 u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z7343 u94 94),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2978,(R Z7806 u118 118),Z2978,Z2978⟩,(R Z4392 u90 90)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z6860 u116 116),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2116,(R (R Z7490 u88 88) u94 94),Z2116,Z2116⟩,(R u63 Z3237 63),(R Z4892 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4930 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,(R Z6918 u88 88),Z941,Z941⟩,⟨Z2169,(R (R Z7512 u88 88) u94 94),Z2169,Z2169⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z200 1),(R Z5125 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1248,(R Z7036 u118 118),Z1248,Z1248⟩,⟨(R u49 Z2524 49),Z7599,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3585⟩,⟨⟨(R Z402 u88 88),(R Z5650 u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1507,(R Z7142 u116 116),Z1507,Z1507⟩,⟨(R u127 Z2834 127),(R (R Z7710 u94 94) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3842⟩,⟨⟨(R u79 Z648 79),(R Z6797 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1937 38),Z7387,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z3036 63),(R (R (R Z7849 u46 46) u116 116) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4967 u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,(R Z6952 u88 88),Z979,Z979⟩,⟨Z2230,(R Z7531 u88 88),Z2230,Z2230⟩,Z3359⟩,⟨⟨Z258,(R Z5220 u124 124),Z258,Z258⟩,⟨Z1298,Z7081,Z1298,Z1298⟩,⟨(R u49 Z2546 49),Z7622,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3647⟩,⟨⟨(R u65 Z449 65),(R Z5866 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7169 u46 46),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2878,(R Z7745 u116 116),Z2878,Z2878⟩,(R Z3976 u76 76)⟩,⟨⟨Z702,Z6817,Z702,Z702⟩,⟨Z2027,Z7424,Z2027,Z2027⟩,(R u63 Z3126 63),(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5001 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1051 86),(R Z6978 u46 46),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7554 u88 88) u116 116),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3456⟩,⟨⟨(R u15 Z309 15),(R Z5419 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1388 u95 95),Z7098,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2635 113),(R Z7650 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3730⟩,⟨⟨Z485,(R Z6729 u118 118),Z485,Z485⟩,⟨(R u100 Z1797 100),(R (R Z7318 u88 88) u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2943 113),(R Z7768 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4112 u76 76)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z6835 u46 46) u94 94),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u100 Z2075 100),(R Z7465 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z3198 u46 46),(R Z4825 u90 90)⟩⟩,⟨⟨⟨Z158,(R (R Z5049 u76 76) u124 124),Z158,Z158⟩,⟨Z1167,Z7009,Z1167,Z1167⟩,⟨Z2393,(R Z7578 u94 94),Z2393,Z2393⟩,Z3524⟩,⟨⟨Z366,(R (R Z5519 u90 90) u124 124),Z366,Z366⟩,⟨Z1418,(R Z7118 u94 94),Z1418,Z1418⟩,⟨(R u113 Z2743 113),(R Z7684 u46 46),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3773⟩,⟨⟨(R Z562 u76 76),Z6771,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u38 Z1875 38),(R (R Z7349 u46 46) u94 94),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2986,(R Z7816 u116 116),Z2986,Z2986⟩,(R (R Z4416 u90 90) u124 124)⟩,⟨⟨(R u79 Z786 79),(R Z6867 u118 118),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2133,(R Z7494 u88 88),Z2133,Z2133⟩,(R u127 Z3248 127),(R Z4903 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4936 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z6925,Z952,Z952⟩,⟨Z2179,(R (R Z7516 u88 88) u94 94),Z2179,Z2179⟩,Z3318⟩,⟨⟨(R u65 Z225 65),(R Z5170 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1277,Z7058,Z1277,Z1277⟩,⟨(R u113 Z2528 113),Z7605,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3596⟩,⟨⟨Z406,(R Z5705 u124 124),Z406,Z406⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7149 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2846 127),(R (R Z7716 u94 94) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3860⟩,⟨⟨(R u79 Z659 79),(R (R Z6802 u46 46) u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z7396 u116 116),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,(R u127 Z3061 127),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4974 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R (R Z6957 u88 88) u118 118),Z989,Z989⟩,⟨(R Z2240 u108 108),(R Z7538 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3380⟩,⟨⟨Z275,(R Z5232 u90 90),Z275,Z275⟩,⟨Z1307,(R Z7085 u88 88),Z1307,Z1307⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7630 u116 116) u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3666⟩,⟨⟨Z459,Z6412,Z459,Z459⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7293 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2884,(R Z7751 u116 116),Z2884,Z2884⟩,(R Z4052 u76 76)⟩,⟨⟨Z712,Z6821,Z712,Z712⟩,⟨(R u48 (R u38 Z2032 38) 48),(R Z7436 u94 94),(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,(R u127 Z3151 127),(R Z4766 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5033 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),(R Z6982 u94 94),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2328,(R (R (R Z7562 u46 46) u88 88) u118 118),Z2328,Z2328⟩,Z3464⟩,⟨⟨(R u79 Z334 79),(R Z5430 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1393 u95 95),(R Z7104 u116 116),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2665,Z7660,Z2665,Z2665⟩,Z3739⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6736,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1817,Z7325,Z1817,Z1817⟩,⟨(R u113 Z2953 113),(R (R Z7791 u46 46) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4140⟩,⟨⟨(R u79 Z746 79),Z6840,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2104,(R Z7471 u116 116),Z2104,Z2104⟩,Z3209,Z4846⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5056 u76 76) u124 124),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1179 u88 88) u95 95),Z7015,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7585 u94 94) u116 116),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3545⟩,⟨⟨Z375,(R Z5563 u90 90),Z375,Z375⟩,⟨Z1447,(R Z7122 u94 94),Z1447,Z1447⟩,⟨Z2755,(R Z7689 u94 94),Z2755,Z2755⟩,Z3795⟩,⟨⟨(R u44 Z581 44),(R Z6777 u118 118),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1918 u102 102),Z7355,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2991,(R Z7821 u118 118),Z2991,Z2991⟩,(R Z4464 u124 124)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6879 u46 46) u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2138 44),(R (R Z7499 u88 88) u118 118),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3253 127),(R Z4909 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4958 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z965 u81 81),Z6939,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2183 u108 108),(R (R Z7521 u88 88) u94 94),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3325⟩,⟨⟨(R u65 Z233 65),Z5180,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z7067,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u113 Z2534 113),Z7611,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3632⟩,⟨⟨(R u1 Z415 1),(R Z5835 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z7156 u118 118),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u127 Z2852 127),(R (R (R Z7727 u46 46) u94 94) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3873⟩,⟨⟨Z679,Z6808,Z679,Z679⟩,⟨(R Z2001 u47 47),(R (R Z7407 u46 46) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u44 Z3079 44),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4984 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z998 82),(R Z6969 u118 118),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u48 (R u44 Z2249 44) 48),(R (R Z7544 u88 88) u118 118),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,Z3412⟩,⟨⟨(R u86 Z285 86),(R Z5256 u124 124),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1362,(R Z7089 u88 88),Z1362,Z1362⟩,⟨(R u49 Z2596 49),(R (R Z7640 u94 94) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3684⟩,⟨⟨Z471,(R Z6717 u88 88),Z471,Z471⟩,⟨(R u100 Z1753 100),(R Z7308 u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7756 u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,(R Z4072 u76 76)⟩,⟨⟨(R Z721 u94 94),(R Z6826 u116 116),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u48 Z2039 48),Z7445,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u127 Z3162 127),Z4810⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5037 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R Z6990 u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨Z2342,(R (R Z7566 u88 88) u118 118),Z2342,Z2342⟩,Z3501⟩,⟨⟨(R u79 Z343 79),(R Z5486 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1398,Z7109,Z1398,Z1398⟩,⟨(R Z2672 u36 36),(R Z7669 u46 46),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3760⟩,⟨⟨Z512,(R Z6745 u116 116),Z512,Z512⟩,⟨(R u100 Z1857 100),Z7336,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2961,(R Z7799 u46 46),Z2961,Z2961⟩,Z4188⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z6846 u118 118),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2110,(R (R Z7484 u46 46) u118 118),Z2110,Z2110⟩,(R (R Z3227 u94 94) u118 118),Z4882⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5071 u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1192,(R Z7020 u118 118),Z1192,Z1192⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7590,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3557⟩,⟨⟨Z380,(R Z5574 u90 90),Z380,Z380⟩,⟨Z1470,(R Z7127 u94 94),Z1470,Z1470⟩,⟨(R u38 Z2767 38),(R (R Z7695 u94 94) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3813⟩,⟨⟨(R u15 Z619 15),(R Z6782 u94 94),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1923,Z7361,Z1923,Z1923⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z7830 u116 116) u118 118),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,(R Z4644 u124 124)⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R Z6887 u88 88),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2145,(R Z7503 u88 88),Z2145,Z2145⟩,(R u127 (R Z3263 u95 95) 127),(R Z4916 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25351 ok25351)
