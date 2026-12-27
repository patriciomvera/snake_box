import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s27456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119856431841296) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 1135006070466052148) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327403610195) (lf 990907373118521426) (lf 64327403610195) (lf 64327403610195)) (node (lf 2105595) (lf 7453313359374526644262) (lf 2105595) (lf 2105595))) (node (node (lf 109960827576452) (lf 113255335444504) (lf 109960827576452) (lf 109960827576452)) (node (lf 828761849185206420) (lf 131954818023508) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029609626) (lf 801715508247674888) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326245) (lf 945857083797553208) (lf 3326245) (lf 3326245))) (node (node (lf 83418980840614172431630340) (lf 9298239962830412316700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126002723126591642) (lf 122605478772748) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16577781959) (lf 101162854842380) (lf 16577781959) (lf 16577781959)) (lf 3211625)) (node (node (lf 120956816408724) (lf 109963242799148) (lf 120956816408724) (lf 120956816408724)) (node (lf 118760746303624) (lf 122606687060006) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727329169461) (lf 972858891157831700) (lf 68727329169461) (lf 68727329169461)) (lf 13691543628))) (node (node (node (lf 1204363) (lf 98959536488472) (lf 1204363) (lf 1204363)) (node (lf 1958059) (lf 117659958689846) (lf 1958059) (lf 1958059)) (node (lf 48934106587207) (lf 666607512983797768) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658034753) (lf 91267250585638) (lf 8658034753) (lf 8658034753))) (node (node (lf 42334217707533) (lf 10469310492) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968418983) (lf 131955086458956) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 990866691792273416) (lf 139103053766813) (lf 139103053766813)) (node (lf 3506491) (lf 990910671452045372) (lf 3506491) (lf 3506491))) (node (node (lf 12282159239) (lf 98961684070440) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 115455096930316) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943819) (lf 7785480204) (lf 16040943819) (lf 16040943819)) (lf 3187075)) (node (node (lf 1826967) (lf 1135009369000722476) (lf 1826967) (lf 1826967)) (node (lf 8043708269824413548682) (lf 122607492366386) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781975) (lf 7969759141945038684196) (lf 16577781975) (lf 16577781975)) (lf 16644595832))) (node (node (node (lf 10000343173) (lf 360472) (lf 10000343173) (lf 10000343173)) (node (lf 133603213615283) (lf 117660227125306) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061472918) (lf 666607515668217864) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326211) (lf 7453313365971596410930) (lf 3326211) (lf 3326211))) (node (node (lf 1171591) (lf 9297969746852769595420) (lf 1171591) (lf 1171591)) (node (lf 31339772715033) (lf 16643981396) (lf 31339772715033) (lf 31339772715033)) (node (lf 942183) (lf 90163980304396) (lf 942183) (lf 942183)) (node (lf 3162439) (lf 115456506396754) (lf 3162439) (lf 3162439))) (node (node (lf 1269787) (lf 963875879145439272) (lf 1269787) (lf 1269787)) (node (lf 140750441873568) (lf 1004411578487455764) (lf 140750441873568) (lf 140750441873568)) (node (lf 138554573095116) (lf 6789167512429386874900) (lf 138554573095116) (lf 138554573095116)) (lf 1335320)) (node (node (lf 352291) (lf 13825065004) (lf 352291) (lf 352291)) (node (lf 5302214727) (lf 122609103093820) (lf 5302214727) (lf 5302214727)) (node (lf 136905708208312) (lf 7969822192339821985828) (lf 136905708208312) (lf 136905708208312)) (lf 918813493921382416))) (node (node (node (lf 11208417415) (lf 1135009369000722456) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412517) (lf 12885590080) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398278219) (lf 6789149491433807593480) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408153) (lf 891813885987225656) (lf 3408153) (lf 3408153))) (node (node (lf 10403094675) (lf 918844285615964188) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184565) (lf 1004393985495842824) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990819) (lf 945849385739436044) (lf 1990819) (lf 1990819)) (lf 3424599)) (node (node (lf 51129237069845) (lf 1135019264605519912) (lf 51129237069845) (lf 51129237069845)) (node (lf 127007486189767) (lf 891802892548751396) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990771) (lf 891794094777925652) (lf 1990771) (lf 1990771)) (lf 1335340)) (node (node (lf 1026919682161262724) (lf 9297996781644673400884) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1513271052682756112) (lf 1004423676470984774) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 9298289549712696230074) (lf 8117513238520078680100) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 900825488254566416)))) (node (node (node (node (lf 90119) (lf 138548129792016) (lf 90119) (lf 90119)) (node (lf 10994520700901422022666) (lf 136351522422836) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5704933397) (lf 122609640308818) (lf 5704933397) (lf 5704933397)) (node (lf 2056439) (lf 828753597881057318) (lf 2056439) (lf 2056439))) (node (node (lf 2885804043) (lf 14362001432) (lf 2885804043) (lf 2885804043)) (node (lf 99517749035156) (lf 14631370842) (lf 99517749035156) (lf 99517749035156)) (node (lf 68725718605909) (lf 8117396129536604045320) (lf 68725718605909) (lf 68725718605909)) (node (lf 3424553) (lf 972878682367131704) (lf 3424553) (lf 3424553))) (node (node (lf 810733704834072708) (lf 102258474057768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311931) (lf 122606686879756) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642281) (lf 118753161871372) (lf 66528037642281) (lf 66528037642281)) (lf 3441009)) (node (node (lf 221207) (lf 1080962874132037676) (lf 221207) (lf 221207)) (node (lf 58829174317131) (lf 1004421475300212774) (lf 58829174317131) (lf 58829174317131)) (node (lf 112434528969722038816768052) (lf 6567788577942053109796) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13825761358))) (node (node (node (lf 7158066364012550996100) (lf 112155286634520) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581201) (lf 864793388674187322) (lf 1581201) (lf 1581201)) (node (lf 135804250415315) (lf 801715503818178568) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249050817) (lf 7305739408983605051434) (lf 17249050817) (lf 17249050817))) (node (node (lf 81000833945388945089052676) (lf 864776894657429532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1107986675685277862) (lf 13825114190) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138553297944732) (lf 765693303332175884) (lf 138553297944732) (lf 138553297944732)) (node (lf 3408193) (lf 120954064437308) (lf 3408193) (lf 3408193))) (node (node (lf 13745439023113) (lf 109963377033256) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570745373) (lf 120952655151116) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980517099) (lf 738671706776043540) (lf 16980517099) (lf 16980517099)) (lf 3416479)) (node (node (lf 2214830105) (lf 12885426220) (lf 2214830105) (lf 2214830105)) (node (lf 1679437) (lf 122607492726834) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 6789203550022498926628) (lf 2039929) (lf 2039929)) (lf 810727101253746704))) (node (node (node (lf 1105927) (lf 864790088797028376) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 9298239979323086733370) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106603545) (lf 666607519426314248) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293449) (lf 828760195756130354) (lf 3293449) (lf 3293449))) (node (node (lf 1140973581) (lf 837755298235498524) (lf 1140973581) (lf 1140973581)) (node (lf 35737953542169) (lf 131956025983066) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 990882084149297164) (lf 1892581) (lf 1892581)) (lf 3293511)) (node (node (lf 10537361555) (lf 1135012667535654952) (lf 10537361555) (lf 10537361555)) (node (lf 178127595274316) (lf 1004421474092253204) (lf 178127595274316) (lf 178127595274316)) (node (lf 16175194343) (lf 765693307493105684) (lf 16175194343) (lf 16175194343)) (lf 837759151358033948)) (node (node (lf 1400995) (lf 131948912214060) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 118753631862844) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615707) (lf 891802890870947876) (lf 8389615707) (lf 8389615707)) (lf 109960826814480))) (node (node (node (lf 1122313) (lf 12885426200) (lf 1122313) (lf 1122313)) (node (lf 64325524332597) (lf 119859653066816) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439179) (lf 747672311913824264) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391773) (lf 990893079265771576) (lf 3391773) (lf 3391773))) (node (node (lf 14161207443) (lf 1135017067730141212) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261812) (lf 122604673794056) (lf 136352328261812) (lf 136352328261812)) (node (lf 860261) (lf 93466273333260) (lf 860261) (lf 860261)) (lf 3359067)) (node (node (lf 51129237020685) (lf 688168) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 945846088077295652) (lf 127008023109831) (lf 127008023109831)) (node (lf 7718199347) (lf 990873288056471572) (lf 7718199347) (lf 7718199347)) (lf 13087703092)) (node (node (lf 88859811120682653817520134) (lf 105565196386356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63227757764691) (lf 122608835002438) (lf 63227757764691) (lf 63227757764691)) (node (lf 14020102025499227619388) (lf 972867687250853924) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 927851484065415184)))) (node (node (node (node (lf 1138821) (lf 864776894657298456) (lf 1138821) (lf 1138821)) (node (lf 1053944578863022218) (lf 900825490804703286) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7852466261) (lf 118755041206360) (lf 7852466261) (lf 7852466261)) (node (lf 2023647) (lf 990883183661121574) (lf 2023647) (lf 2023647))) (node (node (lf 13624270987) (lf 16912449560) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 8043708269816829296716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556749) (lf 909801896486076424) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162419) (lf 972886377069330492) (lf 3162419) (lf 3162419))) (node (node (lf 810733704834072708) (lf 5637505064) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064438813) (lf 122607492284428) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196226605860044840) (lf 990902974870536204) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3539313)) (node (node (lf 1319067) (lf 100061195714604) (lf 1319067) (lf 1319067)) (node (lf 12175328513094859710474) (lf 1004400584847409194) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8121147447) (lf 7453232293481722200100) (lf 8121147447) (lf 8121147447)) (lf 1597524))) (node (node (node (lf 2483101701) (lf 136347495235608) (lf 2483101701) (lf 2483101701)) (node (lf 16107700368) (lf 9298023806540972556346) (lf 16107700368) (lf 16107700368)) (node (lf 135804250415255) (lf 990866690986311688) (lf 135804250415255) (lf 135804250415255)) (node (lf 1157563659344281792) (lf 828755797709619242) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 81000834017453136398098436) (lf 10469343260) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1515577) (lf 119860592590926) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 945837291111350284) (lf 778327) (lf 778327)) (node (lf 3522881) (lf 8117513259410799607882) (lf 3522881) (lf 3522881))) (node (node (lf 48932092846101) (lf 864793387331960872) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 7785406476) (lf 1581121) (lf 1581121)) (node (lf 16175112397) (lf 738671709728833556) (lf 16175112397) (lf 16175112397)) (lf 3408255)) (node (node (lf 4362346521) (lf 1638444) (lf 4362346521) (lf 4362346521)) (node (lf 5167996941) (lf 1004413779926663224) (lf 5167996941) (lf 5167996941)) (node (lf 66527500640313) (lf 7748434241857140441124) (lf 66527500640313) (lf 66527500640313)) (lf 702640709391581200))) (node (node (node (lf 4764852231) (lf 864791188308672536) (lf 4764852231) (lf 4764852231)) (node (lf 33538930286643) (lf 1117002671636545600) (lf 33538930286643) (lf 33538930286643)) (node (lf 136903762043081) (lf 6789140484234552836104) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293453) (lf 97863514685490) (lf 3293453) (lf 3293453))) (node (node (lf 9731956873) (lf 9297996768450533867548) (lf 9731956873) (lf 9731956873)) (node (lf 66524279119897) (lf 138554572243056) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 828753594659684364) (lf 1876131) (lf 1876131)) (lf 3178833)) (node (node (lf 12550627475) (lf 119860189937704) (lf 12550627475) (lf 12550627475)) (node (lf 1459221260487196676) (lf 122605479460884) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1958123) (lf 801722105317441556) (lf 1958123) (lf 1958123)) (lf 1335336)) (node (node (lf 55528357437477) (lf 14630469676) (lf 55528357437477) (lf 55528357437477)) (node (lf 1071978770998018190) (lf 14966128700) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980599019) (lf 990882084149493796) (lf 16980599019) (lf 16980599019)) (lf 7527082309176361648144))) (node (node (node (lf 9740061028098481635332) (lf 13422460952) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538661720085) (lf 9298239982621621616704) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733373595) (lf 765686707470549000) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408159) (lf 7969885253729721565240) (lf 3408159) (lf 3408159))) (node (node (lf 7748434236364146507923) (lf 112160655638556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 972852292678778888) (lf 102816351084699) (lf 102816351084699)) (node (lf 827429) (lf 97864319909900) (lf 827429) (lf 827429)) (lf 3539291)) (node (node (lf 85837127663781805736280084) (lf 1135024762163740712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486430125394151096454) (lf 990882084351082532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846315699) (lf 891794097865015316) (lf 16846315699) (lf 16846315699)) (lf 918841538850160698)) (node (node (lf 31338833174565) (lf 7600977391653600460852) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668838203410) (lf 990902975072010314) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 17249050845) (lf 6789167522324991524902) (lf 17249050845) (lf 17249050845)) (lf 1117002668415320080)))) (node (node (node (node (lf 1138823) (lf 85767544340504) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 13423263798) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820693) (lf 120954064461916) (lf 6241820693) (lf 6241820693)) (node (lf 8658067577) (lf 909818391173873702) (lf 8658067577) (lf 8658067577))) (node (node (lf 909820593553129611) (lf 864776894657396764) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 101717107859607) (lf 13690896460) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492372788973043788) (lf 74774575808520) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3359031) (lf 111058459639868) (lf 3359031) (lf 3359031))) (node (node (lf 5838675991) (lf 819754091852234792) (lf 5838675991) (lf 5838675991)) (node (lf 35738221977629) (lf 108858027065356) (lf 35738221977629) (lf 35738221977629)) (node (lf 1958123) (lf 115456506216460) (lf 1958123) (lf 1958123)) (lf 3252619)) (node (node (lf 1269911) (lf 918836583665713196) (lf 1269911) (lf 1269911)) (node (lf 120410282221707) (lf 990885382885965866) (lf 120410282221707) (lf 120410282221707)) (node (lf 16712130775) (lf 747687705881919524) (lf 16712130775) (lf 16712130775)) (lf 14631067738))) (node (node (node (lf 106501) (lf 102258474057752) (lf 106501) (lf 106501)) (node (lf 102816619602099) (lf 1135017069743407162) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116066455) (lf 6124985639985762959368) (lf 135804116066455) (lf 135804116066455)) (node (lf 3252619) (lf 93466273480746) (lf 3252619) (lf 3252619))) (node (node (lf 1187983) (lf 7084360458003596869660) (lf 1187983) (lf 1187983)) (node (lf 66524279136309) (lf 981902372551442516) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 81371645247500) (lf 1827023) (lf 1827023)) (node (lf 3227973) (lf 8117540285406610391122) (lf 3227973) (lf 3227973))) (node (node (lf 84628054252200188107210772) (lf 109964048203816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705601568) (lf 765693306889125908) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 138554573144292) (lf 7305658332095684329492) (lf 138554573144292) (lf 138554573144292)) (lf 107212048072720)) (node (node (lf 12953329809) (lf 927853678659469356) (lf 12953329809) (lf 12953329809)) (node (lf 6241755149) (lf 122607895478328) (lf 6241755149) (lf 6241755149)) (node (lf 141303956054201) (lf 801730901410463780) (lf 141303956054201) (lf 141303956054201)) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 1116992771199516696) (lf 11208302727) (lf 11208302727)) (node (lf 33538661834789) (lf 112163071557696) (lf 33538661834789) (lf 33538661834789)) (node (lf 136354006221000) (lf 8117306057544056471560) (lf 136354006221000) (lf 136354006221000)) (node (lf 3277077) (lf 7969939293626715226162) (lf 3277077) (lf 3277077))) (node (node (lf 3422724115) (lf 105563585773596) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 122604673400840) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 990883183660941324) (lf 1990891) (lf 1990891)) (lf 3277139)) (node (node (lf 14698373275) (lf 138551887888424) (lf 14698373275) (lf 14698373275)) (node (lf 1468220762757849094) (lf 765702102982148132) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1974385) (lf 7969822183543728963604) (lf 1974385) (lf 1974385)) (lf 113262784528428)) (node (node (lf 98967120789636) (lf 100067638165556) (lf 98967120789636) (lf 98967120789636)) (node (lf 7583948817) (lf 1004413780866187334) (lf 7583948817) (lf 7583948817)) (node (lf 16846315707) (lf 7969903257133114802212) (lf 16846315707) (lf 16846315707)) (lf 7084387473004291375120))) (node (node (node (lf 900799099506311300) (lf 927853678659469336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716973740197) (lf 13826064462) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003407790235) (lf 765686711228645384) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178789) (lf 8117477220718175928376) (lf 3178789) (lf 3178789))) (node (node (lf 46732801155093) (lf 119857237147676) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816283967642) (lf 74773770788872) (lf 102816283967642) (lf 102816283967642)) (node (lf 7047274535) (lf 945857082320945164) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 87971467575444) (lf 16912449576) (lf 87971467575444) (lf 87971467575444)) (node (lf 14497161414) (lf 90167738884132) (lf 14497161414) (lf 14497161414)) (node (lf 68727597867109) (lf 8117513229723985657876) (lf 68727597867109) (lf 68727597867109)) (lf 12886237248)) (node (node (lf 57728185999399) (lf 8043708256622689763380) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089988771729391762) (lf 111058459639871) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974959) (lf 801731997163995174) (lf 974959) (lf 974959)) (lf 112159850332176))))) (node (node (node (node (node (lf 90117) (lf 9150566924451595370512) (lf 90117) (lf 90117)) (node (lf 57728185999369) (lf 117659824472116) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241820755) (lf 1004423677276291154) (lf 6241820755) (lf 6241820755)) (node (lf 2105591) (lf 7748461264554416341030) (lf 2105591) (lf 2105591))) (node (node (lf 1138699) (lf 13825064984) (lf 1138699) (lf 1138699)) (node (lf 101167217918116) (lf 136352864600148) (lf 101167217918116) (lf 101167217918116)) (node (lf 9224371956382669815962) (lf 828737102253850632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 945857084602859576) (lf 3162407) (lf 3162407))) (node (node (lf 83418980840616371454885892) (lf 9298275991627431346204) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 90166329114636) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781927) (lf 108856349261836) (lf 16577781927) (lf 16577781927)) (lf 3260777)) (node (node (lf 120957017759892) (lf 918833285130780716) (lf 120957017759892) (lf 120957017759892)) (node (lf 14497161352) (lf 1004411579695415334) (lf 14497161352) (lf 14497161352)) (node (lf 112434676557187077582389332) (lf 990873289667346452) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 13691805772))) (node (node (node (lf 1335435) (lf 100059182333976) (lf 1335435) (lf 1335435)) (node (lf 1368207) (lf 119858981978166) (lf 1368207) (lf 1368207)) (node (lf 103367511432038939215151126) (lf 738665108095467528) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8657969217) (lf 6789203553321033809962) (lf 8657969217) (lf 8657969217))) (node (node (lf 42334217674757) (lf 1134992876326158364) (lf 42334217674757) (lf 42334217674757)) (node (lf 135801968418967) (lf 136353133035596) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053652125) (lf 990866692597579784) (lf 139103053652125) (lf 139103053652125)) (node (lf 3522875) (lf 118754235842620) (lf 3522875) (lf 3522875))) (node (node (lf 14429642887) (lf 12080021544) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 122609640030220) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846250187) (lf 6125057704176870785044) (lf 16846250187) (lf 16846250187)) (lf 3219847)) (node (node (lf 1826959) (lf 109964048203820) (lf 1826959) (lf 1826959)) (node (lf 8634004080183119200394) (lf 1004411580500721714) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781943) (lf 8117333094534983532580) (lf 16577781943) (lf 16577781943)) (lf 16912769148))) (node (node (node (lf 11074084997) (lf 136347495268376) (lf 11074084997) (lf 11074084997)) (node (lf 133603213631667) (lf 119859250413626) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 7748299118475156291592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 7969822200036403380274) (lf 3350935) (lf 3350935))) (node (node (lf 13892706439) (lf 7084387479601361141788) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 16912449620) (lf 66524279136297) (lf 66524279136297)) (node (lf 942187) (lf 909817289648668684) (lf 942187) (lf 942187)) (node (lf 3211591) (lf 990910673062690904) (lf 3211591) (lf 3211591))) (node (node (lf 3959660571) (lf 981890277923356712) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 909808494965243924) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 765693304540315668) (lf 1957999) (lf 1957999)) (lf 1597464)) (node (node (lf 417827) (lf 117653516222508) (lf 417827) (lf 417827)) (node (lf 7449731147) (lf 115455096930364) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315055288) (lf 8117396144929766834212) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 9664004112))) (node (node (node (lf 13355901063) (lf 109964048203800) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412501) (lf 1116998268757901376) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 747672308961034248) (lf 67626072694859) (lf 67626072694859)) (node (lf 3424537) (lf 909828284765143096) (lf 3424537) (lf 3424537))) (node (node (lf 12013707411) (lf 109961632448540) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 1004400582565707784) (lf 105565532897460) (lf 105565532897460)) (node (lf 8929278100447367282850) (lf 972870983906312204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490135)) (node (node (lf 33537051025421) (lf 963883575726948392) (lf 33537051025421) (lf 33537051025421)) (node (lf 113812943986823) (lf 1004411579561197604) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852679251) (lf 909808493555843092) (lf 7852679251) (lf 7852679251)) (lf 1597484)) (node (node (lf 1368103) (lf 900825490670485556) (lf 1368103) (lf 1368103)) (node (lf 184725470281744) (lf 108858631249990) (lf 184725470281744) (lf 184725470281744)) (node (lf 2072701) (lf 945846089486581796) (lf 2072701) (lf 2072701)) (lf 105562780467216)))) (node (node (node (node (lf 155655) (lf 9298275985030361579536) (lf 155655) (lf 155655)) (node (lf 10994736873683535806474) (lf 138550545711156) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 64327135158293) (lf 990910671653404760) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056431) (lf 828753598686363686) (lf 2056431) (lf 2056431))) (node (node (lf 5033287691) (lf 14630469656) (lf 5033287691) (lf 5033287691)) (node (lf 101167217803412) (lf 16107765872) (lf 101167217803412) (lf 101167217803412)) (node (lf 51133398294557) (lf 828737105206640648) (lf 51133398294557) (lf 51133398294557)) (node (lf 3162411) (lf 990893080071340088) (lf 3162411) (lf 3162411))) (node (node (lf 85771907383428) (lf 105557411594280) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064504365) (lf 93464864047116) (lf 33539064504365) (lf 33539064504365)) (node (lf 13282196226605860044900) (lf 120952453562380) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457393)) (node (node (lf 778263) (lf 1135006070465789996) (lf 778263) (lf 778263)) (node (lf 58829979623499) (lf 1004423674323501094) (lf 58829979623499) (lf 58829979623499)) (node (lf 112434676543674628493180980) (lf 6789149506826970382372) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 13826023502))) (node (node (node (lf 1089541) (lf 113254932480024) (lf 1089541) (lf 1089541)) (node (lf 1974465) (lf 105565599039546) (lf 1974465) (lf 1974465)) (node (lf 119311441748119) (lf 828737101985054728) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018097) (lf 7748461266753439596586) (lf 17249018097) (lf 17249018097))) (node (node (lf 81000834017446539126980612) (lf 109961632120860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107986675685277846) (lf 1117005965339295822) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138553297830044) (lf 801722100888010764) (lf 138553297830044) (lf 138553297830044)) (node (lf 3440961) (lf 7785480252) (lf 3440961) (lf 3440961))) (node (node (lf 18143619751945) (lf 918834384642424872) (lf 18143619751945) (lf 18143619751945)) (node (lf 532543) (lf 122610311200780) (lf 532543) (lf 532543)) (node (lf 16175161549) (lf 7748371182666264117268) (lf 16175161549) (lf 16175161549)) (lf 3539325)) (node (node (lf 2214830097) (lf 1135012667535654956) (lf 2214830097) (lf 2214830097)) (node (lf 630859) (lf 122607492825138) (lf 630859) (lf 630859)) (node (lf 66528306077785) (lf 801730897652367396) (lf 66528306077785) (lf 66528306077785)) (lf 109960826650640))) (node (node (node (lf 2617319431) (lf 109963242799128) (lf 2617319431) (lf 2617319431)) (node (lf 8929061900174174208146) (lf 9298276008120105762874) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426882073) (lf 6125057697579801018376) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 909824986230259762) (lf 3326217) (lf 3326217))) (node (node (lf 1140973577) (lf 102265050841116) (lf 1140973577) (lf 1140973577)) (node (lf 66524816023605) (lf 136354072559706) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 90166933094412) (lf 1925349) (lf 1925349)) (lf 3162443)) (node (node (lf 10537361547) (lf 112163608428584) (lf 10537361547) (lf 10537361547)) (node (lf 178126521466884) (lf 990873288258060308) (lf 178126521466884) (lf 178126521466884)) (node (lf 16175194319) (lf 765693308298412052) (lf 16175194319) (lf 16175194319)) (lf 864780749122306076)) (node (node (lf 1466531) (lf 136347495596076) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 122610042732604) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615675) (lf 909817289648865316) (lf 8389615675) (lf 8389615675)) (lf 79170474704912))) (node (node (node (lf 13745036271623) (lf 1116998268757737496) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339638464533) (lf 131954281152576) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139091) (lf 747672312719130632) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490077) (lf 101162049568824) (lf 3490077) (lf 3490077))) (node (node (lf 12013756563) (lf 7600977378459460927516) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1004411577682149384) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 828760191729549324) (lf 7047258149) (lf 7047258149)) (lf 3391835)) (node (node (lf 51131384569877) (lf 136347495596072) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393151111) (lf 1004418176631062564) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577880275) (lf 81370840268820) (lf 16577880275) (lf 16577880275)) (lf 107214598209590)) (node (node (lf 15503646887) (lf 9298023803242437673012) (lf 15503646887) (lf 15503646887)) (node (lf 50033618214931) (lf 945866978798223434) (lf 50033618214931) (lf 50033618214931)) (node (lf 114852675792889672658288700) (lf 990882084955062308) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 109960827142160)))) (node (node (node (node (lf 1204357) (lf 109961631989784) (lf 1204357) (lf 1204357)) (node (lf 33538124898341) (lf 7527136373262611120182) (lf 33538124898341) (lf 33538124898341)) (node (lf 5973385237) (lf 122610042962008) (lf 5973385237) (lf 5973385237)) (node (lf 1958111) (lf 91266444918822) (lf 1958111) (lf 1958111))) (node (node (lf 11476885643) (lf 85764860084252) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 113263388508236) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995575837) (lf 972852292208787464) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227955) (lf 108858631045180) (lf 3227955) (lf 3227955))) (node (node (lf 98966516703364) (lf 360488) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723570860077) (lf 122607894986764) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282196226605860028456) (lf 111057654333452) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3178869)) (node (node (lf 1319063) (lf 12214255660) (lf 1319063) (lf 1319063)) (node (lf 12175328519691929477130) (lf 122606955495466) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7986667575) (lf 7969741127546529169444) (lf 7986667575) (lf 7986667575)) (lf 131954482479188))) (node (node (node (lf 73733) (lf 138546786926616) (lf 73733) (lf 73733)) (node (lf 1466419) (lf 109963645714490) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 74773770108936) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 972870983906459690) (lf 3162371) (lf 3162371))) (node (node (lf 5301739535) (lf 1080949679992438812) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558581) (lf 131955220676686) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 972858889278226444) (lf 778319) (lf 778319)) (node (lf 3547567) (lf 945866980207509578) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846089) (lf 109963645501480) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806208975238779568160) (lf 14966226956) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980517069) (lf 738671710534139924) (lf 16980517069) (lf 16980517069)) (lf 3441023)) (node (node (lf 4362346513) (lf 131954818023468) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688525) (lf 1004418177973239864) (lf 51132458688525) (lf 51132458688525)) (node (lf 113643749955258445950812216) (lf 7969795170742057713700) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6641530507245635469328))) (node (node (node (lf 4765048839) (lf 109963377033240) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579237) (lf 1135017070146060352) (lf 31339638579237) (lf 31339638579237)) (node (lf 136354006221000) (lf 738665109706276872) (lf 136354006221000) (lf 136354006221000)) (node (lf 3326221) (lf 97864319991858) (lf 3326221) (lf 3326221))) (node (node (lf 10805715081) (lf 900825489059872796) (lf 10805715081) (lf 10805715081)) (node (lf 35737953443865) (lf 138555109113976) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 91263491948556) (lf 1925351) (lf 1925351)) (lf 3211601)) (node (node (lf 14698111123) (lf 1638440) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 81371645861908) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 828743699323617300) (lf 16040911055) (lf 16040911055)) (lf 1597480)) (node (node (lf 88255274378863047984037892) (lf 16107044908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092016033906830) (lf 7785406524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599003) (lf 90166933291044) (lf 16980599003) (lf 16980599003)) (lf 810727103401459728))) (node (node (node (lf 110510650499207) (lf 1638424) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325524299813) (lf 9298276011418640646208) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855819) (lf 7969759126551875895304) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440927) (lf 891813888269008952) (lf 3440927) (lf 3440927))) (node (node (lf 1220629) (lf 113260167282716) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 1004421473286946824) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876133) (lf 101159096745996) (lf 1876133) (lf 1876133)) (lf 3277149)) (node (node (lf 85837127663781805736280076) (lf 14630469672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466154191170060422) (lf 1004423674189283364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16309182643) (lf 7748542319452104507412) (lf 16309182643) (lf 16309182643)) (lf 12483584058)) (node (node (lf 22542605918217) (lf 918833285667848244) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361377491) (lf 1004423676739420234) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754468946140) (lf 765703200144965670) (lf 140754468946140) (lf 140754468946140)) (lf 1135017066924834832)))) (node (node (node (node (lf 1204359) (lf 981870486713761816) (lf 1204359) (lf 1204359)) (node (lf 1351112876580175884) (lf 7600977392753112088630) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 64327672045589) (lf 122610311397468) (lf 64327672045589) (lf 64327672045589)) (node (lf 8658067569) (lf 945847188998209574) (lf 8658067569) (lf 8658067569))) (node (node (lf 24740957888523) (lf 109961632088092) (lf 24740957888523) (lf 24740957888523)) (node (lf 135802102669479) (lf 1117004865827668044) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839352759550854397980) (lf 8117513223126915891208) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3424567) (lf 972892974139195452) (lf 3424567) (lf 3424567))) (node (node (lf 5838921751) (lf 864790088797028392) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311925) (lf 122608834625548) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056427) (lf 118754235842572) (lf 2056427) (lf 2056427)) (lf 3424633)) (node (node (lf 1269903) (lf 102260219002924) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 1004423674591936554) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130743) (lf 6789167521225479897124) (lf 16712130743) (lf 16712130743)) (lf 14631329882))) (node (node (node (lf 2483200005) (lf 105557411594264) (lf 2483200005) (lf 2483200005)) (node (lf 100617462112403) (lf 9298077849736501100602) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571270) (lf 6272559592575707807752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3285391) (lf 972870984980430890) (lf 3285391) (lf 3285391))) (node (node (lf 13892722831) (lf 900818891990007836) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558569) (lf 14362001492) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 747687700647411724) (lf 843877) (lf 843877)) (node (lf 3260741) (lf 972892976018292818) (lf 3260741) (lf 3260741))) (node (node (lf 84628054252196339615170568) (lf 918839882200645672) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806492703664705568800) (lf 1004396185324437524) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131957100675276) (lf 7748380189865518874644) (lf 131957100675276) (lf 131957100675276)) (lf 10939924496)) (node (node (lf 105563922071696) (lf 112155823800364) (lf 105563922071696) (lf 105563922071696)) (node (lf 14832738507) (lf 108858027065404) (lf 14832738507) (lf 14832738507)) (node (lf 140754200477912) (lf 828752495416639524) (lf 140754200477912) (lf 140754200477912)) (lf 9150287701274697891856))) (node (node (node (lf 13355786375) (lf 864793387331960856) (lf 13355786375) (lf 13355786375)) (node (lf 33538661834773) (lf 9150503900445091135552) (lf 33538661834773) (lf 33538661834773)) (node (lf 136354006221000) (lf 738665112659066888) (lf 136354006221000) (lf 136354006221000)) (node (lf 3293461) (lf 972875383832248370) (lf 3293461) (lf 3293461))) (node (node (lf 5570207763) (lf 8855301932278463594524) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719541) (lf 666607518017028104) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925315) (lf 91266444738572) (lf 1925315) (lf 1925315)) (lf 3293523)) (node (node (lf 8043618171440365453450) (lf 112155823800360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468229558850871302) (lf 1004396186398179364) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1657395039200723048) (lf 8117396136133673811988) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 13086916652)) (node (node (lf 125356406513826) (lf 7084387492795500675124) (lf 125356406513826) (lf 125356406513826)) (node (lf 7583932433) (lf 1004418178912763974) (lf 7583932433) (lf 7583932433)) (node (lf 16846250203) (lf 8117477209723059650596) (lf 16846250203) (lf 16846250203)) (lf 900822189719633936))) (node (node (node (lf 900799099506311300) (lf 112155823800344) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716973740181) (lf 117661166649428) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675210) (lf 801715504489578504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195173) (lf 909828286778523704) (lf 3195173) (lf 3195173))) (node (node (lf 46732801187861) (lf 131951865233436) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451504287914) (lf 74774576095240) (lf 137451504287914) (lf 137451504287914)) (node (lf 6912794663) (lf 972878680487821324) (lf 6912794663) (lf 6912794663)) (lf 3260771)) (node (node (lf 990879889489084564) (lf 1135043453861691432) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118760746303624) (lf 122606553301028) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727597867093) (lf 945837292588253204) (lf 68727597867093) (lf 68727597867093)) (lf 13087801408)) (node (node (lf 57727112241161) (lf 113261777895476) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970752647314) (lf 111058459811914) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 974943) (lf 801732000922091558) (lf 974943) (lf 974943)) (lf 113259361976336))))) (node (node (node (node (node (lf 155653) (lf 131951059927056) (lf 155653) (lf 155653)) (node (lf 10920724715757726105608) (lf 119858847760436) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 51132995624981) (lf 115455701016658) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105583) (lf 7969822193439333613606) (lf 2105583) (lf 2105583))) (node (node (lf 2885787659) (lf 688152) (lf 2885787659) (lf 2885787659)) (node (lf 101167217918100) (lf 138551887888468) (lf 101167217918100) (lf 101167217918100)) (node (lf 1810525) (lf 7748461248061741924360) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 8117540271112959230008) (lf 3309863) (lf 3309863))) (node (node (lf 99516339626131) (lf 98959536521256) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026797) (lf 122606552645644) (lf 35738222026797) (lf 35738222026797)) (node (lf 15503777959) (lf 111055640952844) (lf 15503777959) (lf 15503777959)) (lf 3309929)) (node (node (lf 270359) (lf 98961684070444) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 1004413778718703654) (lf 1663051) (lf 1663051)) (node (lf 112434676557187077582389300) (lf 81371645935636) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 1135019269370642508))) (node (node (node (lf 1597579) (lf 105557411561496) (lf 1597579) (lf 1597579)) (node (lf 1958055) (lf 900825491073138746) (lf 1958055) (lf 1958055)) (node (lf 103367511432038939215052822) (lf 747672307484426248) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249050873) (lf 801734199945347114) (lf 17249050873) (lf 17249050873))) (node (node (lf 42334217805837) (lf 810733698323677212) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968320663) (lf 138552156323916) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297944780) (lf 74774576168968) (lf 138553297944780) (lf 138553297944780)) (node (lf 3350935) (lf 118755041148988) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 1135006070465789992) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810925) (lf 118753631862796) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846250155) (lf 6567779561946705330196) (lf 16846250155) (lf 16846250155)) (lf 3375485)) (node (node (lf 999887088542466190) (lf 918839882200645676) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8634058123378647646346) (lf 1004418177570586674) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577650871) (lf 765702103586127908) (lf 16577650871) (lf 16577650871)) (lf 16913031292))) (node (node (node (lf 11074183301) (lf 138546786959384) (lf 11074183301) (lf 11074183301)) (node (lf 6863008549520194945170) (lf 131953878499386) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 8117233999950018412552) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 8117396152626348228658) (lf 3178761) (lf 3178761))) (node (node (lf 1695887) (lf 900822190524940316) (lf 1695887) (lf 1695887)) (node (lf 66524279136281) (lf 119861129461846) (lf 66524279136281) (lf 66524279136281)) (node (lf 942115) (lf 945846087204503564) (lf 942115) (lf 942115)) (node (lf 3227975) (lf 120954064535644) (lf 3227975) (lf 3227975))) (node (node (lf 6107144219) (lf 12885426216) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 1004413777510744084) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 7453250299084138692628) (lf 7584211023) (lf 7584211023)) (lf 85764591607836)) (node (node (lf 1351843) (lf 119852807913516) (lf 1351843) (lf 1351843)) (node (lf 7449731143) (lf 122609640030268) (lf 7449731143) (lf 7449731143)) (node (lf 140754200232120) (lf 828752498369429540) (lf 140754200232120) (lf 140754200232120)) (lf 1134986279256391696))) (node (node (node (lf 13356032135) (lf 918839882200645656) (lf 13356032135) (lf 13356032135)) (node (lf 33538930286629) (lf 1135012667535818816) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357961242) (lf 7969741112153366380552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490073) (lf 945857082320977976) (lf 3490073) (lf 3490073))) (node (node (lf 14161191059) (lf 13423050780) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475188) (lf 1004403881100640264) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876069) (lf 990885382684229644) (lf 1876069) (lf 1876069)) (lf 3211609)) (node (node (lf 33537319477261) (lf 13825065000) (lf 33537319477261) (lf 33537319477261)) (node (lf 127008023060679) (lf 909817291058266148) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679219) (lf 945837291111677972) (lf 7852679219) (lf 7852679219)) (lf 107214463991860)) (node (node (lf 10847144912192706764834) (lf 7527136372163099492404) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1728595) (lf 108859436351551) (lf 1728595) (lf 1728595)) (node (lf 68727329235005) (lf 8117540260117842952228) (lf 68727329235005) (lf 68727329235005)) (lf 9298023783451228373008)))) (node (node (node (node (lf 9518673074317735018500) (lf 85764591550488) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 90068884532266470469812234) (lf 900822192269770806) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241853525) (lf 118754235899992) (lf 6241853525) (lf 6241853525)) (node (lf 2056415) (lf 891803990382575654) (lf 2056415) (lf 2056415))) (node (node (lf 5033517067) (lf 16107044888) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 16644636792) (lf 1499191) (lf 1499191)) (node (lf 51133398229021) (lf 828737106011947016) (lf 51133398229021) (lf 51133398229021)) (node (lf 3244331) (lf 990893080876646456) (lf 3244331) (lf 3244331))) (node (node (lf 98966516703378) (lf 13422133288) (lf 98966516703378) (lf 98966516703378)) (node (lf 33539064504349) (lf 122606955347980) (lf 33539064504349) (lf 33539064504349)) (node (lf 13282160193960349040680) (lf 6979813388) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3482023)) (node (node (lf 778255) (lf 837769590141796396) (lf 778255) (lf 778255)) (node (lf 12175328519692063703115) (lf 122606687420454) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 112434676557187076642734132) (lf 747687702123823140) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 117660831105108))) (node (node (node (lf 872488965) (lf 5637472280) (lf 872488965) (lf 872488965)) (node (lf 1974417) (lf 8855301948771138011194) (lf 1974417) (lf 1974417)) (node (lf 135804250415303) (lf 74770817318920) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018049) (lf 7969822195638356869162) (lf 17249018049) (lf 17249018049))) (node (node (lf 81000834017453136398098442) (lf 918820090991181852) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1107986675685179542) (lf 8043744299713359953998) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1826911) (lf 828743699054886924) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 909835984165224518) (lf 3473729) (lf 3473729))) (node (node (lf 31337759285257) (lf 12214255656) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 6980100108) (lf 516155) (lf 516155)) (node (lf 16980467917) (lf 7969732111551181389844) (lf 16980467917) (lf 16980467917)) (lf 3359103)) (node (node (lf 4362346525) (lf 112163608428588) (lf 4362346525) (lf 4362346525)) (node (lf 5167996941) (lf 122607895019576) (lf 5167996941) (lf 5167996941)) (node (lf 66528306077753) (lf 7305712384087305895972) (lf 66528306077753) (lf 66528306077753)) (lf 79170474541072))) (node (node (node (lf 4764803079) (lf 918833285130780696) (lf 4764803079) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 109964048367680) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426865689) (lf 6272631650169745866760) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 972875381952970802) (lf 3178765) (lf 3178765))) (node (node (lf 1140957193) (lf 8855274910680699322396) (lf 1140957193) (lf 1140957193)) (node (lf 31339638497305) (lf 138553095848026) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990885) (lf 90167738400780) (lf 1990885) (lf 1990885)) (lf 3195211)) (node (node (lf 12550643867) (lf 113263120072744) (lf 12550643867) (lf 12550643867)) (node (lf 178127595208708) (lf 1004423673115541524) (lf 178127595208708) (lf 178127595208708)) (node (lf 1974511) (lf 6789203541226405904404) (lf 1974511) (lf 1974511)) (lf 10940022812)) (node (node (lf 1351717) (lf 138546787287084) (lf 1351717) (lf 1351717)) (node (lf 1071978770998051014) (lf 122610311200828) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255135803) (lf 945846087204700196) (lf 8255135803) (lf 8255135803)) (lf 9664036880))) (node (node (node (lf 22541666230281) (lf 1135012667535654936) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325255864357) (lf 136352327729216) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439131) (lf 6567806576947399835656) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522845) (lf 101162854875192) (lf 3522845) (lf 3522845))) (node (node (lf 14161240211) (lf 918820091528314908) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 909801897895477256) (lf 33539064487979) (lf 33539064487979)) (node (lf 958565) (lf 97860561813516) (lf 958565) (lf 958565)) (lf 3440987)) (node (node (lf 51131384569869) (lf 138546787287080) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489772093634) (lf 972867685841567780) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577880243) (lf 81371645575188) (lf 16577880243) (lf 16577880243)) (lf 13087719478)) (node (node (lf 15503515783) (lf 109963243061300) (lf 15503515783) (lf 15503515783)) (node (lf 12470512453668972429395) (lf 1004418179181199434) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 14020102025499227422780) (lf 990882085760368676) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 13422952464)))) (node (node (node (node (lf 1335429) (lf 918820090991050776) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 105565330604086) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610133) (lf 120953259155548) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058960071049438) (lf 91267250225190) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 13624369291) (lf 810733698323644444) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957911) (lf 9150512914241415659596) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 990866690986704904) (lf 68725718556701) (lf 68725718556701)) (node (lf 3277107) (lf 972888576092618812) (lf 3277107) (lf 3277107))) (node (node (lf 1237015) (lf 136347495268392) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 6375833612) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925227) (lf 972892974139195404) (lf 1925227) (lf 1925227)) (lf 3277173)) (node (node (lf 1319055) (lf 864793387331960876) (lf 1319055) (lf 1319055)) (node (lf 120410416455883) (lf 1004411579963850794) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130803) (lf 8117315080136474017828) (lf 16712130803) (lf 16712130803)) (lf 981902379597906006))) (node (node (node (lf 1409392645) (lf 98959536521240) (lf 1409392645) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 981894682412531770) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 74774575415304) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 990885382684377130) (lf 3187075) (lf 3187075))) (node (node (lf 9731956875) (lf 1134992876326191132) (lf 9731956875) (lf 9731956875)) (node (lf 31339772813353) (lf 136353267253326) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827035) (lf 990873288056143884) (lf 1827035) (lf 1827035)) (node (lf 3178821) (lf 972888577971781706) (lf 3178821) (lf 3178821))) (node (node (lf 84626873552489231146975240) (lf 12482723880) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705601592) (lf 1004392886789505044) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980418765) (lf 6789149498030877360148) (lf 16980418765) (lf 16980418765)) (lf 3506559)) (node (node (lf 10805813393) (lf 136352864600108) (lf 10805813393) (lf 10805813393)) (node (lf 761933) (lf 1004421476508172344) (lf 761933) (lf 761933)) (node (lf 113643749955258445145505848) (lf 8117369123332002562084) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 900805697044971536))) (node (node (node (lf 9597689991) (lf 918834384642424856) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579221) (lf 7600977398250670227520) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564376776) (lf 7748371176069194350600) (lf 14564376776) (lf 14564376776)) (node (lf 3490065) (lf 891810590539431986) (lf 3490065) (lf 3490065))) (node (node (lf 87970662170760) (lf 7527136358968959959068) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524816023593) (lf 14966128703) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 945847186716147724) (lf 1990887) (lf 1990887)) (lf 3244369)) (node (node (lf 12550627467) (lf 131954818023464) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 122605479559188) (lf 47834057990151) (lf 47834057990151)) (node (lf 1958119) (lf 7305739396888977145876) (lf 1958119) (lf 1958119)) (lf 102265520603180)) (node (node (lf 88255274414891845003001860) (lf 16643981356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7583948877) (lf 14966227004) (lf 7583948877) (lf 7583948877)) (node (lf 16980598971) (lf 90167738597412) (lf 16980598971) (lf 16980598971)) (lf 98965710602256))) (node (node (node (lf 110510650499205) (lf 136352864600088) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325524299797) (lf 981896882375311436) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 8117333079141820743688) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490079) (lf 891813889074315320) (lf 3490079) (lf 3490079))) (node (node (lf 29139004497941) (lf 10469670940) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109979) (lf 990866691188293640) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 891813885987192844) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 121506572230805) (lf 16107044904) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 90166933577764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1126035163082014898) (lf 909808496374530068) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 13087752250)) (node (node (lf 57727112241189) (lf 112162266251316) (lf 57727112241189) (lf 57727112241189)) (node (lf 1089990970954113218) (lf 111057654505546) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1056863) (lf 765703203097755686) (lf 1056863) (lf 1056863)) (lf 7600977371862391160848)))) (node (node (node (node (lf 1335431) (lf 10469212184) (lf 1335431) (lf 1335431)) (node (lf 1400999) (lf 927841584434233398) (lf 1400999) (lf 1400999)) (node (lf 7852433429) (lf 7785480287) (lf 7852433429) (lf 7852433429)) (node (lf 8658067521) (lf 972868785957175334) (lf 8658067521) (lf 8658067521))) (node (node (lf 24740957921293) (lf 918820090991149084) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669463) (lf 8043744298613848326220) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766861) (lf 945830696323792904) (lf 139103053766861) (lf 139103053766861)) (node (lf 3506487) (lf 990907372917112892) (lf 3506487) (lf 3506487))) (node (node (lf 12282159251) (lf 109963242799144) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 111057050353676) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925323) (lf 118755041148940) (lf 1925323) (lf 1925323)) (lf 3449251)) (node (node (lf 1826971) (lf 12482723884) (lf 1826971) (lf 1826971)) (node (lf 120410416439435) (lf 122606955855914) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880279) (lf 765702100633337892) (lf 16577880279) (lf 16577880279)) (lf 16107462768))) (node (node (node (lf 172037) (lf 13422133272) (lf 172037) (lf 172037)) (node (lf 133602945179827) (lf 12482936890) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191327264458147414166) (lf 6567707497755597504520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293443) (lf 93466273841194) (lf 3293443) (lf 3293443))) (node (node (lf 1171595) (lf 810733700471226396) (lf 1171595) (lf 1171595)) (node (lf 35737953558553) (lf 14630469716) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 801730896981164044) (lf 876645) (lf 876645)) (node (lf 3293509) (lf 990907373722501202) (lf 3293509) (lf 3293509))) (node (node (lf 84628054252200188107210760) (lf 927847081589604392) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953526433) (lf 1004400583371014164) (lf 12953526433) (lf 12953526433)) (node (lf 138554573144268) (lf 747678908983590932) (lf 138554573144268) (lf 138554573144268)) (lf 13087408144)) (node (node (lf 303139) (lf 13690830892) (lf 303139) (lf 303139)) (node (lf 14765629642) (lf 122608834625596) (lf 14765629642) (lf 14765629642)) (node (lf 140754200477880) (lf 7305739405685070168100) (lf 140754200477880) (lf 140754200477880)) (lf 79167790317584))) (node (node (node (lf 11208351879) (lf 109963645501464) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299827) (lf 9298077853035035983936) (lf 64325524299827) (lf 64325524299827)) (node (lf 16644776136) (lf 738665113464373256) (lf 16644776136) (lf 16644776136)) (node (lf 3326229) (lf 990889782341763122) (lf 3326229) (lf 3326229))) (node (node (lf 5570453523) (lf 9150449837458353291292) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297269) (lf 1004384089891045384) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925283) (lf 91267250044940) (lf 1925283) (lf 1925283)) (lf 3359063)) (node (node (lf 1286173) (lf 13690830888) (lf 1286173) (lf 1286173)) (node (lf 1468229559387742214) (lf 1004400584444756004) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1974511) (lf 828743702276407316) (lf 1974511) (lf 1974511)) (lf 117660831105068)) (node (node (lf 125355399856260) (lf 837768492375031860) (lf 125355399856260) (lf 125355399856260)) (node (lf 184725470298188) (lf 1004421477447696454) (lf 184725470298188) (lf 184725470298188)) (node (lf 16846250171) (lf 909817291662245924) (lf 16846250171) (lf 16846250171)) (lf 102264245534736))) (node (node (node (lf 109960357789828) (lf 13690830872) (lf 109960357789828) (lf 109960357789828)) (node (lf 99517816152213) (lf 119860189937748) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191345281055680184474) (lf 7748434226463977652232) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227941) (lf 7969939296925250109496) (lf 3227941) (lf 3227941))) (node (node (lf 83417800140907063963435012) (lf 136349911810076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 137451504287898) (lf 122604674252808) (lf 137451504287898) (lf 137451504287898)) (node (lf 16040911047) (lf 990893079265738764) (lf 16040911047) (lf 16040911047)) (lf 3309923)) (node (node (lf 990879889489084564) (lf 837768490630152236) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13490503816) (lf 1004400584578973734) (lf 13490503816) (lf 13490503816)) (node (lf 68727597867061) (lf 945837293393559572) (lf 68727597867061) (lf 68727597867061)) (lf 1638563)) (node (node (lf 31338833158153) (lf 12080283700) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206034056095482002) (lf 122609103437898) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 909407) (lf 828753594928267302) (lf 909407) (lf 909407)) (lf 9664364560))))) (node (node (node (node (node (lf 286725) (lf 136349106503696) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (node (lf 7852433491) (lf 122609640210514) (lf 7852433491) (lf 7852433491)) (node (lf 2105567) (lf 8117396146029278461990) (lf 2105567) (lf 2105567))) (node (node (lf 5033271307) (lf 136347495596056) (lf 5033271307) (lf 5033271307)) (node (lf 828761849185206420) (lf 14362935382) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51133398294605) (lf 7969822176946659196936) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326247) (lf 972878681561825336) (lf 3326247) (lf 3326247))) (node (node (lf 99516339626117) (lf 100059182366760) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738222026781) (lf 91265840758796) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108016365720617126) (lf 115454224334860) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3285391)) (node (node (lf 778273) (lf 12080021548) (lf 778273) (lf 778273)) (node (lf 50033081294923) (lf 1004418176765280294) (lf 50033081294923) (lf 50033081294923)) (node (lf 112434676557187077582258228) (lf 6272640672762163413028) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 113262784577614))) (node (node (node (lf 1597587) (lf 13422100504) (lf 1597587) (lf 1597587)) (node (lf 130853293572238) (lf 7527136375461634375738) (lf 130853293572238) (lf 130853293572238)) (node (lf 119311441748167) (lf 765686706262343688) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249050865) (lf 828755793951522858) (lf 17249050865) (lf 17249050865))) (node (node (lf 80999653353768227677749252) (lf 837755296490553372) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 828762948696850582) (lf 963883575726997582) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510666272924) (lf 738671705165299724) (lf 121510666272924) (lf 121510666272924)) (node (lf 3375425) (lf 120953259130940) (lf 3375425) (lf 3375425))) (node (node (lf 963870385950048390) (lf 864791188308672552) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570810909) (lf 122610042732556) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772246187) (lf 6789140490831622602772) (lf 15772246187) (lf 15772246187)) (lf 3391869)) (node (node (lf 1318945) (lf 105558753935404) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 1004423675128807474) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150697582724241866934) (lf 765702104391434276) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 702640708586242064))) (node (node (node (lf 90169886703749) (lf 819754091852234776) (lf 90169886703749) (lf 90169886703749)) (node (lf 8929061901273753084066) (lf 138550948364346) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426882133) (lf 666607518621007880) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 828760194950823986) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 7527109337371195686940) (lf 1187857) (lf 1187857)) (node (lf 35737953542185) (lf 136353804124246) (lf 35737953542185) (lf 35737953542185)) (node (lf 13060808272824844976162) (lf 972867685371379724) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3260743)) (node (node (lf 6107389979) (lf 1116998268757737512) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 945837291984273428) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 7969759133148945661972) (lf 16175194347) (lf 16175194347)) (lf 89620667007004)) (node (node (lf 1368227) (lf 688172) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 118753161895996) (lf 61028197556295) (lf 61028197556295)) (node (lf 2056315) (lf 828752499174735908) (lf 2056315) (lf 2056315)) (lf 810727101253910544))) (node (node (node (lf 7305658333200028598407) (lf 105558753935384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538930286613) (lf 117660629778496) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 8117315064743311228936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375389) (lf 972878680487854136) (lf 3375389) (lf 3375389))) (node (node (lf 12013723795) (lf 1117002669220626460) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 74771019038728) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852597349) (lf 93465468026892) (lf 7852597349) (lf 7852597349)) (lf 3277145)) (node (node (lf 33537050976269) (lf 1117005965339246632) (lf 33537050976269) (lf 33537050976269)) (node (lf 118210990497927) (lf 1004413778584485924) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255332403) (lf 972858889278554132) (lf 8255332403) (lf 8255332403)) (lf 12080930868)) (node (node (lf 10847144904496058220550) (lf 864790090139303988) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 50033618231379) (lf 108859436556358) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020102025499227619420) (lf 972867686445547556) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 918844284810657808)))) (node (node (node (node (lf 1106053) (lf 85764859985944) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 102266795671606) (lf 12550758539) (lf 12550758539)) (node (lf 51133264076821) (lf 122610042863704) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023663) (lf 972868784883204134) (lf 2023663) (lf 2023663))) (node (node (lf 11476787339) (lf 16643981336) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 16913072252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 891787497708158984) (lf 68725718605853) (lf 68725718605853)) (node (lf 3506477) (lf 101162855235640) (lf 3506477) (lf 3506477))) (node (node (lf 98966046916740) (lf 112155286667304) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570860085) (lf 97862910623756) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282196222757368004648) (lf 7785119756) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506545)) (node (node (lf 86441664369572614215221262) (lf 864791188308672556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175256455500821782538) (lf 122606687518758) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8121147479) (lf 7305658340891777351716) (lf 8121147479) (lf 8121147479)) (lf 1335380))) (node (node (node (lf 1409359877) (lf 327704) (lf 1409359877) (lf 1409359877)) (node (lf 16174817425) (lf 9150449853951027707962) (lf 16174817425) (lf 16174817425)) (node (lf 119311441649815) (lf 972852292208394248) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248952513) (lf 828755796904312874) (lf 17248952513) (lf 17248952513))) (node (node (lf 81000834017453136196747268) (lf 85767544471580) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1107986125593821334) (lf 117661569302606) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778331) (lf 81367887151116) (lf 778331) (lf 778331)) (node (lf 3506497) (lf 945864781184254022) (lf 3506497) (lf 3506497))) (node (node (lf 48929945329673) (lf 1116992771199516712) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 14966128652) (lf 516151) (lf 516151)) (node (lf 16980517093) (lf 8117306064141126238228) (lf 16980517093) (lf 16980517093)) (lf 3383707)) (node (node (lf 2214797329) (lf 13422460972) (lf 2214797329) (lf 2214797329)) (node (lf 6241755211) (lf 1004411580903374904) (lf 6241755211) (lf 6241755211)) (node (lf 66528305946681) (lf 7453286336677250744356) (lf 66528305946681) (lf 66528305946681)) (lf 9663873040))) (node (node (node (lf 2617368583) (lf 12080021528) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 13423345728) (lf 1482805) (lf 1482805)) (node (lf 1549304248486510676) (lf 6567779555349635563528) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3244301) (lf 990889780730888242) (lf 3244301) (lf 3244301))) (node (node (lf 10035172900632860393480) (lf 9150422815860589019164) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279119913) (lf 136355548954736) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 765703198936973324) (lf 1876163) (lf 1876163)) (lf 3244363)) (node (node (lf 14698127515) (lf 13422460968) (lf 14698127515) (lf 14698127515)) (node (lf 178127595274244) (lf 81370840555540) (lf 178127595274244) (lf 178127595274244)) (node (lf 16040943823) (lf 801722101559345172) (lf 16040943823) (lf 16040943823)) (lf 13087506460)) (node (node (lf 29140078370853) (lf 14362001452) (lf 29140078370853) (lf 29140078370853)) (node (lf 1071978770998050958) (lf 6980100156) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599027) (lf 972867685371576356) (lf 16980599027) (lf 16980599027)) (lf 1116971880478507024))) (node (node (node (lf 9740061023700435124228) (lf 112163608428568) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 64325255864341) (lf 138551351017536) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 6789167505832317108232) (lf 138003542139083) (lf 138003542139083)) (node (lf 3359007) (lf 7748524324844804292664) (lf 3359007) (lf 3359007))) (node (node (lf 14161436819) (lf 7896125283639350624284) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 1004413776705437704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 945853783786012684) (lf 7852564517) (lf 7852564517)) (lf 3490139)) (node (node (lf 85837127537679366701088780) (lf 14362001448) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7896134315035445444742) (lf 1004421475165995044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846315731) (lf 7748524305053594992660) (lf 16846315731) (lf 16846315731)) (lf 864793393975787578)) (node (node (lf 1035927981061849222) (lf 13423247412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512451469814947858) (lf 972888576562495562) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16980599005) (lf 90167738957860) (lf 16980599005) (lf 16980599005)) (lf 1080973871396290576)))) (node (node (node (node (lf 1597573) (lf 927827290380009496) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 9150449851752004452406) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852499029) (lf 122610311299164) (lf 7852499029) (lf 7852499029)) (node (lf 2105473) (lf 891803992664358950) (lf 2105473) (lf 2105473))) (node (node (lf 13624500363) (lf 837755296490520604) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 963882476215369804) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718491165) (lf 74773770502152) (lf 68725718491165) (lf 68725718491165)) (node (lf 3309875) (lf 990902974870536252) (lf 3309875) (lf 3309875))) (node (node (lf 3691192343) (lf 138546786959400) (lf 3691192343) (lf 3691192343)) (node (lf 35738221977645) (lf 14965768204) (lf 35738221977645) (lf 35738221977645)) (node (lf 7181262891) (lf 115455700910092) (lf 7181262891) (lf 7181262891)) (lf 3309941)) (node (node (lf 1826977) (lf 109963645501484) (lf 1826977) (lf 1826977)) (node (lf 113813212455051) (lf 1004413778987139114) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712130791) (lf 747687705076613156) (lf 16712130791) (lf 16712130791)) (lf 14362894422))) (node (node (node (lf 2483134469) (lf 100059182366744) (lf 2483134469) (lf 2483134469)) (node (lf 92487031319405306755432466) (lf 13423296570) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164759) (lf 6051198663690790535176) (lf 135804116164759) (lf 135804116164759)) (node (lf 3219847) (lf 93465468174378) (lf 3219847) (lf 3219847))) (node (node (lf 9731956871) (lf 6862999529118679597084) (lf 9731956871) (lf 9731956871)) (node (lf 31339772813337) (lf 138552290541646) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 81370839941132) (lf 1827031) (lf 1827031)) (node (lf 3195205) (lf 990902976481296458) (lf 3195205) (lf 3195205))) (node (node (lf 84628054144109948558278664) (lf 1135009369000722472) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 96718788228421268288241696) (lf 1004393986301149204) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135039063198040268) (lf 747678906030800916) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 109960826740752)) (node (node (lf 12953329821) (lf 138551887888428) (lf 12953329821) (lf 12953329821)) (node (lf 630797) (lf 122607895380024) (lf 630797) (lf 630797)) (node (lf 136905775325369) (lf 801730900605157412) (lf 136905775325369) (lf 136905775325369)) (lf 702640712344371216))) (node (node (node (lf 10134560903) (lf 12214255640) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864371) (lf 918839882737614912) (lf 64325255864371) (lf 64325255864371)) (node (lf 16644776150) (lf 7969732104954111623176) (lf 16644776150) (lf 16644776150)) (node (lf 3178773) (lf 909824989048946738) (lf 3178773) (lf 3178773))) (node (node (lf 1204243) (lf 864776895999770652) (lf 1204243) (lf 1204243)) (node (lf 66524816023577) (lf 74773166129160) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 972868784883023884) (lf 1892547) (lf 1892547)) (lf 3162451)) (node (node (lf 14698111115) (lf 136352864600104) (lf 14698111115) (lf 14698111115)) (node (lf 1468229559387799623) (lf 1004393987374891044) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1958095) (lf 7748461254658811691028) (lf 1958095) (lf 1958095)) (lf 105564055535660)) (node (node (lf 88255274414894044026257412) (lf 16912449580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231057) (lf 909835982755938374) (lf 5302231057) (lf 5302231057)) (node (lf 16846315739) (lf 891802893152731172) (lf 16846315739) (lf 16846315739)) (lf 900819990696345616))) (node (node (node (lf 79174032212100) (lf 138551887888408) (lf 79174032212100) (lf 79174032212100)) (node (lf 64324987297813) (lf 13691846732) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855771) (lf 765686710423339016) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522847) (lf 7969903268128231079992) (lf 3522847) (lf 3522847))) (node (node (lf 46731190542357) (lf 1134992876326518812) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260044443) (lf 1004423672310235144) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274567) (lf 909828284765110284) (lf 7047274567) (lf 7047274567)) (lf 3514795)) (node (node (lf 121506840682645) (lf 16643981352) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125705) (lf 122606553202724) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727597867123) (lf 7969939277134040809492) (lf 68727597867123) (lf 68727597867123)) (lf 107215269298240)) (node (node (lf 31338833174537) (lf 927840484922605620) (lf 31338833174537) (lf 31338833174537)) (node (lf 981902380672499858) (lf 122609103339594) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007735) (lf 6789203551122010554406) (lf 1007735) (lf 1007735)) (lf 918813494458548240)))) (node (node (node (node (lf 1597575) (lf 2953117720) (lf 1597575) (lf 1597575)) (node (lf 1400975) (lf 12214501430) (lf 1400975) (lf 1400975)) (node (lf 1761367) (lf 14966227048) (lf 1761367) (lf 1761367)) (node (lf 8658034801) (lf 990883184466690086) (lf 8658034801) (lf 8658034801))) (node (node (lf 42333143965709) (lf 85767544438812) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617327796375) (lf 119860458373196) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733389981) (lf 972852293282758664) (lf 121510733389981) (lf 121510733389981)) (node (lf 3359035) (lf 115456506216508) (lf 3359035) (lf 3359035))) (node (node (lf 14429642899) (lf 918833285130780712) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 122609103093772) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925291) (lf 120953259130892) (lf 1925291) (lf 1925291)) (lf 3506553)) (node (node (lf 1237135) (lf 1080966172666970156) (lf 1237135) (lf 1237135)) (node (lf 8634058124478226456770) (lf 122606955954218) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880247) (lf 7748398213060121411620) (lf 16577880247) (lf 16577880247)) (lf 16107724912))) (node (node (node (lf 303109) (lf 5637505048) (lf 303109) (lf 303109)) (node (lf 102816485367955) (lf 1135009369000935482) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002144061571222) (lf 6789068426640514777096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3318163) (lf 828760191998033970) (lf 3318163) (lf 3318163))) (node (node (lf 13892706443) (lf 98966515908636) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 16107044948) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 828752495148040204) (lf 876647) (lf 876647)) (node (lf 3342661) (lf 990907374527807570) (lf 3342661) (lf 3342661))) (node (node (lf 84628054252200188107194376) (lf 105558753935400) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17248559289) (lf 122605479100436) (lf 17248559289) (lf 17248559289)) (node (lf 138554170441932) (lf 747678909788897300) (lf 138554170441932) (lf 138554170441932)) (lf 13086916632)) (node (node (lf 319523) (lf 1135019264605519916) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 111057050353724) (lf 1695823) (lf 1695823)) (node (lf 1153058410315055288) (lf 7453313358275015016484) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 109960826781712))) (node (node (node (lf 13355835527) (lf 12482723864) (lf 13355835527) (lf 13355835527)) (node (lf 29140480991253) (lf 113262583201856) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 6272640657369000624136) (lf 1794139) (lf 1794139)) (node (lf 3375385) (lf 97864320352306) (lf 3375385) (lf 3375385))) (node (node (lf 10134659219) (lf 9298023790048298139676) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 1004392885984198664) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990851) (lf 828755793682972684) (lf 1990851) (lf 1990851)) (lf 3408215)) (node (node (lf 15944730714125) (lf 1117004865827602472) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 122606552842276) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105585) (lf 828743703081713684) (lf 2105585) (lf 2105585)) (lf 119859854393388)) (node (node (lf 1026919682161262724) (lf 102266661453876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 184723188580368) (lf 990900776048754758) (lf 184723188580368) (lf 184723188580368)) (node (lf 16846119099) (lf 7969939285930133831716) (lf 16846119099) (lf 16846119099)) (lf 9297996761853464100880))) (node (node (node (lf 109960827576454) (lf 1117004865827602456) (lf 109960827576454) (lf 109960827576454)) (node (lf 101716973625493) (lf 1638484) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 801715507442368520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309861) (lf 8117513249515194957880) (lf 3309861) (lf 3309861))) (node (node (lf 83418980732527781374738436) (lf 138548935098396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 137451504222362) (lf 81370235961356) (lf 137451504222362) (lf 137451504222362)) (node (lf 16040911015) (lf 101162049536012) (lf 16040911015) (lf 16040911015)) (lf 3178857)) (node (node (lf 120957017759898) (lf 864790088797028396) (lf 120957017759898) (lf 120957017759898)) (node (lf 118760746303624) (lf 1004403883113906214) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528305913909) (lf 8117540251321749930004) (lf 66528305913909) (lf 66528305913909)) (lf 1638595)) (node (node (lf 57728185999397) (lf 1080962874132299828) (lf 57728185999397) (lf 57728185999397)) (node (lf 5973385299) (lf 1004421478253002834) (lf 5973385299) (lf 5973385299)) (node (lf 115457138689183988937637950) (lf 7305739406784581795878) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1116971880478834704))))))
set_option maxRecDepth 524288 in
private def p27456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad27b6cd8308123afa7b1c03d0202328c1a743f98ae60fe250bca171ec5386e69f84091c353dae5aa840918113da66b684091d3d0fe607783f89ecf341c2048cae9ecb0d1429384e2942f285c16982bd125d285e4a382c1142d30e66318c3902ce30927b1c85910620aec4354f6181ca0fea00fc017003e01da7afcf511ea93d76020810b1eb7006c03b4f59896e115a7abc24d0052083c0aa82fe9eab01640f74f53896a12dc1fa4f518a0613fc30a4235838608d27a7c34701ca0fe27a6c5d505f93c1e3138f069e9718a41a04f49868e0fe2429c8530576218a7a3c4f303b93d1627b804d0a1e01c4324c7050dea192276ac6111da93d0e020807c82430ab4090807c9e8306d42518f3c9e7f175417f4f3d829a05fa79dc527012e084279cc4e90a1d08260e08085041126b62aa855109c523863f388e1013a26b279bc44b1519202e4058133025e32b2405ccfb025a32ca401c4e9069d1eee40187bb091e202a79ac6090c02170a106c1c1011a083235ec6f50d79196e37a865a9e670ee40b48f031df2328e35f865d8d4a197264dcc9b080e328a798c4d309aa1782797c4cb099a1782770c5051dc13cb6305860d06be0f32795c0fb02e13ca6305860903d60abc793c19f044d07b630581ed044d3c9630e83369e473c3431286149e430d0c25c84b706e93c7e1138091018a0e8a348c7210d21077e0e2827f008a077a78dc0bb01a93c5e07783fc851f0cbc14746358c6a1ada78ac03306993c461a1805f018a0dd2787c2931dc119a639486689e1b17442e784e29dc3071c77043cf897203141e74f0b8a3a14ea2eec5dd1e0f151c30a4f05896a177c30a41838ae603bc1244181830206440c14ef984c6107406c810294270b4c1608a129d0b13ac0ea4e7789f6014c1ae4e7183a6191e037863f8cf618d6391864682233a1c0888c8709e6370410081bd00663a242728e710222321c01986351cee139433f863f0d7a0d341d88cfa8c7306f433c86b50dfe07541a7857f0a1d17162ea86148b83171430185c08c6b18d474486390d7a18fc33f84f30222321c74484e51b8206f41008e708dbb1b74397865e9ab30edc67d463989ca133c265834d069e0ea420b84071e2e0e9231ac111190e3a24272802119f600b46ac8f07069e18e431a8e849ab304446438cfb005a025c7168f1109ca1af431f867f09e63704360c20103a51a2e77886b48c730ee467d411199f60edc0884635899e13342038f0c822333ec2728e890d823c1c35e863f0cfe1ae431c864f09e6370478281111cee18d47168f0b03a6086473346358d6a18d434584f31b8206f404182150a2e082a088c1bd0106008400880971c5a08540578efd03ae05740888d588d833a2436084f31b823be426884cf04ee09846ac8e430082038c0144ef99e1e0ea474484cf09963c5433c86350dae3c6c0208cfb1ab20ec41dc841d1cee3a1477c83a49e373c5433f863f0d7a13cc6e0803f0d823a2427284d1099e00a478d8d591e3b10741a74f1b8cfe18fc35e8e8909ca039473e8407069d3c562798dc1007e06f427281d503ae3c2c716821519f53c3e2798dc1007e06f474484e51e1e010467d8d5904ee3c0c35e863f0cfe3bf40ea82151e1638b2787c4f31b8200fc0de86c11d12139426884cf00523c3c35e863f0cfe3c6c7168f0b03aa09dc78a4f1b807e3c647334f1584c23c546ac4f19837a09cc10981d69e2b038c7214f0f9e060d446ac840701ca39f2782c4f3007e3702360cf050d823c3c02c8e05037e3a2427281f51ce33c540ea46c180b639c4024801b0cfe18fc35e86790c6a1b0427b8e8909ca133c266835d069e107c20383f91cf93c2e0fa8f0a9e2f3a142348e7c8c7718ec38a858a9e2b09cc7334f138b4a04941554f11842a3c3e2798dc09e1b39f423483fa8d971b2c39086b49e1708747024f098032004403d4f07869a3c1601c8cfa9e0713b401e841d06a13c062b885df04953bfe20580db02053bf6277827703ad3bee2d28125087d3be622f84691cfa158c06d83f08cb31c1c32c4113827a16d4086c6650dee1c7a040c1130026043203fc081001e01fa777c3451ddd3bde06f81089ddf149c04b83a281c3177417d40df81c2037c0d246839dde1a0a1e7c557079d3bd625c855707a51a1e25c83ce8c87190c34346c98dea1b22779c7210d953bc631a86c0800f001c00084f903cd3bbe39086fe9ddb1c843454111849e0442775c02102213ba636186cc8db318ec36c470189ee0d6a31bc6370e011a5631d86948d8718dc36141d9838a09fc0ec4ee7838a07620eec1c503b91a4e39086828d1b1a4c38c868c83c307140f0454189f2143a091c11f024600a229ec541099614f2772c121023a00a2771c5d3029e11fa770c06503dd3b7e34f872f0e490ce619583389dbb09ec07182489db70c2c5144ed9832606640bf4e7987720ec473c4ed78296053c1d24ed582ea05dc0d24ed3832a066c0bf4ecb9d1a09cc6e14ec9882e100c74141d3837a074a128c2511d963b22766cced198209846874ecb9d9a37541298e5284a33b2c134825104ca36e2768c6011d9f053417e4ecd84ae09b46d54ec99d923b2e765825d04e636a2765cdc704b23922764cdbb1c7e09847364ec787aa29e2653c413069530de7638c37005a00c46534c379d8e30dc01b8c209d8f00bc01a803b1845) (ReplayFast.packedGroup 6 0x40f6545903b94f20f643f650399f62074a7e4c5711f9140de2e585eca06b06642415033836a05fa818c1590bbe11fa05bc0b5016e00a2817c5a3055d40b62c9811b05213e9624b83151f4908ee772802904760aaa815c48f09162b0a814c2c5022e164414850278896113455d4f3790e63cdc54350259e760724241809302a6084426d8028a047049422150218b1e16ca80fc14902f1407607680e90349406e0bf8f3d0296084280cc80707ae2ad280bc14d03493f76061854b1fb940560a682fea0272b3c40383d9156940462ab80c507a1403e7b185829ecb02fc7b24ff982363fe2806c27d1f89402e09381a4a01305347a650078d4e0cea795c14509163caa802c19b043e0bfa801c04b03d140062e485ec91fb23f424b8aa29fff038c1224ffd824a11027fdc347068a11f27fcc593051d19b61cc8157090105ce33681729f4b050c2e58fa502e519be331866e9fef05142324ff580720d347f9c0ab1fe3194c35f4fef8c6e1ada7f6c1811da605fc06a804100e63f527f5c0df021d3fa60208ca700513f9e1af83cc9fcb3a9420e8d669fc7329c03b4fe18cc61aac19d4f778ba63dda7efc041021d3f761b183d082df03dc0b74fdb867205cc33586ae9fb33ec41a74fd78ada169a177c14305dd3f560a4814b00510bbe18a82ee9fa7045c09e4fd1829e05fa7e7c1a5053e089a7e6c14d1e7d3f2e2ce86149f9315b430a4fc7836e3cf27e2c04503c13f0e2878fc18c6e19ea7dfc143060e05ca7dec60f044d3eee0a182ef8b960bba0c1c18305f93ee630e8fb786723ed62f68fb38e2a1aa27d8c6810d7d119e2e6838708cd3ebe77282ac9f5b177c2414fab81ee04e27d4c11b0849199e07b85930ccd3e9e33486709f4b17b4336c66d0e553e8e0a385cd05dd3e8608c813c9f3f13cc0ed4f9d829e12027cdc50506e53e660cd80d49f2f05142478f958b92119a7bbc39509013d961cb80989ebf0e541e74f5782b2177c2404f3386be3bd2792c1ad1e3f188c19c47118d621c4278cc6330d693c1e33286ae9dfb1b6435d4ef98e2a17fa742c6bd0ce9329e02a80570349285e2a583d090a313b47c6480380863b9a39ac0ef0ae6092a399c1cb1ead18e627686388ccf122c3334731838e3d7a397c3451e3d1cb60e38f808dbf12d436f4729895e3dda393c03310051c8e2e88f068e43214450b471d86563c9238cc03d1e651c3601d8efc8def13bc78c46f5837a3a12377c03d1df10cee195833a841707041054291865e0a420f4c1bf03d107960df81e483cf06fc0f341d5837a07520ebc1bd03ad08de0e18236866f0cac19b433586560cd2199c32b06651ace01e8ca688cf12bc23346738d6619ca358c6b30d611a8e35986a2831f1bdc0c7466b8dee19aa352c6f70ddd195637b86548ccb1bdc332400d8d4a0032340c6a50d01194e35286528c971a94325463d8dea18f2328c6f50ca11b6e37a86da8e171c3438546e18e3a1b8238ac7290e4d1bae39486ea8df31cbc37c46418e5e1902374c72f0dd11a7e397869e8d331cbc34c47078e0e1c52379c7070de51b9e38386e68dab1c6436a46cf8e321b3a327c7190c9d1b9639186e48da71c8c36946778e4219da319c7210c651b5e39086d68bff1cc42ff46fd8e6a17fa37dc7330bfd1be639685fe898f1bec26346778df2131a33ac6fd098d063e33a818e8ce719dc0c7466f8ce6063a320c66f031d0036320800c8c7b18f400646338c660032177c32d05dd11962578464884712c42114425896210927aac1c71ea93d860e48f649e1f0d1c7b0420d8a0a3c3a0f6c5170419030606081ec9e2f15cc78b4f0183963c02771c4a11dc5076602281d883b707140ed43d389720f4a23dc4b508f50e9e1a283a687430d141d0439f868a0e7a76ec1cb1db90f3625c83cc87a312e41e843f5868e0fd20f7c1c703dd08460e48210848b072c1224249839609221fec34707f90fde1a383f686e70d0c1b94443896e110a220c4b7088110fe25b843e849b072c12642478396091a125c1cb04950dd61a1837486e30d0c1b8436d86860db21b7c34306dd0e8e1a283a2874b0d141d243fb868e0fea21dc4b7087510f625b843c890712d4241447f896a11fa23ec4b508f9120625a84809daf0d1476b4f8586863e127a9c3471ea53cee0e48f3a9df712dc77d41838396060a331c71d0cc53e4e770837e8dc711b40d246718ce2063a344c71d0d111a7634e86f70dc51a6e38e869a9f233d8c2c44f8f829a05e27c6c5891f170d3c7b1c6bd0e2d386e06c8f629a7734ec70d465b8cb61c5a7c4c5290a5e138a7c3c05900ca0dfa7c2c0650a0a0dd27c1c1cb0baa173c1264f81818202f40144f7d802e133c0ee4d7787f2115c494c411080e10746bb48539efa214c41382bd1251214e16988529eff174c25085f29efb218c50882c112710fe61a383f89a77101c20e8d3a9ef707140218f55099207727bcc1ad060e050c0b846df82ae02d40d24667828612c47bb83e70dd21bac39787290cce1b7c0b88185084519b6359866c9eef051c2e683e708c93dd62ea82fa888f113422388888a8f15242a384e28e371c7438d485190a23dd441282bf10453dd616b82c5124d214616c82c305aa2142622cc971866059c6234c319eea30c40b5816d184130c6622816718613dd66208c2d02d232527b9c0591ee3010403b4f6f8d22)) (q (ReplayFast.packedGroup 6 0x307c40d800d01fa2c345db40fd81fa303c30386110562433a07ec00d007e2ddc01e8b51183e13b43038611088a16ec1a486bb0e0e2c345db85af11121624504856504fa2ea2006cc1f09da0d4435d8707001a158c1c380fd0b1209d45e840fd81fa307c006856309da0d4435a86d7070e036c83483ee870f03f425b83870b523d648138c0e870f307c0068563110213b41a886bb0e0e1afc32985830b120e1c5a885e3182e205c127846502ba0202232c3bb165e2fdc04380af064a2f421c3c4b5097211842478bf70cb214741d38b9d165e020c1c380ae801b220460f84ed06a21aec38386b50d221afc07e8ad5096e12b425a8c07068e3c5c5d487030aca197427682630dde03642c58589035205142b38237046a123c2328315022e1bb4378869b0d4619cc814800d1f7541a62d4844b2135412e02d8f2090371074203881b16a118ee31d86ba96471324834489187620d42444c26917a1220625a8abc90330d447d890808e07435c5a8410182021afa32cc4b50972149e04b8527074d0e1e10b8bd081fb1c0c07e8881180d03f659784b5096e0fdc86b8b51183e0fe45d4826301ae2c8c1c385e30952057440c83a9006a03f432c86bb1e05220682583e71109206e86b8c0690330e1c2f18b23102f12d425243879646205c1c383a911222cbc251803921ae020460f8c07049e13b42b184070b163d8c1a84387896a222c85c8bf7102e1c0c25c90d7070e0f9c603481796a2206485c881717ed0e1e43d83871101205e5e88b51032e067425a84b9165e05e40b3881510360e1c40b481996462cbc44884a311122f440b388189f673ecc2f450cb896e12d486150c5a0720d4285fc3b906a142ce071810e8cb7196c2c54b238c1a181c2f98b22a1373d646074b23982e2c8c825c4b511152c8e448848911092c4e0cb819d02fd2c461bb90b4961b00fc01e8b7703b22d4207fcca301fd1b9637286b69113107460f43358c460cd2381c4b7111113162628b0d164e2cbc27486070c222ccc2dd84110b56412c1278b111f1a00fc5828703162d2c4625b84b50ac2158c59180e507f91c0e12784e9218a09f45898b11217e159485985890e0e1c0a825ca09162e09cc86944c5961a2c9c59784e90c0e1844580803d08260d3c35f86bb0d6e197434087070c6e2ccc2dd85ab216642fc58984c5141209d458b44c5a0ae2c442d590d9049e09e4825858d02062c5c58284c506521c32501c44b14052c365978b17161a432c84d90d51601436625b84b501ae036c06c8b23162215cc1fe50d5a19a2ccc13a8920a137435c5918b2f161a13a425b8b3321aa101c1a7909b0d6d435e25b84b521914356865803f21a73f1458250cb965e2c5c27486070c22432c01f8b05218a433a865cb2f219643463038611219f16f47ac50cd883a2cca865c24f161a2c5c27484b7218a2c140ea867b213718dc84d90b2a18305e42534b0d962e13a425b84b5217e2c4c860824f218a2c1401f81f516122c34580827b16662c442b290c7080e2c8c864c0e507ed431e25b909b1f192c3658b90c5160a00fc599841d043a0d3c58686bf0d021bda862c24f04fe09e45808b33162200f420e907f8aca03641a786b50d7e1aec348865d20fd43068608ad904023e7c58250c190062c1401f8803160a2c5c27484b7096a430458082711eb216a4599841d1f1a158c2b28b231622430e1a38f16a1832c5c27484b700823d1c58284570b522ccc087827301ca2c8c2b184071f1942fe0ff8203160a2b6485ec0431e8d42ee2d48f5896372c6c7c28b089f8b13cc7e250b9896a12e485bc51d073d42d602d836ea16713a425b84b9208a2c6c7c28541161142c62ef815905fd3ede30e85c91f6d159e2b385cb046d3e6e0328f9aa15f18ac2e145c58c4e1712856cfef0a193e660c88f98a157139c82543b380a6079a1c9c08707660e4a854c4c307e1429e81883a6a14b1b6c34b50a384e608640eb50a184ea059c77f509f8ba611ea84ec51f0a75426e2d48456a133168427150978a3a0e8a84ac5270749424e22e908d0c561852848c4a5029e12aa847c14f0905423622e859908a9422e312845ca11313dc026835aa0eb13dc83a5087852607ba842c4f70a1d040632e8100a0471694811508386da0dd402d8382a10300fc0eb507d81ba096411b907d03ad41fe38382370dde0c542c5507d8d2219e203cc37700f13f6e0d68fda81130c244bf404f8c420cea006c1bf0112013c006507b81ca042a321c6430d7d28a618a8a28a0f3133426c853ea0ef16b42c4439388c20e4a83ac04d20e9192603786490a1941d61e0835aa0e713dc2864ee99dd20e42838c1d520df3ec41a6506d80660d3c31a806ea0d7080c01986bf0d6e192c31b8071058a3ce2834c4d30a7d419e26484d30a754196071824ca0430464810810d821a04e270dc41d1c35418e2d68a08a0c3003c00d810ea0bf3f640ea505d810a02aa82dcfc10a19416628b8390a0af139c13190568d8f1b643634fc389d63f0c37a463f8c7e074a82bc5652095415653c83d70fd9414e7ec81d686af13dc1ab5051884e413e02d8372a09b023428b8392947f0c1c1908a3ea09716ac20a8588a09303bc2b9824ca08f193c055467d810a02ba327c64f0cf91a7634e902c86bb13dc026835ca08b13dc79c5043884e3d3a820c56901ba0fba81fc5650b11) (ReplayFast.packedGroup 6 0x12dc25a84b9083a3dac5c783471e2e0fdc7a98bab01ae008400d84d50ac2136412f83a717fa0e2411a828d03dd0e2634b86950d7a131c1a68289071107860f0841d16f5078607984b7096a1d7c20e84131ed62e3c60983f71ea6004c00d84d5099a2fb40f0475f883a104c8688c128acf13a42b346ed80420e9a2b3cb3517c22bac59a856715c21bb4597837f025e21c2376c56715c21bb43af8b35005e181c25b861108ae16a444485bd0eca093c13c8f8d0aca2f423b2c76504ea2dfa3b2cf8d0eca27e2575c88901fa2bac59a840b01fa2bac2b38ae1166a00bc58d87270d7e19748508b7e8ebf12dc25c875e8ddb2f6c5f086ed16b52e0e85d858896b7159c5708201006213ac82f46ed84ee222233bd05b03a9159e37684d70c0e184444489f90cee2c4459785bb0b5610442b3888693f312dc25a85630aca2bac78b8bd08cef2f6c5c1888913f22d8c5ad84e70dda134c200821d172a00ec0de84b50972107433b851717b20e7c58d83a9042a0d447d8870c96b7139c35a8bdb00763c724fcc6ed0992010e02181dc8ddb27e45e890cb0dda2bac5ad8b35111209bc2d6856309d200f42048f8c9747102444849f9a0962e0c02c81a10c2208cc4fc82ab03dd27e68258b831eaa2f6c44482631112139c5c1856517461a5c35e803d1e391bb682586ec88032cd427b84f911122f2c200824f09ea09dc13189f917a22fdc0078ee697ef3c848438b8297a312dc25c8bd097db07bc16e845697d308040ea440189ee13e459a840117c31074444440189ee13e4200888897470a341498ba301b208d2200cb35007a13dc27c8401165e12ec26090c688032f8427b84f9111216ac22286110c0e16ec200888697c3184422286070b7610042b346ed97060164843440189ee13e444484f709f2100420a86ed15d52f2e27b84f917962f6e15f8b1a8ddb435c3764bd197463e145be4bcba1a213dc27c8b2f16b604c430886070b8616c44474aeb896e12e45c38f8517b52b8625b84b915d63e145704bbd81e62cd25d7c5bd08ad2dfe5de84b709723e145c04b5b896e12e45d78f8516fd2c6e25b84b916352b963498644940700fc82f49f9896e12e4572438b9406213a1c4c4b509720e2c1c489f8966b0afc2624b019de239da3ddc1391e0e0cda376c2bf16010e4602281dc857f12d425c82bf0cb21bb428e83a700222cd401c83911e8e2d6a1c8c391096a12e428e83a70032020c00890b9075200341aa86bf0ca61eec054815d096a12e428e83a716af0084008810a8f77031c7a38b56872342e41d4800d072203343dd4bad842e05b405747bba172068c0cb806901aa12d425c851d074e020c1d4867320ba02a410b815d16be003430686070c2212d47e28bd5179a17cc13f85bd175a16b43dd4b359e8e2cd25dcc48f15792ede7f7834c967741bc0e946ed857e1bb410a82190cb22e4a376c2bf21720ea401b800d09d62cec25a82bf097214741d380210106004485c83a90ce600dc00686530d0202bc0eb824f02ba04243764bb3843209cc0eb4b9781062d145cb4bb1878211925cbc087010a2e5a5d4cff1015d2e760208f5b021d2dde27c804b03f6079a360c4eb0d811d6627581d28723194c35f835589d20d3215fc391057e00e45a0875921ae2dac00684e916be0d545bd86bb080e158c3838b770b120c942c14b778b5216ac7ac8b6e96af01dc56f47598432003427490d706aa2f5400684e90d6e18dc86b84b709722f142038b57039e1d648228bbd1f0a2e0427c8f3896af435c5e285630d761c1c2c487598b5216ac7ac8bca857f0e4415f8b4121ae1d625a2c51f04212d060228f46857f435c15f4b3b8d7e0d3215fc037001a13ac15f8bfd010e0ec41aa86bf0ca61a0405581d3018e07d41008b8f1ee62bf215fc037001a13ac15f83550d7e1a040eb827304c22e821aacb3b06aa2fb42038bfc96770edc1a84ae589f213dc3afcb571f0a2d8a15fd0cb057e206c3accb7b16d6101c4e3435587620d3215fc037001a13ac07190cb06aa0afc13d891303ea08045c78b87170a2b841d88407010e010444881090d7e057432980ae857f00dc00684eb219606843038611055a16f415f8bb317622dfc5dc83b103ea101c86242bf8c0e065c0ff8907122a0afc1a0890a86ab00dc27581bd01c6432c0e581a3096e067425a84b91f0a087404c891303fe080459d8bb317622ebc57283b1010e010402c834d00521ad43af875906aa1d7259dc27b0c1a067414982ff1ffd2cde7f8834c872300345a28087168213a401c83b1069a1ad47788ef3078211941c88b370a2e087459d4b55832e067425a90c096832d145a0800d076213a401c834d0d6e18dc5bb84b9096e3e1459b8b9d0a1e16a45aa85ab1eb22d225cec1f503f62cd485e8adc96ef12dc25c84f909ee2cdc7c28b4096a316ac56043eb87d616b42d58bb487d7304c2d88bb886ab0fac1aa86328cdf19bc09b4b11896e12e45884b3f80da02a2597c4b709722e247c28bdc961b010456ac05900f9222625b84b9171e3e145f4488181c6092a40dc4f32019205e5c58f8517c11c0e28f85388ddb2d340b68b3e83af13ac01b81d68d4713c48404673877642e22b3cac1096e409a232c05309f60d6a1c3c3a9217109f62b1865b1dfd003600683a9165e0eb485c8bf681fb12dc25a83f71ea6006c26a8f20801b))) (q (q (ReplayFast.packedGroup 6 0x3e6481947098e12156a8a1d13911960c1445851418c46156a89fc6050c1e16f289ec6230ab61c4478f513b863a0c1c4cf5139863a0c1c4ce4447a04e111c4424185842a061289bc193033e035274bc3b507563a5a89ac6131206037c144513386860dea870c1b1035a2072525ca4b06120c844654a4b948e0c1c47f4903a24e0932467c44521c107a60f483090642233a0f4c903060e292a029c05303d13b7e76f82eea2630d7c22150e1a1c23cda2ffc4870bfd2ace1eb8ab28a6f146429b512fa24e00a2888c0ef07f518fe11c911105f901c631f8070a25b2a342268a7ea25708f42ba50d58c16183c86a4f21829a3c8417e5129847a0a0a893c61301ce421a892c45d02212b4e46c8a2b062a29ba47ec8fd15a5448e213837ca24313f41ba511f86be115a88ec0bb1de929ae3108a6aa2370f544794e71806239c288ccb871e6d29c627e836c945b096c72448db94e2236c18a8a2ca22f39b46a982631c7d438687290e0a22b21a40d488d8a22729ac52f83d514b1268618d89a0a2230664155510f87ca40c2886c12521c60aba086c2c50219442e16b8170a2130b5c88450fba1f6197a76fcedf206d442622690f682e30c7407b848b02e1441e02b8126821b186408650e7889a439a086c1a9089a03dc2bd810ca20b2254881c0f712413eae0d48faa9df3172477c4ecf84823b3a880d08306f143fe1f98574a1fb42c425350fb828a190287cc0f5063205c22ffc4b308ce17342ff4171835205c419b50f781ee06c419084950e3a05c635586af0cc619ac0b8410d822e164408648a785922822180c301114a0c1c4be430186320c0c45342438c16183c1218301055d437e4ea90df138d0c060cc8300a1eb146429c50f3829a43c611c82fc8dd7071c0e582a882e305c409c45ff8dd617fa877c5190a7543b601886470d8127e62a989f8a1d7090417e45b38c3215ec2d950e98c26037c08547bb85921eea08dc11b0d5522a619388a88f7706c43dd50e781f215fc08647bb81ea0c643dd50e5868e0d0c21d50e383960d1c2b984e28ec71d843b184e29ff308f4155411b8b26046c305860f0dc21a6c7fc480f84ea37a2058c0b1106a20fc07d880ea1c3048c2204ff988463fe41f282330ae9437e2268840a1bb053c1fd469d814a1a7286dc3090b9615ec2f5496d8afe15f44b650d99e92120a86ac4830332110a44fc0f9113d434e2be857b1241434619088b09f3b12847ce410d821a16ca867c09f1155431e11c8f12a18b049415740b1a18a02c445250c581ea03dc4c246c985be16f21d9c6c907651b7636e813ca18308e47a650bf84723d340cc82aea1773c1c56344258b1e109285ccf8506f942a601f8350a143037c093509b8b220b142da508781d60692840c15902a20fea83ec0310d8201343235077824a0ab2837c663027541a601f81d4967700fc59d43b389f60eca7f6cfed13a9193e0d683210e39062680e83fa830b00dc0c2905c815b00dc05681858c9e074a0b9c14502e6400209fc0f5026904ee09f8185027505c60c48170a0bf01942ab8b5aa0b7120c254505780c207ba825c05708853efe0308fbea08b012c31a502989f22ddc341850ca043004400c807ca01b016402b82ae9ffb0b244854fed8896273a364c6850d9239da7dfc29903dd3eee34d902c9f1b10ac0d24f7781c609227a9d01d07f902c607c88ae815b02c400180ac9e4309ec0bc4635806618d2742ce851e0518d603786351e291c2638d87089e3b1af45d249a18afa0b2c736430f861e0c6c18189a0861f265418789aa9e37242c48b830912113c5e4df899906122692572c03300962ddc572806e9dff06d40bc4ee7807a1074771c56510a11bfe02d8370800f13e428686ff0e0a1a4c35e80070699307e2b280d9046d305e856834c981f25241948898980f036434a4893922e224c190890a84fb102c13e4bfd8ad241f25fbc44b20412fb62739076975b02145d64ba3807a2e8a5f4c4e9140528762238a1c903313c440c4be189d62fa2448c03911212f6e01c90be88cf051c2334bd189e22f425ecc31d1e491b0601886c08e1b12747bb41bd837a1c325c6c4b51dc50e261c48b8c97a300fc1a64bcb829a0c025d2c4e91e292e5623483a4971f06d47f64b8980b60ddc7a14b878b4a3ff2147c591051d2e16646840719092e0e307860b0aea151a5c0c06306dd2dfe0cc819302f52df624f83fa96b713f41b84b1b80be0692584c27b02f92bae7e4824a95c312e405d81a4958f06c409c4867838e0d0c2828f0c9023204456389e701ea219a563c0fb01ee2122408c811117203e446b4aa786060c1c45f4a1d911e112456349f98a9e138a238c09508e20e9240cc03f1031222631285ba8ecb06d478d475f836e0d0234ec1ad1f7d1a5e5fe8659173d1a562b28234898f036c06c8ba488430afc56c438988422e3c01d869509d20d3c35d8707098e2e1c1c48b890ac62e0c13a8b80872711848548392898f00ec1c48b890ace068425b8611096a12e41a383e51e2e0abc7a983f721a2136401082b1074e2e141e08aa7143a164c08d869d08450e261c48421857e2c221c4c69509d20e242b384b700760d3c35d8707098e2e1c2108a7a898f12dc25a84c68d2b00f459a44c7868e3c5c5be9057171d0e262b3844506a60de20f0c3d512c900ee0f0803b09d607340de80f30802) (ReplayFast.packedGroup 6 0x34c068837700ea01cc1128221229e321413d811b09463bfc877814b099e44ba08dcc85224e09ec22282b10bc6093c309900b05ce16a422883f9024e069408d90b102aa129c89783a90ea6161c1f488f50eb60c743bb43e99a7634ac8ac894303ea161410c8ec107d21d72695c407083a34ac0fa8d7a8b0f37342c3858d0ac6359208dc3f90a32178c4818561099a14ec1d4849d0236446c2c351659a5645668b88d329a57101c20e8d2a8b0b13c45e886bf0d761a0438386a30b0a08644a145879b9a45642c387170d7a13b41a451599b9a199e203841d1ac9046e87088a122ca199c199892d023625ba805c2dd047a45626e6ceab1c2a07d46ea4c858c26183c14480df231a43a422882dd02ea402a4a1ccdd199a07d4690458d89da00f420e8f8b0b1925062038dcc83c325d40f0895c924f1594642488f85aa223a0e8c55d03a1199e4938969104a24c44a08667128545b6618916d02da08048bd516da2de311413e81671a6207cc69e48b3916645b410081f31c3d463e50a82c110d14566173860f231a463c22b91592221464e49c895705ae209a8c8c2391ee9463e173902308ad463617390c508ad462e275804d0c8d450e61981f91849444e16982bb10ad24ae414893b057a24aa82ccc9f18ca07d462b41d1a2862e1430781d120b222243058f99230e089411082ff2226254c88a9189990637f40fd8e6aa287183c82c88892286461e0da917f817203528a1c22922fd446e8a1911aa2ff0744305860f226e3e64112822105fe0b9c157827912a644548b75139928a228418e8912a22744dc89c505983a24164836d13f08b9416682c82e103a2117282cc0b901aa06d40d3860b04423e6417f82b103a244548a78a4f10e6121419986af11ca28dc53f866b01ee3de27bec08d20b107460e883829d0310444284ccf8432084c6674e339a12373c10a8e3297fb0bb45fe4da78426309a6cfcda7080e367a701c3b11b95319e20b8403193922ce6338c5903ea328213ecccb03e6336a0e8c225226e1464063860f03a20ab45c288b30aae3d1c2798045001e00ac13e853a990b105c428427d8752178c12786050c1e16f41be87212242109c7018c8b187e320c6158c8d190a139c13e4e039efa41b470181fb1d1e357467f91131d01380e6688e0b1c0634d4889c4ed04f941b67358ae51bf93df64b4917f22e613a46ae4b8583723d2a459c60f044a44dc0e882ad1f32093c063860b04420bfc145828301c609342b986050c1e16f4625872112d2244c5c288b31b8a2b946c548b3916630ac10a8c6e9167444c8b18cd1042a37c20e8c225226e146430781d1038a3d1c7be84f304f2453c009853b055e1274114860b0c1e26b42ba83f708a20b9a0e8c2251f32031c30588b305ba11442ab80b90442035417f81b506fa448400d81d1001e042a0e8c24f05120fe40e88c4312d245bc4e38645a30e308c0f3c217189907461fc8c370a320df4890804900360934266853b0752079c8b7906d138e37d40e8821722f5079e4b4806f1a76191434981e7097618d28c3d185042a317a8c2cc2503ea30ca8bdcccb03f632ea8b6cdeb03f63652889c4eb09de348410a8e3c83a337d40e891630402085466d506d9a7607cc8b648b398ee08947cc9137018e182c30780b90452088406a82ff036a0b9c15781cb04f608f44594c7786860df2459cc370aae093c4d684e50a6a22cc1be427d82ce09f2459c457084e31dc459906d22f531de489916f18ee444a836c8b322ca41b2459c8b322dd3f6635184f1007e3f628c1c3ff1bc531a663482e6a30313b46f7495f9052257c16b893aa2ff25a431a804b1a75355e6af84071aad45f63518fb117a13b8e0198ee2a28f0a2c8a38282a2f30a2c634c2930511312e8be8c6918b6312c0fc8c5098d345e40ff81f118d145e68bc8c8aa2fb45f410181f703fa365a8bed17d1b1607ec6e2517d840207cc704517b988625a28bcc1f518c145de27c81f51f8545d6019885095cb07ec5725173883a10247414c7d8ac6159463e4c43a2e6310c2038c48a2e710742048c9ca2e310246f1516383e6458a89cc2ad0e4131de89c88b098bf31dc0fa8c5ea2df45bc64b8c5303ea318a8b7d16f1ba607ec6c6516f83e60804709516d9a7607ec6f7841d1a6141b68b68d291b1a41b46ea516d83aa191c33f804b0d7a34ec1a7506d809641b28b5c283055e0b9a8b4c10b0511459e543844910e545964a288a1060e24d2763ce051d0e07ec64349559d8e29da4a6c955129a0f544a54df59bea07ec1008d869beb36940f98df4a2c7012c3235027a04e2b02323c0310c8e0752897c1cb225d458601e841d10a1457e2b991109bbb0f046ee511ba2c623627c6c6130c1e1154253915f1f1a435288ad16111a6268c1888a24a1c3438488a48b3a22622cc18e911b11e1458e5158311135145868b0831d060e265a8b0c8ab060a23128afc19908aa129c2368442946b05140a18a34a2bb2a8c43e844d1531456e183831d13311b8e3098efb024a1b8a8acc613024a1b8c81151578622289a8aac613227740741fb48b3a27622cc18288cc9d8f3b1c545515383621d020c4c61303114546085828aa29f182c30285f2a29b13ac0c2512da25a21ca8a5c6230675409e8138884967713c459d5149a292115a836c41d20d9452686a84a6a28f038c08551458946)) (q (ReplayFast.packedGroup 6 0x1ae6272803f16f20d3435a86bf1de23bcc340835715221ae437b8a7495232c7425984af071e023453acb15161609cc10e8e0303ea2c1a387c4e5007e2de41db834d0d6a1afc7788ef30d020d5c5d9849b177e1ae61dd84b3095e12c45e18bbb08d229d4548835f1539126e25984af2365033e35980cf093519565908aff1632410c592449b89ca2be424d8c15076a105c5a980cd1659126e272803316f23014266849b1e1e2d3c20e818c893712cc257846917ea0eac78a86b51de60e3c0438b2c819f033c359418d895e2af2067cb75166246a435c8b7517a21ad477886bf0d0201a425984b1019e2d3c0c6804900b606f61ac8be2831b139401f8b79180a01045e886bb0de61ad477984af17a6305420b849b02ba41ea067c5fd030e06342fa81bd0ab61c3c32a80cf04322f3a5e9c4d1099e133425984af00820394787802908d2020c1c78bf496f3101c5bc4b7589e62dd25bcc34f1dfa0fb625784b10ac60fb25a9c4b30bcf0f7c2f3834896630edc5964afba1d2042a373c0c700fd1ace8d386b286af12cc25883568d6746945a984b309622bec60884130d661aec35b86e70da6113c1ee83df183a14245fd8b7917a62fa257dd1a516a600f48d78b3109661ad435f86b71de21a0436983df183a12cc2588bfb16f2306457d837717cd30668d28b5317a62f825fdd0bd20d62bea5e9c27117a52cc68d28b53007a12bc5fd8c1908320d2c35d86f3093605a45984a7b884e29ea5fdd1b10d6a3bcc53b84b3095e0eec8d68bfaa367021c1c751b1a34a2d4c01e91af869a13a460e4be786ae2f9a8d6c38f010e2cc28d5c0e500510d76778835ca35312cc8d151a596822de48d28afb0966469c5e886b70da641ac1ef51a5a34a469e1db8b30a34b01045a08b7909662f4435a86b71de21b4c1ef80c700ee12cc258804900b60d645f351a397a246862f383de8d7312cc35c506b819a2cc2037c02d00dd400e27c804b0d6a41ac3499002a33f0f644fd5055a0aa29da8cec59b0c29425604b9094a33301948cc519b8b3216f2867c0a1219d4666282837090ef1fcc03688768883168422050a59f92091a409c89b00da204a499c93300da21726f0c56f0ad61852697c59d0c2a15bc221494b882e21be2038de08fcf105c20e8d2e8d732f442f383dc8d2b21bc3f3806d12950f8e1f185e78daa1ae21f7c56501ba1a5485283ee8b93172424485e6a32f04140838f80a32b06cc182833881e30bf407885df0bb20fd25dacbb5034946362cb859509c545c631682e10ebd39f673e84071d11109608c844b08493c1e783914aa2d718242288888a2b70d7c808515980460e928a8c1b501a944d61db8184a1071664220465b89da1bbc2b2865aa0ef041c0c04fbd8a3a0e9a4bdc5010c2925b64b6897a9d83100c20b8ec092f728244b5858112f53b6e0e3822693bb3ef4157405f80be0dba4cdc48907ce3afa4bec97d07990c0e76d89dd130a0c0c4cd49dd862e0c144ee4edb934e3b6c4f3504b8992134c29c407b80f6015402d83d092fb0dcc02f8686811325f4044898a95a706ac194809d02e5225e1848896926322644a483151261240618489009497292c5694ff9883a3f627f6ca8f149e0c844724a6b8c3e29aa7cec59f1ff12f860188be09d9f176476748cf8ba63e720e8c5a520ed062602d904a82373fb408d818903a22e14112913f217a183c467872120ee3cdc5808952919f44fc81390210aae155437f90bd0c1e254c84188cf224f3a1c6e081f51c09420e020828aa0db14245454fed8312046c8364b01960207fc0fc8d929603379c0f88e1c94b70b4c16a888692bf3fb4420487f92be2c0443f8a5a96030b5416c886492071ad47148b011be106262ae811b227e074485e851900ea046c305860503120a0c2f9828b01c6240c29d84a322a1240e08d828b0506038c0e8807500e6182c30784c9099a133c11283790aae1ccc83b90828313074485e811b0c16181430780d101a6089411082830be60a2c22b818920ee128c7e68903099a43ba888c1f903fe3652886ce0b03ea371a703ce071d1607d46e1487f85a621fa874c013003601f208dc55d023526961ea8788915b26948ad88aca0e3443477d5027802a007403e46e383ea161a0b8ce0f1c06373a08dc557204e05c4114811a82e3128c8a7411b8dc6409c307811b111207445ad82e7170e3cdc158914f093a05c25adc05b16b5409e371855712a91b8e11486e2943b287481346e383a242f4371505386be2e1a7c6c92908260ffc6be46e3a29e089408d860f11120b9c05c85570aaa183c44481d101a60de48418efb024a1b8c8b5823d22213c866e98e379a1a085471b4e0f9d46383c0fa8dce8c273cec1de411b83a242f408d4189808243a208dc11b0452182c30285f3088a0ac40c4849d094605c65458873149e188c4728a7f136205c4544418983a2046c8108557212e182c30285f30aaa1bfc05c85190c26183c29d84cd099e13440698f8d1e42128422e845503120b742218903226a06647f48288a01704f4674cf07066512362468abc823708a408d4ce199c2367c10b8cc5080e3332670c219042633842038ce89c0713c401f90708ccf199c7b44c858756330a52bca57063a23b23bbccbb042e361a3aec2190426333c0fa8ce68b0f3b042048d848b0b380c66043e9807e414a08dc1d1217a) (ReplayFast.packedGroup 6 0xd7c0c690d507e627e21acc4b1157506f60008003165a0eb45fa418d879a1a1c21383690336120c0c5c5d70bb6138a035c54b0d0d0006035800100061acc60a83b5082e2a62035c06b072a000400186b3026f30542598417155101e605d83d080d7000400186b3095e2af420b8c148003000c359806b00f211a409b84b309622f8c60284ed080e2de41f680010d8e0d6209bc37715f2301401984ed16f101ae035811389622a1a03cc07900d70e3428e8499089e02541d283a90d6613b400184b3095e12c4445811300d23c547cc8a890d6a20045568ef100d606f2089c4af071a222c24c844f0332111400186b3030e062c2fa818d01da2af41fd841d026e199438f851508a22b2c2bf8113213628141588f9d144514562578a8889330e341a280cf0d6612cc25784ad032606543cc8ab10932126c1e8842d155a0da455e841d080e2d1c0bb8514822717ec0c3818b0bea044a28ac4a91e46117224dc60f0792110a24cc38d096612bc5588195084e0f442a58ac907762a7c25383db036a2002227c38d031a457c215851d090a111400186b3095e12b40c3818b034a02445ca8abd083a2a24228888b159615ec56684a31e9a23e4521844f02720ac41628f131445113e2fd84af0bea198433286690e3e3de42da8a6905623d2a0c6c38d00061acc1ab818c871b1acc001846906ae0e3435980cf000614742278345095a1e3c54e438d8d66000c2278b310719113e23484b3072a0d5c554438d89662a4a1abc407180901e625784b11589000e227838d07521acc27384b3095e01e41de849b0a2a12641ab86c51de21b3c35a834d000600e41c78b1c8a2b1acc27383a9080e15ac20e844509660d4c21385150ab20f7436986b7069a3c5401c8ad68a2b1acc27383a9080e15ac20e80cf0a92145457f865501ca13641fb849d0a711526359841d019e15245a1853901ca12741fb456b964214545f5449b871a01e422783a90d66139c25883490d6a3bc436b835707da126424d86e51641126e1a486b70da61ad477984b10a2a126c5f5837714f5126658c851517ad01e6227838d07521acc27380cf096612bc28e83bb00f20d2435a86bb0d6e3bc437986d306ae0f742ac856b09322f7a2b5c6b309ce0ea41a486b50dae0fb435b86d307761b342b586cb18011b361d484b30d66139c1a486b70da60f742ac86bb0de6147406784af09331b3424c46cb86ee12bc2588427216a0e5455c407987760ea427384b3082e10745948b4b00720d3435a86b71de21b4c1ab856b07be2f7c020805b018e01e2227c38d07521acc22783bb0daa1b4420b8c0a889f0ea4273844f0d951b561c683a90d66139c36a8b2506922d4c35f80cd0d022bc485e8a748dab0e341d486b30da3139c22746cd8bc614e2365cb250a2a2fba2b5cb290ad62bd224dc56b09362bb22b5c4b30ad51b0e1af8aba8d730f7c36a86c48ad703341ef45158072126c365834c871b1acc27380cf071a0edc1da83ab0a291526208841d080e2ce228ac4ad163a2ca428e853b0a7e189c2f185ef162a152428a856b0adb157430a456b8ac215ac2b68b21161e101c12e83ed0b161b6c38b45498c4e12b425885490c2a14042d086b907a202445ca8b21080e2aea35cc4b309622aba28ac3451ec2138c5858023038a072c5ca8b03161e2c8401f821317f90e3606786b3096612c44de8b070da20f7c1ee80c70ab214ec877851509b2147435c838d013a23844758fe711dd1ae625788cf153d0e36273844f096612bc58e838d0d9a3bcc36186b506ae3c0c35c83488da3139c22786d10da63bc435b8357069a3c5478183490072101c56bcb210caa2c6456b84d5164a0ddc8284b3989b214745f58bd717de410c5a14b078d66139c22780cf096612bc29f853d0a2a136428e855907ba1b443698ef11de61adc1ab838d1e060d245eb8bef1686101c8218bea955b12cc25784b1158a0d7c5584a9d8a7614fc2a586270ba618542ce9098952318ac4a5c5990b751bde00d810a8987156411843e9895e127c54443e5802201da067c6b3019e0fa41f283b7076a2ca21f2c4f309ca12cc257894b0d6a1adc7788ef30da60d5c1ee83e5070a126c1c7838d0006020c04684c30dee2c642728b79089e2c9459084cd0996410c21383f51eae08445cc8b39082e09dc701850910a11bde25984e509e6252c35a8ef106ae113c26584af09622db45b086f716b2109c1088f57079e2ab24a5cbd10692105c5b843e589e612bc1f28b6117be2f4420b86bb0de612642f28bba87cb139422784f315222a7459283e50dee00fc5bc8b208def252c5b483ed1dfa0d221f2c3e509ca113c27984cd0dee3c5435f86811606195413b8be0953b12bc5b28bf117a2105c35d86f3093217945df4a9189ca113c27984b3096200e45bc834d0d7e1adc34086d307be033453a8a910dee109c5f883bd082e2a5a548cb6917662f0a53acb6d17662f2237bc427099a132425883f51e92006c1ba8373072a0ddc54b841715e90fa606786b3099a13941f486f7076e00e42278b79069a1ad47788ef306ae126c2798b6916c22d945b684690e1f109c1fa46f787d21bda372c4271575113e25884110b560d24372844e8def13cc58146b9880e19521f4c0cf0d661c3c35c83ab07522c74272803f16f213345908b1508d209cc787909515fe2c2c109841d07d1)))) (q (q (q (ReplayFast.packedGroup 6 0x41a2346c59b055107b6349805281bb037417682370d1a07b25f3c63b06912f8e0a682f897bf09cc1388d8097b7390c1308e8897af0d0c1bc472b84720aa415386090e5513ee899877e80a713ec0294bd39b02102475d4025979a00945e7c4a30cc92f3624e8b6497870d0c1a2911c831b0d141a3818c977f11147c64bbb86860d145a14b7596ea08a43bd49eb93d627825d9c29b03dd2e9e63d826118a509f613e917a82df06ac3c587750e861e4425980b3065a050c5cd8fa702dd2e6e1a18347022e04645ccc76d20461e5a5cac19106812dd65ba877a97171e8430f879e96f306dc7a54b7584562d3c1a1801f16e70df481e4b719da6089a5b6cc2d1b4e308a5b4cded1b6a095c6e14b65868a0d1c84f4b6187ae1e2a5acc06d18612d4e3a784950f212d3e2ab8343068a0f325a6ceb9080e3b0a5a5c14f1ff52d1e1a183450a8615141e987869687152c1e6478d818a3bd22b5c2390ad51dae3b590230f192ce61398db288c3358c6b484611ac92cde0a4810502f92cc62b783f4965b114454849a19216245c48a89a112092cae24a88f0965306040ad4b25964a09cc4f04b25964a34cc12e8d24964b096c13a8db8964318542398a22963b17c42f7861496330eec3434b15862a3b7a587c23905d12c2e28085a5209d2c1e04a83a695f311ac2f045198a32146c30a4a4985a2246a480c4f115f1236e1b285a520e1233630085748e6f1cdc69646dd91b61b74466832114911b7618389008b27164c08c86dd1f512c0e53a80ef1df52bfe30786050b852be601f9039069d2bde6f385ad1bd11b9631686e495eb3f94578c413082235b205ec0bd012a06922fdc5fb1a2a101c68e4aed8a0216641ba4ad7876e00e41a64acb9f16162a562c599087d297e1eb8a5e95730f5c4b24ab58a7e1474361400789d2001a558c3b719fd2abe1db8cbe955b00e454ec4e909f2305a501cdc50b56371a326c4f1140512f601c8085015619343298eed0d7e082c25e834c884b112c08c86dd084929ee2a5912094f324343e4806d107929d62d290c494d30d7c03c4a3ba19e1f22511cde107f50fc636b83f093d7098413982771a9d27864f0825f04e2394a4f0cd6d04b235424b6c24f12d9108e887842282e7123c0b949bf840241f24c5c9e113d60c144c54999882e2f6a057cb37015d23be25b8fca919f0b6c0f7488b9f92093240bc43906e913be27790a28efb01048d547378e6e106c2078de88e6f37b420a8de48e57066417e47298b3e0ab4157823d05d109f6100827c8e471764875471f8c5a06e41a0470d8c5a1d7a379c14f094205fa372c2df0b36170a36dc46b07e91b668b98d568dab434c49246d1a2be408a366c27b05d104ee09d81b11fc11b2e66a840719b91b1e85081a48d870edc1d58cf68d670edc334c039069a02a67f880a88ccb3ef41de46618cc226fc18489988cc30c7c1828a3a8cab439421f81a501ca02da2fec4e9230117ee1ff84111a3117d674883c11d2917a60e48eda8aff0474843856b8b360aaa28acfd502f112b601a8167015d10f606f8fde870f06c40d987ae82f70d247b18bec81370e1c5b9809b217a2bda04dcb2b019a065c03481a301aa06745de817b166a00bc28a843d001a12dc25c856b09d22e9431a86b50d7e07ec3298b8b095a3e141be87370f6a026c319456b876e2caa227c1c1010a18ca220c3d913810e1e2278441070d0f9600c83e4895b02ac82e8087173619645f94387965600dc22784f103a619fc35e84ad11220e1c5f944ad9836107420384ad16990e1e1c383508aab03340c245499fe63c5228ac4b70972012c0268816895b435c601444f979a0864595443d81b6036421e4441801a07d460d8441007609dc7ec4441857e2caa21ecba72196300a1f9c4eb04021b047e0908487db122439443e989163fda1e5d0fb02710f262aa861482a7055c0a9435988ba115c1af8358873b0f341e5868686b30d641e8439b82b2177c17e43578bd21cac3588338830f29dc3f683db1515047e23583bc8227064c0bc40cf8f860f6c4ba40038aa60da41e840018002000c359811f030e044c25886c3019e061c00084b10735033e0c3844f0002033c258834706ae061c08984b10d850d5e55d83f30f1e0d5a1cdc43d1575054e0a98028830f1acc001800109662aa408fc4111819044e2598a79089e000400180cf0d6617f42568187023e0d1c08983f30efa29fc4fc835708660da40c584e307361a1c0cd80bb090218543f6839d15160f6c53b83e90e1a2a3c2bd8a8d0c5a293c7f6913c873b12b4391862b151e15ec546435793f20f341e8839b033e1104271411f8962047c00186b306ae2aea08fc44f000210f408f860f0c160f2481a843e823f113c28a819f0d0e0e7408f8001087a0dac1a180030d6630141ab83ed0db21aec359877d09da0d3c01580288a2b000421e83690686113c067843f0c1216741e5868707361df427143cb83360f2c241443d887a10ec0cf860f07a10cde7da833689334564271444f895e2a2425784b315622ab480841378a3a0e92000c4b3095e000409b83cf15610e361e68ef50c1e0d660cf8442826f04dc00083ce831b174c2414137896612c455786b3031a04dc55b857b156a114453c41bd82b23eb209bc4b30d66000c09b849d037a2a4a0c6c0cf00020d6453f84b3095e2aa43c78abd0f22) (ReplayFast.packedGroup 6 0x743c0879d0aa2269200ec01d0f3a1cec2a883d90f11007626884dd0a72007405c85e90c16181424e85f2804745043888334803b08a43bc80b90bd2182c11485770af2008c2a8801d090a19922d9ce0503ea3a1a2bcc1cb03922f2a00ec2290aee00743cc87730b9a15e43d191531f7115e62a88023179d007600e8761060a1dca2bbc5770ef215e43a6879d035a02e42f48f250d5e19ac3cc8fb70f46046c3b38f2b0f1d15e63cc874d09161e3a2bbc01d0aee1d5c3a583110edd15de2bb8747060e1d522bbc305063a1d2200ec1cb03920be417d819b0c1617a200ac01d002a01da2b4c27d230a308a2a8c0c50aae17a227dcea91ba2098472744df8c3640da26dc551044d135e1e385c10b360b8a267c6090c062e5417e44b39f060a22258c4271f3512be0fd82011b25119e345834c88c72a3c472848f15110fb630786050b750f4e2cb850681ff00f406d80ff069d0f2e4948bbf17a50d1e0fd8d3a851f31f464085691939051e24584951599009e013831b063223da013ca01064222f2012cf9902f1007e2218454802f1d0c147801f028e00943b483cb002e0b8416e877b0eda06c478383d2802f0f2c0128791051e1da43a1801f028e2f5c0138017068e1b648b9810b22e21dec311813a87cf06c47838ac687970f2c3bf434589da0d3a147c74317fa093c0138017021e1e4407c8345051e0f043204345868a0d1c6b984071ae9007e3cf877f045a007a1e9c14717ae3f4a1e5c06918ed0f1e31585ba878b01b462143438b3642ba00fc343003e0df20a3c1470e850f0e31285bc828f0f0c0a3877a87870cc45ba422f83260d020a3c2d30ea505162cd82ac816735e42038f6c804b2dd41e2873d01661d0c0d78147045e1e0c5e6879b004a1dd42ea8b9b0f421e54602879117ae188416b90e70ed20f0c3a790f30eda051480343c3895e0f0a1e2c147045e1e0c5e6879b0e8600943ba87910f422f5c26f84cf09b6135c7a0874f16ea18848858762878703dc1e5438d8af215dc74241478f22051c1c683c6828f0e340138017068e0f0c1e28403028d0f160138017068e3afc20c810b1af90f0e0138017068e105c203841d021635e21c6c22f07a60f9c2338b4b078a1e841a18345068e30143cd848913363afc3cb83c307190f9e1a283bd0f090f4e3d083ed078a2f5c1a18345068e0f4c75d8eaf0782115c1c6c38d0f150f4e1f383c50f420f4c1a183c117ca1e6c1e1c3c308c61e9400086190b921c943ca86f887cf08bc0128345068e12c21e9c79b07ce1e2c1a18345068e0e343cb43c7804a0d141a38c0309510f161178025068a0d1c1e984671d66100c1e383c50963127c0de8770878b0d1423383431d5a2fe45eb8eb500021e841a18345068e115c1c687a50c321e543cd878b078a3be42e444678f420fb62bd87a487a7009c00b8345068e0f4c203841d021635ca1e9c027002e0d141a38eb30812042c6ba422f845e2eec11683d2878f0d141a38eb1080e3ada117c3a90bfd063673c8cfc82df101c74e41418c1217ca012c141004a0ea426784db0a7d051e0858f6c8283051c0a0874e828f05bc0c68b4b0f221e6c2448146831b1e0c3c88485093e051e0b787a1031a172c19687950f361db42578147045e3e541e3879f17761e2c1e186190b960cb45eb86fb0df21c6c39285b321b60ac460843c78f2a18645eb8c010df61c6c2d982c50e8508be2bd86190b96137c26784db09ae1ba439285eb06261d8a0c6c79106860d1c81184b10f4205bc30c85cb065a0d142bd87970f2a1e6c1f683e70d4a3acc75786fd078e30043c58bbb0f3d05be01287a4828300943d2815d16a6050439f814108ce0c543d086190b96050c196875b169e2dd43c3864f17da12cc35387390df202e45a3822d0f25050618a87a102ba009c00b83470af6042c7b440258f4200945e6818d02822d94242816f09f608bc2ffc4cf09b614ea117c4df099e136c26b822f0ef618841838fdb0f0602943b144fb804a0d1c5c6874e82df00941a38b8d0e9e00945e6816f0f050f4e5b0873c82df0d1c0128b8d16ca12140c6819b179a0bac1a18345003e13ec8a483d30e7a027c0b7458f8362452a233c7a106860d1c2c74025804a1e6a1f4cccf0eed00961f480250f0617fc3d086210f22121c26f84cf09b6135c5dd878b08ce1bc43588763232a2fea2ffc7830ef6305460643e98a6600963cf85ff0f362e2c19687a106860d1c25785cd0f2a1e4460086fd0d4a2d3c012876d20461e5c1f383e8804b12bc5c58c010f421e5437c865f0f222f5c0128743058a045c7d543e987d20096012874e8b1f163c2c8876a8bff17fc3c1879f07b61cf22ffc78317861e2c5c586990f360cb43d087950bfe1e4234cc5450f3d19061a184071ae10a3e1a18345068e35cc1e08d6e84671b5c82041458e7a02cc2578c050d3219040a2828f028e08cc8048774828b1d3c602873d028a02cc3204c19859a0b645044c1597762d82608c77b173318bc3af479586860d1c2c78591173112c625884af0f29193e16b864e816702cc5fe4c0d845e1cf2605c41107fe3a0a06ec56901b930161958b74980706f43ba4c018a8a2ff65a7878a97af11145eb877e97f708b439e4bf587623a625f9c3ff1d3d2fc66e38e31042a3402448c4f111212fbe72b83b119e12fb604e8fda97d7067430a4be989e2)) (q (ReplayFast.packedGroup 6 0x345754401801a37821f5c00d23390f7e00685c487bb00348494389801a3f221bdc00d202d0d6e006901c86ab00343a142bf801a3f3a12dc00d194d070e0068f508383003439841a5801a1cfa0cbc00d0bb9037e0068ef681af003406f409b801a1852043c00d034900ee0068de11ea5003659a860d013619cc06b8197217a00ec01e800d03860d5435a8ef101ae07045d88b6316222dbc5bd803d001a070c1aa86bb0e0e021c3ca90aa838300f400681c306aa1adc36981c1010e159c1e08b7b0f2a458428483dc807700f400681c306aa1adc36986bf0d021ad477884010382021c0fa86a30ace00ec1e0835b00161e64262809d07bd065e00681c1032e2d9c0fa800d0076070c0438819098a08645e041c3876e0eac58f860d0ce6026a0e0c03d038200342748ad7219a0d3a0e0c1c30382065c5bd41c383821adc31b84b7001a100479c85a90b56115c06b90bd16dd07060438be90cfe1af42788ad7219a19320d1d0191545068682381d6832f42f406b40ff8ac61de206bc0d7032e2c1456f808701fe16a415f8b7b0f2a10748ba40ff9eb203fa0cbc1a1006203fc043800d080208040cb8f588343108456c80870342068c35f86810d46086457441a38c1a026c448867315dd068620e8afc832f16a47e140ff81fe065c57980d716de021c278837b06a62cbc8b180cd164d067633d863720e5065e06b8b6f15e6003404384b908021e1c1008be109d6191c33d80c70c6e40ec28640ff8f42181c30885ba81fb13b436b40d781ae12dc07f8197177a115c50e8b490f26304c579802f001a139c1f582031e8a221c5ee840b01fa2ffa0cbc0d70c0e18442de40ff81ae181c25b8611175e035c0d181a10c0e12dc0cb819d0c2216fc50e8bb481af2ef459a860d013613143ce8197033a05e427984b9096a1ce40068b5509520ea41aa81db03ba1ad435f82791e9a004432e80d7172e2d1407f878715d22bf457181670ddd03fe319844f03862e42043c08701fe2dec5ea8271057e2cca07fc0ff010e2d7c13b87a281ff021c1398275102d021e12d8389010e432c5d54087810e0e2407f8b35006a18f40068bbd18122e7c57e8f6b01b6070404287871e321c9a31ec24f100503fe1c48b32810f18f41c48bbd032e06740bc800d166a081c12786971666021c4018afc810f059c5de8787006a021c60480db1ed613a41d887270d6a1afc07f86330ca62cfc3a2463d97aa0e2659a8275162e12d425b8bbd1252430c59a8275178a036c2b1800d09ce1004127803507122e4c0e080850cb219d431e878712f51966306809b096a12e428b873917810e2625a84b7177a24a48618b3504ea19645e08087006a2f1400684e7049e2e8c1c4897b90062ba21c4c00d0f0e1ad425a84b7177a24a48618b3504ea2f1406d8633037e08741c4492984b62e8413a8b3c8f4b0084108425b8f4a096c59a4817857e2c123d2c7a304c62f523d1c2bf162d1e8625b8a1c8f3f3e1c0f746d784c6386a1c9cef30dae0e4a3cec03d00662b723cdc2b714291e4e0d181a1032e06743c94109808204223ccc03d0206328c1a54797819a15223cac5630aca2dac8658b5c8cb7098c32d41019e0600f40804793976a2bcc0968b488f232fa42788fb121511dfe3bf8aa88f171ac45d2460d8c0e183424285f30f161e4c3c88ac28f2712d40a38793091223fa3c9c4b5028e23e23c8c78b11ea12d45dc44c789da3e4485440d7896e12d406b83f7098d1e3e0088021021d1e2e2428b128f131364266853a8f0f012c02685668c7f15d4271457787f6173c2f944cf85aa142401143e987d215da117c2db099e18fc1558601045d15b62af856c8f0b14ac29884e28f0712d408d86250ba618543c0c52d0a6a1d523bfc3d9157d1df64178977089a25a23bdc62f1bc11de6278803f080e2b2a3bbd0b104991dd665f8d0104c233aa3b9c2771a991dc653a83748edf271c4208449139d1db624f839907791dae0318b1a8ed3123c569476782b2177c81883f905f9173687982390e7617323b1cdd504c636aa3b0c6291efd030e06180288eb70f3c8cc451387b21f0a288c0f90592112408c90bb066512ee28984bb0a2113f627e897a802f005c3be4499802e12620c5c0170315054e00b81528a2b005c28a4757802e3f523aac01723191d4e00b91968ea3005c7d7474f802e44ba3a6c01713f11d2e00b8b828e93005c5c740b7802e02da11dc01704751d1e00b89ac8e87005c7f4472d802e1cb23a0c0171f11151e00b85468e67005c399473f802e3c8a39ec0171e191cee00b8ee48247005c0914029802e00a2271c01709c50e2e1c58a088e730eec85b444b8232112c37d4725872a1722388cd5d03ea349a37ecdf518be313237dc1b120151be653a82e68de311fc33246e980720d2a36dc2151be207d471746cf99a207d467f44df8626137a05dc0bb16311ac60fb90028ad70b742b546998a02205a32fc56f0db513be01b84ee8c9f13b44cc45fd89e217f2320c595111118e600b80151f01188601f86388bff0b2487c45eb840243b2246c493091917a6100918a8b9b182415745c981761a1a2bccdd1042a342a2bbcd8d1be6085466945518d9e3df226ec0790cc913460db8fd0866b2c04893401d94ea115a00ac751003a08b439d81c7039200543b081c50e8201b4322916e802b00741168014803b) (ReplayFast.packedGroup 6 0x15fa435cdfd1b7639ac27c81f510d522e618888b8918f0c1418e88c68c8b08e417c427da2de19146fa821704f92fb61448be987f20f2a5f3c1b11f712f9617a80eb04992f86182831d116d2f766798dbb042a389a5ebc09b162e115a5eac52f0a5226b22bcc5791c692f4e22b8378979f177c86c4bcd9d2e122c58e8a989797055c0aa85e0978b1cec014808701d60aba07fcd0f1a0e03fc6604bc39c662f0c6718213198d2f0e10b82191b412f067338cfb042e38b25dec1f51c6d2eee128892297731b0c4fa43ab8756344a5dbc2891f1e09325a4c59b16912ebe6448e8b0402370a415cbaf10552ed600a8b6a976713a4510cbb70a1520ae42b882b14412ebe08b86fa953f20bc4a282bd12591dee06b810a84b7096c3bd448b953e2a6424588f0870311141c08b3293f30d9422b486b8e8627e401f8cbe9093306442482c7059e21aa424c849141116862d0850694cf16845334bab83e23882424c2d905aa21224b3c3b71909258e1da83b719f91b3e3678cbe927b17f45f3482b82321bea225c82b127a259c2258962974712a433247a3973e2e840fd87a297433aac7288ee71ad52e7e64c8c411dce31ea5cdc4d306e92c3e1568b0f055d2e5e35e8ad687c72b5c1db83e295ab046c174464983f61922090cad50241057e38c815e874f02540a983a6972b093c7014a5389e207cc82248df8e760b9a468c2d905a62942046c517011a0f047748bb09187294c46888c30626237a028c71900a1223e447886896c70bc45b14b93812600a25c8c2f30f5128561748a14971f169409282ad04f229d25c6c1250b4a021c17b809a904b208441282cb10612e2e6f3820318ad297609286a31e25289e09285a504720aba468c305063e2342330c661144e0c4c52e4a53863a0ca41888a30944b2e2c529831314492e2e18f830514712e0e1c4828896f70c5c191832511bd2ba62b88282826304c45744b75812608422e5c9350b9625e22dac61f0b69104e2098d82828f40ac0a38abc96df026c58cc19716312dae3aa85ba96cf0eac6884b658a3214e25b1c08701ce11da5b0c5190bc12d7e092808696bb14d429685a2959700645654b5588023d225a9c3970d0d2d3e68d85ad1a39191e31686469697168c04d4b4985ba16f25a3cdc71b52098c6934b3f8b360b741e14b3d8c4a0faa59ac54d002a18ac3aa809a9667111488c4b2f838607ba593c09b0386168c0f74b218536026a58fc419083a37b2059c41901652c76059841d1ed91e6e4f4879b10d12c6e28d8b198bb2138a58bc8ef0b42138a589c45d23361152224c44914c1299e1b28506889321a42248a66962342342e283ca960b153400a852f0ec5202e27e8f108263202c6108131185d2bf60c590fe95e7102420e8d1895df0d6c7a44aeb9972101c6584ae9901630aa571ccfb0b5633fa56fc419083a3a3256ec4171ab52b6627e83708b47168c2cf84e28903062c0a9848095a710b47c245238a46026a565c021024d2a8e797809a8f5316dc2dc809a826704cc3d44a23823643d250ac1d108b526664cc8a151d5616bc7514a158b5a16c475249f980721d0a4e7cea10832359a4d6c62b134b1d542de499b814a02843da49999cda39ac2d58e668fb31f6418987e48f47318c6fc8d370f4638524bdc5190b7e14fa494c37d085e0e0a448c6090785222e6578d0f19da301c20e8f6f068920662798702902f140c5d946ef8dde34323d6c7630a711ea60968d668f4f0e24150851909c51e8e01986748f4307bc3ab873b010d1e7630486010b791d163ce874511a51e7618f831d11d11e5e1ef8f0509491e563ca831f063a23da3caca650652235a3c9cc6905d11e1e607831d063e228a3bdc127010d1de673682771aa51dae22e8af48ec71d540d247458652294a3a1c4e9182d1cfe27c84e9215a2b5a324c04b09f2192239ccd050782340a398c26f1ba91bbe2d68d0e88cf119c5d846d78eae021a350c6a10dae1ea407d87a68daf03dc07c87b28d431eb43e980f50f6d0e4e0c583928ce3048c221466f81ce049a32bc2771d4911de1c482488727148c1d3410388ee2faa01ac0db02d200d41c9865702050e660a98399013119760aa8151005117b604a83a4889f42c48af438f819a3262177c9eb0ec634a211bc32f022e19ba117c239045d05ce1b28378820313c485440618c72089a02ec06100ba021a045c0d90aca098c2768f0302021ad435f86bb0d223bcc32e8707180e08dc7be86ef207e162c08b814305de06a430c86a102e6063c045838e82bf0edc028c4ed0072159406c841d1e0603f413186750d6a1aec0d4885102be1a443838c07046e162c08b85cb0c3217b476f8715089e014433846c980660edc3cb454189ce1502363c0d3010d1a8e17880868d2f0f544e041d795ae3ec40eb4675883a1bbc6518344816702cc20184171af919ce2ea85f28cb3031450b46558126021a323c59b0d9104fe0d682c9027d18f60db8f8e8c6709dc7fc461587460e84291847e81bf021c3ab80de8b87166422885c2801b00343bd4611801a1daa306c00d1fc513f600684fc8adb00342b64607801a429205ec00d0179146600685188bbb003459045c5801a288a2dfc00d163915fe00686c68acf00347f544c5801a195225cc00d11150f2600683c8887b003421e44b7801a15fa25ac00d227510860068d2e8817))) (q (q (ReplayFast.packedGroup 6 0x34c06882e905ce0ddc02d853d02361784113909d09921cbc1448a7501ae440458280288e5f0a540738b93010d178617381730462034406982e9002a01d414c91790dae1dea212cb45044d05ce212822d0a660ea402d8f7105d2093c173837722f20a2414b823d047205cc5f48a1d02e224640c0849f0a5617842b6417382e61e12089c19902251096116854d00b63dc41f282e905ce0ddc1a982b100d22a6c8708a97173628741448bed052e08e4212855f0a322d143fe872f17860f5c1e789c097370ba412782e702e60d7c09285a50e522c3c66b80150e82425c48b915d149605c254dc22d0a9a016c7b885f507ca0ddc54b8a9b19c6064c0cf8f8f044e3cec1e78b9b0421338e50e82e905ce1ca47a483cb051208e45a28bc3138d33765a289dc95370b9c77d85a514ea457c0c0846b0ad92a5e116805b1ee21e4a212ca9710f6109454d4cd782e61524255454f9dea01e42a7847099ab054c2414c4d8b362f1258ec5b7178a0b8a48cc795138d0b1680a824c858728241618a0912320b1441046d18da2115a42ac02901cf039c42a4a49886a10ac1bc49e59df60ddc81149d5845a2a8429e49b394ce1cf24d5c1c70532037a059c0b316390ebe2cd85ba831b39e40c683af19ed0b0e16c82c2925f24344da8509136521960f583d290b3219442c439f8a420e7a081c103135520d64bf883505a6241242cc84d05a6279241dc52107490ad615a8858856f306415b892e858f0b34163883a903f29244ea82d1059e207a524ca0912460b644274865859a0b1c43245238c523132290c5210a45251e503919f0fa9229e7fe881e909342d482785530b9120964248825128e0b5c45349479492251a667cb3d05c5332646b870299870fac5974cc18c1e17245764847879e144a161c2c3108d32c62cd8518994f222429e4ca38c4a269264ec6250be50e8e7ae828887430e8c1d084d90eed14de08d8536991341ec8114aa1823616fa468c4a1030120de41b88d0931f40447774837906e263c160883a82471494091821095271fe454983d91541321630486010b7524ae2018eba815b13ac05642bb857624aa60bc01500ee305c2714b1fa2fa373a3f3d17d0fce2c7c69948d78c4a2daa464c8c911ee0c2446b4c7d8786412a63bc4cd0a712f1e6b38e4d1d4a2f1c684815f1d2125966b38e4d1d4a1c64750451392ea144c4b24be18e9a0f4208fc473023d218e431919285fb08e417e8609161d2aae8be91648fff14243ff83d9155517d60098f5a88970c1c2fa844a96f745f439b4b05812e0f3a366cf730d990ee61dc83af076233221dcccc30772376a26bc6e505ba135a3a8c19f0e521e12366c3e5008201dc3a886cd2019145600a851486032c1418048a996f622a2582c31717c1288e2948b048ceb08b4511465b807a19d205ac0b501a9176620e865a8483176412046738c5219ca3c2c0150f092f962b88be48d33018c34c45498a5e14a400a84e282f713b40bd415180661522078c15101e1236e46d8b868dd707ec814423b8dd608ea553c5470a0d29b624b8491892223fa509c49711e909c613882731abd104e206841108250aee50982ba93b32764553831b064222fa4b5c27304ba36d249fca6f14b21244530488f911e31da48bc3b5122d20b64b5893f05ae20b2447c88f05a60b645364c77928a25dc16b882e954f27a419388d893b323fc53783191415221e532832711ad215e2b990810e691d4637587508f370b4453142bd85960b2444342b38f360af442782b310ad0af615e82c913b1215607580868483090417d42bb90ca0aec42a40b7802a02da44bc62b0b790c1e183889692632a7c62f48a3914624c44f4830d145524c6553831913bd228e46c8aa7119522662bd8f68860f24c41908307126d225e45188971131125e24984971585290e8008a4298d306b419b4c6393d2213c50589df03620c2419b4c5f92f220bc4b4894521ee22825b3caa511e243dc54c43378c3a0cda2f4cea31b9e324c2f48e90962f2b0c51e830914c11c7630e8fb30e39048e179828880cf048c213806693570d6c2e24917876e2d9a477c31b122d1d0629786270e821cf447748419082275416b89a8916b2c5c04d4089861e0222422c845107522a645a88a91355307660e89a890eb21d44d44b61829e2d8241bc2d3057620da62bc2c705aa2822626c5d30135211642283091071307686889d68daf06d4068807300ea1b5a60dc105020e00a2257d059095e38740f98de6982f01641e94b6197d605345b04c1585ea102a45ac31b063222d23a4c0150e91304e6098c151ba607f464b4c1583fe080c6294c139cd636ec1008c82981330246dd8d8d03f2374a604cc0903fe07c47094c11870626c257dc1990cde15fc14441a1806e0682483c04115f52346485881f057a241a320c8890c82165c3a0419789a613642d3819688df11bc252487593ae21044ea89c7221222c2288c1b10a211bee4d486fb1081218e468886305aa21d2607caf514fd30368b78952981337f40fa8e6a980f00540bf818100821d5a240c36506ce1202602cdd1192a08047534c03985a08546384c019992085c6d144058432084c6724035880a00d25ffce671b82086467d46e98332026439d40a9807202a43744bfd8432346c0fa8cd6979706645e58571055d2fee04a825a87c713a41f14bf98eae) (ReplayFast.packedGroup 6 0x383c4a941e9949e28dc1848a8e81ff153400a852b0f0a168c0f5850681bf0c1c36e850903d1030607f8d3a815302a406082e905c612642cd80df07ca0054320855d0ada0e848088865212e14c41c943a1973a0ba4171859b0ada171c2ae862b0bea0ac44328a23074241e435489f5122e12143cb8c628d533d24177824b1e021e5c0c088a917990e8600a8531077a1e145b7848507120bbc631424396ce21f2060c0c10d520b9c2d286410ada279406f85f50abe02a42ae85c50ba63c142ee846b0d9a0f9409183a1122e26f433082428daf15ec38e4243922e45e42bc8a990832090a35dc3db15651aa606080df165a08c2353ca3f11911a7e52f87e28cd3202418487dc82e745940b98d3a8743157c2ae82e707ca0054298852b0b462d2c366812322f2089c2838750818303040548bd28183037c05483a10c8203042a68a2307a63dcc14440c18742030416e80df07ca02a41589011212e0de422282891eba137c48b89bd00d2296443e8aa5063e20aa1d0c2dd01be17d41d08f830c821296294852f16690e8605480df05ba030413d864107f20e841f280b31532404484b818112323a5a1d0c5f507ca424425584a502f2065450b86691dde0e82334d08f037a175c12640c181be0304306c53304610306060827b07520b742d4824f01be17d41f2801501520de41fc85b90b6e08c42ac854d0ada14c429584b90712048c5b78c1709ea00ac30686691e4217f4510466999c2199e5cd8a608c1b2aac4e340c18c1a037c1f280a905123dc43208fdd002a0de433283bd0b6e15b429887671e7603040c5464d95a220241ec8ab68c1b037c306464181be08c2306c2890b133d7426fc04102ee05d430644d78b32046c312916b0135123624688f4898b0f54554449988a22e1a225c6a90e2a1a9c34f844b093213145228fa31591131626f8a428933291c7d18acc889727447d1899c889327d450383d513f50a762698f5509b505ce70180ff9a561b8a06fc0df00ea01cc06980d1045a02a400a85150e921b5c3ab80d7005203fc110820f02e60b9c174829d13aa2a843b687030c622a8a0b9c0d706f211447ef82dd0afd03fe03a8073002a034c06880df0a2a035c01487490eae1b5c054809907760de47ef80ff05ce0a744ea40ff88a2112206fc07500e6034c068822d0152005406f821d0a3e404411080ff06f20f4c22885b70f521eb42668aef02e63bbc29e85bf0baa174c5a2802101262d5c12d8bcd01660b74181417381a2034c07f82210f52171c2db821d002a0ac4262853505c6020458e872f012e083c17783bd090a318a07fc01505ce0ba4397817322d1037e00a807500e6034c06880a901be0b9c1748173005203fc09289e519121b7c085d15f051103fe03a80d101a6037c174817305ce042c8bc844b08ae03fa225c11b044d03fe22580d1015201d4039801501a6037c174817300520b9c0858289052a021c04a8ef5047245e41588069143a03fa225c0d100ea034c06f82e902e60b9c08582890472292a121cd431a6e35840468d6281ff383c22540df802a01d403980d301a208b405482430a7a1e24312837908a216dc07f8aef0a3217cc29d860b0992089c7aa829905260b7406f843585de02cc4fe4243815216a400a807500e6034c068822d0752126422885b90b6e13141718081086a178c29a84d70c1608943a382430be6158424e91550b12228c3334589860625a46e685fd0c82160a26bc865034910d6171801516ca10d426683bd15de02cc4fe82ef052a0a4c3bd80bd0e9d131600a82dd02e611248838029077a1b7c55084a8893302a41bc40ff802a12ac55084a70bc60b8c04090b102a6021c374829508d20bbc4fa88a3076e03fa224c01505ba05cc5fd8028886b00541dd84a902a6026404380290e7605cc17143c781f603e440a42338a4212641b0839e82e7035c0738288815305cc05482e30b360f1c03a80d301a208b400a837700b60fb46428889209608cc14c8293043a26ac36b82fb05de27a41808af513f908ce6268227012e1cbc1e78770815305cc16e83c700ea0ddc1f68ee101a208b400a82270a3e332402d80d101a63b841f682270a3e11241d48c85018e00542d484e5099a135c14480d70052025c0498cc10afe131420f843501060a241278b5702ba02a433485fa815316241a480a90d6a34641198cf08b130d2405486bb0e0e162481f856319dd190638b86bd0691135e073873288933214116853d194e18942f9859919822bb42388afb15c10bbe59282ee87570edc1d543c780b63dc40b98377056208c426b82e3152217d402d8377046218ac2ae8b831e920054320824f1dc201dc015835300d20f1c1448c8517da165c126880b0f0a089c178825b034e11245c94593934e0c8445744499532164c22487fd0142331c5fe864c8b271dbc4c8883f0b26270a224c44917370c7c5614b938b522a644b48dcd076e21442b18d0691bb07a446e477b852a039c14b8087005214645e5809a8bc318c428c417382e60ddc02d823101a2034c03a877b0bc2005411882e905ce2e6c8258b9301ae09ec0148a7522020e5c1e74b9b802a2d7408d8aa1217e184c1134b93802a08c417482e71726089c30790f5152e2f142668b03024a3bec36f83fa97271cbc1444b058c622d9254dd095079d2a5e2ab91208ef705cc00a823100ea)) (q (ReplayFast.packedGroup 6 0x65a374c7b1113a02743e0431591560c544cb466195d21a7a256c6690fc50db656f8add1abd001e003845d06d90ade6258559032e2ac455784eb056e00fc0e94197845a15640cb87c0800f001c115888e88eb067c3744471a23e425a0cbc471032e03345568c60832f30ac019819719a111c664580cd19fd0ade33f867b0d7a18dc28684f915ae3342048c091010d065e27c8742800f0e0c2af855d002a001c1d486c312c6147423881971f3e11d46258559045626844bc82b70585065e1c1855f0aba00540cb84758a5e17bc5eb4197870614fc2798283051612ac071845702ee041c4948639010d001e0cb8f9f1896246c2ac8f9f10d6312c116822b13420adc23a8007019a1f121a5c905114e24920cbc37d0abe15740cb85291236312c3ef8f4716821de40088957050a15241b285011aee16fc1ef82110695065e1be83830abe157400a855904560b0c2568b230cc21cac46f8c4b09e614fc5b7842d032d12b61be83830abe15742568b4112ae24e2256c5310a560df41c1855f0aba005422b8365116a0a0c2b88784869746243b8876f042e02141a586bf0ca62eb42568d5a92af0e2414247438e8633fa161ce6b09d20b0a49cc9f90f09247615b8949062e249248dc53312b9237e487893b063e25823efce8f1c1607ec64647d98fb20c7c3ef48dd8a0e2dba003c76f19fe001c668466f8cde1a8a3f2c25d04ea35323efc7e5060a1f7a330c6611e2d23267358c831bfa00cc54e42c39cd6320c3758dfc856f0c9418f891a856b0adc15a82c2909f213c4ae48a786522252436cdbd1b36362c0468dbe90b7380c6e14823904621b4189885a91371a341594887981639f2416c82d14b6221416c8a6290fb10041fa48659d4a101c74d469f8506419414542b7856e0b0a167c69f14b10b2e1678939123a0b2c4ab4861a2ce29fa427cab90f8520fe504844d109d1ede41f80a501421eda41fc8ed013a1fda41ec7bf013a226a21bc43715dd07de8cc81f6904f039c124474f8a3216941ba42cf98ae294416789e28e5f30ac67f8201197d04b60968c108b9b45f46e2436d825a0db42e6862b15fe3cd41f5872f045620da397c22d190e0e0c53c45cd86da08b4096838314f2321c489883d05b226d21b6c12d06da1cbc857436d825a437a099c5a3055904b6099821d0e9e2f0c2e68f47008a2f041b68203025a0e0c413412d978204b42e6436d9a363a8c10b8e3a83ef07441b68b810a020ab2099c74f03ee0e0c4a94131a13a43bc113412d826204cc09682171a8d1ec605280a10f611a165bb8ae50d0a028478e41f79d8e07dc41f8c649093155c41541f783f207dc64f483f840607dc70e4835819a1efa418c4af12a520ae06282268edf1dbc8a1820303ee336a411c31f060a218221fc43f143920567a581911e7d202e04d84fd0b4d1bde00786f68fbb08c405c82268ef708646014779806600f461f47719c5e31bc0fd8df08edf33fc61581fb19a11db60cd82268ecf039c1264751842e38ba240c4811e1d1d3e2e0838322591d361e78f848e93186c3b4474595c63402399cb7904610b464408250856f0adc41882b910450ade16882b68e5f16643b7471d8e9a172238bcee120ae420a38ac599215d1c1e5c581fd03fe327a36fc62d0dbd1b8e07582fe8dbf18ac11846dd8ef236ea354c0e704950b1e41a82c7114d17366178c93042e31ca15acc19059e0ad223acc5119060864615442587b61f521d0cfd912cd02a685e80a881bf087485f40db860e1b7406f850901b50e4e8a5833b14d62b3a06dc8dd145e0c545394027804e221c4f340d981b2036c72c431b86362b0a0f4cf3b079d02a61c981e9015201fc174811b05ce034481083a122f20a24113823916890e8617482e700fe03448109027074107a61c982e905ce02a403f822d01a603440f48b0b0dc6109423a8125087e021c318810288eb016c03e80410dc601fc06888491f36089c79d82390511109605481e907260b9c1748459085e016c03e80410dc62c2c03f80d1204245e4587842488db0494811808707f60c262368475077907a6054839305d20b9c810902708ba44b45c38a7f17da010458689070b9a07a418443a1808209ec586890711be173466e43938d520b8c2cd80a921d23f7c03f80d301a240841c983a10dbe1b8c59e85bf044e174c2ea82991652021a371c55716b51b7e312859b111211540929023010e215c0818225055d0e865a282210baa2cf21c9c0a900fe08b4320853d209643a43548fdf05c6034c06883a100b60dcc37f81250aae3d7c05d808707f62b1405983930d4f0bbc4fe43a1815201fc11686410a7a43a43548fdf204240441d08ba30dbe1a9c5a246dfa162092c17789ee87430b8c8748fdf03022df4811845507411aa605486a905ba01fc06980d121d24084813811b0dbe0a241aa8b0d120e089c0a68b448dbf18947c184b90382026c113859905e2096a354c0a900fe08b406990e92042409c29e86a9051201041aa89070052053c0ba805b0d9b404433246a9815201fc11686410a7a0b7482580d321d2408413d8bb7049a438435386ff079e3d7c1dd915f0166271c3ca8a7d08c62a147db8a4c8d4f14f48088ba30bbe42c411087a913621d14607464189b231da24cc6a7119228a453240c1818245921d0c3cb14fd0c861908c68872716e460a87a88613) (ReplayFast.packedGroup 6 0x18a416d8431867a088410f86f3148e169c21886a28dbb05e4144829504620b6c36e83d48e63407c5db46dda0ce1e2419e878d018a039c3bb86dc8de7149404d44b995362122139c27313790b0e2f885ef058616fa14ac17905160a142798f47002608c484e90ef20ce14f400a8629102a3d2c25c81950de502460488acb026d05e614a8179010110962c391650402310a17ac7d313fe0f644fb4297920a261451d8988852b14f43c48f9f084a0bbc13383d505ca0ba414a82970c520bd2379c7a702610bd619e8557018a0bd2075c249048e03ac79f43018602276c45c897e8b0b02744c144058e6a0fe442b821f16bd0f6e05087b2812317b4048813684e71f341ed89d282f314f41188629036e1bcc0bc8fc50f12101449c817f0be617b4212827322ba249422b8f2d07a9101629e823116f20b943c485ef1446101453a8457155910164408295200a28821dcc4050af109ce2c28273077105e60bc82e50e6120ae41f89fc82f3044c40281810f1214f439882e9036e18f40bc86a902962d144ee829b0e6708942df47318e6614f22a0c5ad0a811b7685b81370aae20ac00c81ee84e3456c22b426b9ba209b4754426784e209ac13387311a51099e13482671a6509c636e82711b8e09d469346d188ae0d7c3684aaf80722ea2556c3790706016c7b842ad855a1a7a555cfd91b7524064808dba95473b2c734426b84d609941368d6c953b319c64d47b18f62445a407c0e70489195e32b8bdf101e34b2549c5090e11097612e916e92af255c6e44a859a16033464a4a839e223e141134a818296026253ed01521f90e3e1c78d0e8caf359c32b8dce94e71a1c77a855306e529be58d87a8817f02fc1e848c982a62322139c27304b22fba532c029017e2d4a531c5011fad297e54085091505296e1af83d4889b113435d47ff8ffe2afa47dc8f511f628ee284858690031ff44048489100128be0838bf890df21bc45a49e988222fca4b0c27b0735223655085f11239220e1fc848d0511122e51086f6890f121c245486b884e3e121eac3d5152520160cd819502f11cee3c7810f0e76038c15742f585ea2fac04347fb8ff609cc65281f31c411fee139820103ea31aa12eca3b13d209744b08d8903f636da2c2c5851d9a0ec451782611c951ebe00a839517c221ac79846bb8f5e220c1ec888c87ab1aec3fd83d510092966326857d2025030e067895c817f02fc0614a5187a202fc09b4a4781ce12e20a0c6030281037658f917d01b9290e43084ae947f0da42d04a3ba2de27a44b54a399bbe101c6f44a2f97ea343a514c34509da403a511c223053228860bb8175010d285e53a87351df5284e2f7856f15f11c2630f87090b69281e144844f079527ee2d591768df309ec37c49a19dc208945a548f9934223e24fcc73d0be515c67ff8edd0ae2405217ac08705ea1aa24d9c5d3166121be30589b28807100c43749e984b209cc64082011cbd278e1008c6693a322cc6338ec10402100a4e1cc9b10de08044d549b5a2da22ca246c4011e9d0ffe24683fe90df21bc6f649ab9d8a101c75e416f82de3aa2495d17d1ba1123620b840d1255122e246848a9343103420b8ea49337180c48e431b863629824c8c2e71df62872249d0b122be124a1ffcb4d08220ffc75f48f99d421044754449385f60be42b79080890f122c243849311f124b6496882f12ea251408b83e6803b007417348ff91fe122447c476d802a090417c87470ed925b65098a98827701b409d47358e6a457a49cc1811e7a220239ad0b10e6913ee49c84fa92d731746f781fb1b31100e20b84031bc5258662e825d189d03766ef8da11bb203746d949579d2607d4706493992d637b412c8e5c924b249449c825d167124e672d82591bd124967528e4d04c2373a479c8fb0f720f64479491d8c12183c45a45ed8a3a17b248dd0111dc22122485c2db01511e364248ee10f19113e2279048884b10944fa48ef875204dc253891691c30fb423b82ee884b109450348df9dc20de246ccc230406332a46ac1fd040637aa3d2c311065228e22c3c587083a101c6bd45258a4a0bcc3d284b89193062c24146d592da1b5450448c795e62baa453c3b51a152276463915711a919260668648892b1254450486b83360be23efc7df183920f62d785b11a411f7e3ef8a6f065223623efc31f063a23fa3e2cb2b15491f0641e890c8f631ec413782571a9d1ec66b682551ca5195682485df22bd177610b905c811f023c32a42b7856e2382161c42d10150ade4cd8a3a832f10a42ee4007800e18ac15b82c3032e08ac159476f9e921b62161c007002a2f54161876f075213cc55a42c3800e00545ea876f032e001c2ac82c3075218ac3af84ab12c50b0e625877105851dbe3b781971f3d1dbe003801517aa065c3b78559189623243b8c91d120a23bc485476f800e00545ea80070c561d7c2ac8c4b11920d2c3b7890f064a25823b7c0070e8718ac2cbc5bd0b2a165c3c24197832e001c31582b78b3616f20cbc22b000e18ac0cb85c11626001c31585bd0b2e00548cd913f06fa3c44113851f135a13cc6258a9e832f001c31585c11626156416180070c5616f42cb85950f0a466c116801517aa44fc1be8f11044e147c4d684f318960a0c14582b7032e213c071878706c6049c76a43578c3a0d5a395c9d714de0c14523419792c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb947cf829304460a6c14c822505de021c504882b02062f0c14b414984620a541e482ad05ca3e7c1188123017a0a5400a8149142e212450e8aad0cae251a0a4c33d067e088c14d8299044a021c0a484050c822d82219cfc702fe052c5a244058a6a20fc2f98f290e790ab605e812d217a08c414a840505163dcc020807700ae3d745bc875f1f8e190430182ac880b02f409683e5217a08c414a859310562e742478b45043a19cc38181111602248a14ac0bd052a02f45568405046202f42c482db067a0cfc09183bb079e0a2431e8433093a457c1e5854288670f3c825864109520e0c1bc91010bea1ddc126857b086606f231ec4a30c821cc22c4c12d0b120a2a202c12307760f3c05e8231128e164c19e82e5155a195c1778543080a2efa2c9c12d173a099a2bdc2210de515de5e184308a871dfc3fe448f8cae2f0c4c340bf817e29921e4c1811f8e1e3c5a243c59eae174c3368b4481bb249406e43639c7208546ea41dd84ce42cc12841798b6216bc69082191bdd03765e180dc82e7099c7bb8250821b273445789c5134e04342478c68821b1e542c940bf86c602fa05ec10d09e605e41e281730462048c00a80bd0c520504339863c82f305cc08690bd09e608c40bc8123002a10c405e852d0c5217bc22b88b5123a2d042898221079208941be842703ba09e42bb84418db2161c0fc8d3a817b05cc0868431202602f447990bd09e608c440c904b0c9a0ca47a38b410a26003c1be8375085a109c5b2833f113215da218c9d3074711043e64173821a13cc1188123002a05cc1de851d0a7218a42f9873d06c240420b9c12307760f3a086c231017a05e4091801504e204341d185350c5218fc29a852d0bc623cc289824f075200542f7849d08ae22d411282210e8e158413e8f5d021605cc49e87ff1b0a250c0b38dcc87470434091817904e2404c05e88f30a2608c482586410c9a0ca42a183e50bea0ddc2bd86650d160b6c1d1833f08621dda345c28b1ee630222bdc5fd07520eec34582db067e3d546e689570af60d2435a8ef10da210c41d146d187d22ef45d88dca8d173d74145454386fa45bc6098065119d043600a812302f209c480980bd11e6144c11883a913a61aec28482d9021a14d431485430c7f19cc8a781410c7b17cc291873d077a199479d801100420f942bc80608a8718a429a852d049e11141d480150bde115c45a85cd0a860b6c38485911325043680985130d760b644e98509049e19342e682db132604344e345798a0a0df21dcc3b9180215e21e2d14f21e905ae0b4816d02d632b20eec52d0a6a17bc31f40bd817a13cc11881b708ae048c5a081dd217a0604402863d203e00441dd84a3093e3ccc5a2864107f60df42168b65067e0f1428985770db2310c10185868aef404c44287ff05b233fc3a88e6a878b0f1428989d30a12161c4e343c59396245442183c50f9d0c5e6808e6d042e38c205ec1790462115c05e82db036e048c00a857720ee13440c08ed31db20ef459b868502fe137c28e8367062e2c1a2bbc123002a128c32087310ea61f4a0f3c1e718a502f60bc8123002a0a2c3a9915b036e1f4c2688ed9077a02f433244399cee1a2c56b43279896144a125c323064e27320bcc17905ca08c4091801508ae1694368824b0a6a453c31485230be61cf41b290230aee17d41be424b8da2092c0bc82311f3e048c22b8881077a020422b82e505de10e41498395067a404c52c8513080a373447d89e513691b460bc82e508ae092c04082311f3e048c1dd8857093a202c21cc45705de0a4c8af86d113ca144c80988fb22de0304191843890af048c1dd8f9f1016020417282ef05260cf41e784050a26404c32689e511f60c9c8b7424b82f20b941188123036e115c09285a50496060476984d10f1e035c26f91310cc9137e78786410c5215da125c5a5024a3e7c09183bb0946127c320824b1e1e137c5109131128e088c52c851312d61fec6e6424b836e3e7c31e8805203e092c79982ef128d05e6118817908ae215c7cf808104ce22068ad894690af06047698fc7036e2de43af878f168a035c82586410c0a089c087824b001e3c4c0f746ef8dde33ca41fd14f0ce618a4205417984623e7c09183bb08ae05e441f808104ce251a41fc123077605e47cf894704ce137c3e985130446312a405c3cf128d1f2e46380cd18851b8e4c288bd06522802342c75702fd126e6858c951c221a1475343cd879a0ef21fec0111dd50c5e24d83d086170c5c185832514610f3679d809720623ef401483632021091e12486e3048d053e0be8149029e0ff20bccf3306be06541e68605068105a66a98e6902d233ca091c123155a08c4091817908ae202c7ae87cb06f920563398b44901714f43148789002a06dc0838f7f1e1e1d4c3e981411db205fc22183670ead1f4e26f892914411f2e52d84568f672274456447588ea0aaa238cb5708e11d7620189c313c63b0239ac09f0f951b7620891828d47027c4874439910a244445789c90f96272c036850918890b0e3ae8bbc82470b0c0918295a17a0e0a091c2c3052a05e43c4853d05121b74118838306f218a416d83e5067a088410f8123168a1bcc40582f10872021a161c29502f2419c3c4853d002a1a8c27990bd21de1cf41be82310c520b6c16185f28d4705e4144829520ce1e2429e86dd0462) (ReplayFast.packedGroup 6 0xb84118801d05c202a41be838308a216e40bb81ad03be0b74770824f0b5200542ac85330a5e069464e914f0baa1cf4246836103aa45bc4e882cf138e0c1451e41a58a5e14cc2ac801d05ba0df477083830b7216dc228824f002a090c2ae856d034a173c2e984f50512220c119895d0de60b0a121c533116615b42e98181090d077e00e82e10152005427981df1e8e32748a781810022004c2e9873d16aa23bc1b08665095906b600e82e10462007417080a907060df422885b902ee06b412785a90ab215741218337091a07564b485fd08062a74018844d03a90cde2ae88830969090e00e82e101520e0c1be84510b720b747708177035a15743d485b7066e12348b7875d04850cde770855d01520a24441916f0de62f943ae8227138e06545848794835b08c47a3801309e6077c0c080a9002a0cdc5aa80b30a0e23d43fe8c3100da22120bbc2e102ee17bc252823082ef0b742dc85b705c216a41188ee1088a02a415880150ab206b42fe83a10ada25a432f83ab02ee317a1d5c5871a761bac62143a1815215742b6865f1dc200548b783a10fbe05de3a9817502ee184451743a19dc20a241a386f304fa271a0d6c5591dc202a4127801509e6077c13c8f47066e0044009856d12f62d541dd83cf035a25a462185871a762ddc34184ba835b171c24283470ffa06b40ae87a30487199c4e341ad974623d47828499174206b404e8470834f209c57782ef0eba27f200ec0bd0486007400a81a70aba14a4297899b0c4e15b41be886710dd0b0e2fe8967075600fc33b80c112ce0e8416183e8895b02cc0c088ed10f61fdc5ac895a88e330b40fd8cd2866f3d1c13c800f0aa90a6604e888a803b0074121c22b015106b64d388af139a06b47dc41a788ae0e0a00ec01d04560ba200ec383088a0df41588015049e08ac1738337048611c407981d904f6041c00e845705320194282835f084e1d4c3ab8087034e12b41d487851d9e13443ae8e03080513464b48b1714c20ccc44287fd0d5601b483744ad843a13445f184ad0eba213a256c7fd138e2c5c05088a688e30cdc0c08243866e08ac17380150486076413d8b5707060df422b85a506ca11c429884ad0f0911c61c1837d08ae109c238891709a32a64259c75d12b9090e115838306fa090c25982e708ae00741b2823d0f0912ce00a822b05ce090c298852b0b460cdc1be8383041a14148bc87851e8e004422b84ad86be2bf43324243866e08ac173838306fa0ac425684450486115c1af8b8f1166213a256c29b22f213cc29f851b0ad90cde242822b05ce0a34127838306fa0ac400a85530a5614c42d184b308ae0d9449484270f0a1ca411e8ecf0aea171c51182891e8e00ac19b84ad12d21f2c3e144ad8aee12b219bc88b066e310c06687e3070e134219bca61070e0cdc56145778fb2208c0368c43162d12b625689a9070e3ee44eb44ad908a271c621806d095912ce00a85530a620eec1c1837d0b1215dc13d8047096515de1158553002a0e0c2bb837c879325ac20383c88b130054115855307060df413c857785ce14c429585a3003a115c254850515fa1e122a9c22b05ce0e0c1be84ab0aa615dc144917904720e0c1be845706be109c427916f01822c5a2bbc105020e115c37c872d0fa5154e27981df0a7e201428e806b0abe154a259c45706ca0d9c21384b2868f310c1a385868117022c68245558e96109c53d455396463d1c279800f0e9e14fa2a0c8b30ad245bc12e816d116e229418988c0892b12544bc4537810a123a23ac59b08e9141e13f84b4848725b449f8a6d0485137e3fe83d7155113463fe866910121b5c403418b8136141c0c544b5816625a2259c8c90951051e6208d6b040234a2081c1470205123e56b83b7155d113633d8637097610fe76089aa886f444c8c7426b8d86259c0ff83aa84d3235465081ff18b10996551826b04d209946f6417382e60e2412844059ad634a46a18c41195e13ac2aa40359d423a6c6848e95006a359a1e4cc55019a33121bfc9fd1416122450242d185a2099a1a5c1f90a810c3e116853686170c2c18742f58aa628fa172c51b14250ab63018b10811710740454297838e1e820afc00102bd019e0078066852b072c3d3417182b22f3a0a4c01517a9040e47f88f481bb0d8c68740bf8a86113480940bd852a08c406e8103055a0cf405e8433017e3d741c141039e8e20640088814817f0a5411882ad067a0374110821f017e0b6c19f812305122e0c29286f3148e17cc10782f12096021c2d3843722b61bc206ec1031092037415680bd029207647ae85770efa09f486f4149829242f405e83828293040c42482ad046202fc16d80bd140e150a081c2ad046202fc16d833f017a3b847c3879f06fe2cbc82590bd0bea3dc425940dd855a08c405f833d024602f414a83a9002a41dc59b86391e8e060476c84d102fe1a1413d84df1f0e212403084db160e183c21f80dc817f08c4156833d067e02f41728103043e08741108149143a02fa0a4cb03171a102c53a40bf8206088410e851f043e052404082ad05ca3e7c118833d052a02f409183a9002a195c0b88535028219cc29188db168a12d4008802107fe02fc17a41719f3e195c0b886e306961f9c5fe87368207052404082ad04620cf419f8123017a0a541d482e51f3e040c50b8a1d0cae2f0c5bd89848207)) (q (ReplayFast.packedGroup 6 0x69670391110349146e10a8e2e8a33280c2d885af1bdd144e7a483fe8a230ba41d7c3af05c5141e083804689fb27644cc44d3845a01fa268cf9905fd12d635989430d96101c68b81f5198912b62fe8ad6894b08b40d34111a2ba0442164c859127620a4164891e8933226c412449583a20932057c039015d11ee2df83bc83bb093c0ee44798b3219c21efca9f12590bf624a896885ef01fc09642ad806e074a038c03100e1098e3f8809d11cd018e1318c1e80770054279851f03b23e7c7a390bd0022004c5a282ad045a1534006803b0c560b8416e8b6b0eaa29bc59a821d07be237417b821f0a7e018c04384d5002606ec83b8b7d032329fc1a3895280c710bc031403b89e6147c0ec90bd1f3e09e47a38011168a0ab4116800d0a9a0e6c00a855f0456087c10e82fd08f214cc1ef8f4d1336064401d82b7118e26bc4a788e3149a0c74074447983b23e7c7a38011168a0ab4115821d08f20bf6089814d05fa0b9a23cc51f09e63d1c0088b45055a0874115855f217a3e7c13c822d001a15341cd82b108f2171c7f6846308f611f67f688ab136e31a44d1447b88c612a424d4479802a2d2c17342ad9e8e0044009800f1f3e09e40ec84f3055a3e7c7a38011168a09e427987031e9a066c0c890bd01a90ab65a287031e9a066c2ea909d0736147c00a800d0462088419f8673013622d41dd82ad14e6150a238c4a30301109e21385a0865f0bd43a0432b865e0cac508444d85ce2e4412641e796da1dec0f3443592b2253c2448950821b043453c8a9c88571aac5438fbb143105fe30188cc820b06d40bf8105020e02da1fbc0150f0222221f4c53b0a3a1c721bfc37f07710f262fe83c91c0636340258c5287c3115c1b3845c879318d47018c52824f37746eb4025836a0092033c0670051018e0318126847f008411f8b448757044c1bd43a588ae448c22e43a188562bba05bc0b714410e1e36e8a3886c713f41b94303812a0c0c5f5434994be253a0f4c1e912350c6e4ec82ef06350cde73284071cd90c6e7ba8300862b13cc84e426984d22eba181c47907490bce5ee8f210b5a0d8a161c225164109f64cd8442835b03840d6425da22a3d347f6424b84961e9447483131189092e18a89b68487254c8368a8c84673a9c64a81fb1c2108367cd8227109229c20efc4ed0c7506960d28e0683ab40c479d82110bb611ea0d6c24109c5069e4de869713a506966f581f11c3d05f61c3817d035e1f8a0bec38710d105de182831f126d053e26981eb205e0844793411d813a03a62388d0c818300e461040279eae3c3a00ec61508f9003600e800d0c4a03a400e802701520b7c0bb8b9d0bea00343128f9f01820fb44708b5501e30f2c4fe40c1803a009c0548177173a17d40068f9f06ee16dc11590110a8603c4060851281e326cc7a483f7193a12743c440c181821ccc0594027803a0034312817707060df422885b7004e03c408e823081e33e7c118860d0a5e15b42ae897b0baa174c4338b3122de27441814027803a00343128177070616dc28c837d08a20b7c01380810f1e03c408e814f0af615c20a7d0090a26084448d411d802a14cc297856d0e7a0d8442740f181021d8486481b706fa3b847cf814f0ce627447ff817c804f00741be83830b6e114400681771f3e03c4013892305de0fe405985bf0aba155c28940f1803a0e0c2db845106fa00340bb8f9f004e10941fc82ef13661ea42b68557128d009e16f8ee10b6e18947cf802713fa150c2ab884905de14943d440278ada15742ea86070d4d003600e800d015218b401380e988a2252a013c01d001a02a431682df02ee2e742fa8f9f004e25a407486410a7a3d2407880b281d3157423b81a4804f0074006817701520b7c1158b9d0bea3e7c320904b1e9209247aa80c10d4d00360bb801d0706114400680270f861dc44b48923071e16044a488330a2225c2013c177004e003400e83830b7216dc228837d04621574246856d01020b8c7cf85fd01d21d744fe811d22de097418182f316e1047611885591f0a083410e83bf09f62f8c18583b51d9a0d2435b86d307c20e3c0668ba681d302040ae85fd144645bc2b4811d034e097418587fb05e603a46cf41a78ad21f544c382190791047618d89fc804f05dc006801d070616e42db845106fa009c3e182310ada1dc47cf811d12d202cc1fc81a585de248a08ec65f12d2310c0668f66804f0b8c7cf82310ada15740d282e3034e45bc01389d108020fe47a4811d055d009e0c08026834f1d3410682ef13fa1d74200847307e9069632f842513fa0bbc149831b22dd003600e83830b7205dc2db845106fa0b7c0068081036e0694115864120963c4406b810f001e05fc54b8b60834b02040db81750c2215fc115904b1e2105f612e89fc829f05742fe81750ad218442bf821f0dfa03a613e8536801b007416f83830b6e11441be81771f3e0034074833d045619048258f1115de209c21a40e985be3b84074853d01e30eec42340e99f3e17f42ac856d0cbe25a42c38d3b188630dc32488c6801b0df400e82df1dc20e0c0bb85b708a23e7c19e81a5001a19048258f11034d00362b6855d001a02cc0be400d801a0fe40a78f490a8203a4078417da2de271c4fe825d04960c945f2817d11ed06967cf837d1dc208ac320904b0a7a0eec78883cf104e09744a34177803a) (ReplayFast.packedGroup 6 0x7443b38245099a19d2046c10f011a014c1bb851d045a14ec2e08110811b072c05b810f01a603440398075045a0ea436180ab011a133429e8f4b0fba0a7c08d86a8811b08b47854053821e034c068807300ea014c05586c3011907765d883c10d7102ae0e5809710a9023602981cb016e043c06980d100e601d485e80e70052020c04b808d0d9e00e405581859b8a36f46c58dbf09d2119a055c6cf0072031c5e886bf0ca602ac0bbc219181102361bc805300ea072c03980d101a6039c014808f011a11441fc82d5054601d40398029012e02dc32383c30f3a44fc2de8cd50c2e07940bb408d86f2034c029810f00ea072c03980d101ce00a404790bd016e115c4b48913083e292404683b319a2362c10c8dfc811b36f47378e030812093c2b38d5480a702dc087807300ea077406880d3217a031c07381cb005202340298083007206146e28d9b09d22b5c35f86530156085c5ee418580722f4435f86530db602aa0a9c1f51be1014e0e580e70052031c029828d02a6107c12d865d012a203c5ca886c82a7054c6e28dbd1b1613a421c415389e22f440c2890280a7054c6e28dbd1b1613a4029864315ad054e2788bd1030a1ad46f881ed1c5102363678cbf19ea337c668808d17a233dc35a809502a5077608780b7217a072c06980d100e601d41db86cf19fe32fc67a8cd109ee039c01486c3012a340431081539de21a4c73b8053083e0a3412d40db8c02182c1a087dc816f087414e80b7021e01cc03a822d01a607ac11490bd044a071c06880c702a614f41d482a501b61a1414b83bb1501036e45489d901b6197432240db9186036c2e64153838e031c0a98c0712c60a9414f87b30a5a14d4271912903ba0c02152cbdd057d054e0e385bf16ba0a941508087050609440a985ed17710afe67984bd1c4d0a7e32e8f3e853b237c222807303de140c26a822901a20a7448d8f7b016e034c11281c7021e01d4034822d2096419c2df83bd180e0e9c0438f3f03ba045434f8a0906021bec1798cf2816f034c068807300ea0afc26a84cd03de12dc14f8043016d0afe85e829f00ea451c14f821d01a6034403980750a2a035c3ce8283016e0b1214fc073044a0a7c38f821d0876200c08780d301a201d42b3856913b22f744c3429f81a6034403a824f1006159c13342818502227c44a428181ea440a087c229111e0ac406980d100e608b400a810f0c4a164c2e182b30786046c2ca84bf053e1f74073866f0499043e85e807500e603440698015021e0afc19c82b1058e00a406b80e705010b1e03a807301a6005408782bf058e0ac411680830042025c2e0879d08a20b5434683f919aa14f41e684a902ba17f406384b506fd0ce600a82b110060acc2cd873b0a2a276460442c7857e0ac4116913f0fb90afe039822d057e412c0f742bf8562087415f82c700ea01cc06980d1096e0ce21bfca6105a6221219cc2b101a642f405b42c780ea005403980d301a20ac425b8029045a200c163853d0c820e643548475077607741bf42bf80ea005403980d301a20ac425b8029043a089415f410f802a0ac406980d100e601d454f810f096e00a2087c33900e6034c11284bf153e0874068810f057f055415f82f8897f0ac421dc6251122330a087c07500e62a7c0108339087642f4087444b928a20bc4bc85cb17cd043e15880d301a2112c3b8810f0d521ec4491444b81a602da21dc22d0c810ce603a82b101a6034454f84b70d1a0ce4266823d0086043c133892286730ac400a8a9f0b26074403a807301a6034462684b70b3608b43ce913f0b7a3d243ee81e50c2e40940bbc20700ea08b429e83cd090a20bc4a281b102ee112c19c417782ee3c6a14fc0d301a201cc03a822d0236135c3ee82d50052035c14240b785060a2c8a3829f016e301a16acacb011d0ae67cd9010855b294485b420b933610ea0d1c1a3059e0b5442741e580420044107806083af242c7aa40a78b1236e40538dfb1cbe075c640804b19e203342d785ea83af16246dc820b19e2075c72482ad014e37ec72f84f90b1236e40fa84eb15ae1ad435b86930c6e3ce415c81e4855b029c6fd8e5f0b1236e40fa84eb0aee1bd2105c03719e105b61db80cd14a501be026806e814f397c05385891b72176c6408201043a38942c48db91ca60a0c12882131209029e67885891b72176c6408201006213ac10e8e25044a15fc10a82ad0cf219fc33d8eed0ca218dc10584bf121a143c28685a90ab216e42d38e551dc20a6c2df8e531cba05b45d680a70752031c09145db843a38940eb85891b7239240ff84eb19e208542e7c577055916e636086791de226fc1ec9088833b13ac100819d0d8116be10c8e528b4f16246dc80370a7a0ea4066905c8b27166c1e1457f810a15fa2c4c43d1f3d15fe10e8e24887b10f42bdcb41050910f67298cf1087a085c01d8e24887b3e7c729827f1aa233c40b381d7087a0094458443d99e210f400687c8887b075c0668c8083af10f40eb807e887b00340ebce5f217a03440698db919e2394c2758219087a075a2bbcb970cfd10f6127843d05dd15d606886c686c722d41b140c1869a3c540604571907600842e242d78f621f945168d5e857b221416b82bd0f350b5e50482d713cd15a60da807500e614522aac2e921820b9a2a9c8250a8344b4892453783ee408a292c7351375))) (q (q (ReplayFast.packedGroup 6 0x149c1df80ef020205ac0fd82fc82d7319c2f34101877e0ea40808c2518d646843274101877e0ea48d08ba481df3b040778c5b194a30cc08086bf0d0213bc64b40ef9d8200cc8d0835080cf011c29e83a91032087411481af018e019c68f8deb1c3e05b46504067916603bc5728cd900ce012a077c8b318b22cec033c7870935011e29e8641103208741148221017206bc24283bb017605ac254804701022d5c5a281bd12c2410c625837d12a5011e10e8229008e02e40e4823f041e06f41cd80ef00ce0fe211fd11b22de112a0e9c28b03070a2411f8239089905ae1dd802920422d140698029204202a40e98ba308aa241c3008159037a2974145818282d305ac0b48cfd02ce356a129c99b0eaa116a0d7c1af036a147c80d41af835e08a42f881d3230d07de62583df12d22a7c8b941d3805202a458941af836a147c29e86412096406c05c81b5039203541dd8029079e4084874845d08aa1bfc5a28b7d08f201041d54189a20a20820a8c2c910fe2cfc15d413d80a60342092cccb1b4a085c79041158a6a1cf445a40d1824a045406881d3005208b443980690e3e293c0d885c110a611140a8813c824b074c0d7822d005225542ba8599005208b48749027024a110c0c48c7d06e1049618483fb09aa1364266913f0f5903460d781d30b3208b40148955024a0aac0fb85370ae603bc06980d108d9074e0d7802903a607dc5c3802908b9074e01480690452074a0ebc51b1b89074e1168a8d10e6293c3908a6b03620cec35586631432045c896813c827f27bc527887311ca286408b813e835f06bc01481d710e6074c52741d7805221cc0d782b103ae0b6438f8a8c83af00a44a941d385a6254a0d7c029045a08a4527806910e606c454388611f42054633186ab0b1e2a2a09fc1b1063233a409f40718f8a25b2026c02906f9012e2748150806332e46c28031217a3124066804b00662e9435f865300e2357c6b6803b009901c60258031217a312427480cd04061e2c31a8d3f0012087403886c8809b17746a5404b806213cc02683a9076214ec28e8d74806300c412d825e806334cc62480311abe07f4025819d84ce380a025c3b7197100c662482b11b0a32e4275804b03ae35c4129803082a318d40048150809b0134624822d033a361410181fb1abe34fc10e8cb91ada00346a580cd042e1f220ceccb91b0a15640ce873f1a7d06760268c49019a08b410e87bd00e3352c10b8d6c809b08b412d807e80630804026803100e2074c73883f3033a06bc33c861f17ee0d7212fd0bd1a6632e46b682191361075e2828d85052e019412f81ff040207bc6af8c4903ae0a4c12d89eb13010a5e10a821d1a95097e27585ce84b700a46c290bd1a6613ac0068d5f03fe096c1bb8d7109ee097c28790730b52156405e425f9b0a42f469984eb0e0a1af456b8cb884b742f46998d85005200346af81ff0b8236042d8897684b3003403f404b9a7e012c65c80cd0bd6094e10c8d6c841b094c05341ed8a960f720f2c015065d077671e8d21042a37ba0e5c59d15f90686789829503a1017e7cd884900be08320c2c531154e1e12088cf850551043e0878ec91d19043e76484071cfd039e06d875f0c0a018206dc2310a9a089a044c30b1316178c0448313063e276a06bc9bd0f9a0f5c4e040b783f207fc6c740ad8986142a055c22d20ce00a418a8a8306f90266279857b03b502565ee8900811f08b41f44083853608a4173407595aa1f72014c02900a708a40544029a17a014c0878029156233fc7238dc51cd6086412c917c80e700dc10a905c8053020c01490bd00a6043c0398ceb19ea32fc1bb803f19f601d46804073876e00a485e8053021e01cc6de83770072370485e8da91b8e14642b2841104a22142039c08300a6043c0fa80731676086471f4073810607d4014810f00e6380c1308e7506ee3a2203ac26113f501ce04181f5021e034c068807500e6380c127825f0ace357a041c029217a014c05b810f19a238246c58df71bfe0ddc70283b71c1601ce2b282610b5610442634029816e043c85e80831b1633441a980d301a201cc03a80c7011e00a470083ad0782468a047ccd1018e362c6f88215010a382427583b71fe9020e1a990bd021e034c068807300ea020c65f808f005233dc5d88ef10d6a1b0c5e8408f821e014c85e8083016e1b3c65f80d3045a337c6758cf305da084c047408386a642f4029810f01a6034403980750106391c6d481f50132031c01480951c4502660638e41075a0772041c353217a02dc08780d301a201cc03a808300520d4c361808d17a200dc35a86bf1de21a045d88e7b03ea1d6410c8e62811b00e40c240298a3e072404b8f3b131e00a480883bb06b6429a041d0bd021e034c068807300ea031c00a808d1b3638bc713821904b207d41db81a1015a020c0b3802901ae3502046d0bd016e043c063808d1cd636ec604809589d644d2046c21705da0232047c0db05f62422046c053016e034c11680db05f62672029c08d00a6072c05b80d301a201cc03a80e70052023c32e820f0131023e0e580d101a6039c014822d011e08a4088408f811e0f3c110869903da16fc1de90670f120792046c053039602dc06980d100e601d405580e7005202540468f6501ce08b406d82ff02223d2c0f6d04b0c82079624a83748223039c11687dd152e) (ReplayFast.packedGroup 6 0x7143ee82e703d60a3405583bd0a3a14e42718867074a04ca055c4f3012e08b401881c50f12023c055886b2236107c0598d6507de353a041d0bd04fe020c012808302ba09fc85e803b006204e46208c47184230ec27380ae8273020c0ae827f007600c409c814d196e352427680af876e021410b80ae829b09fc01d82790106057409c8be3030609fc01d82790106057409c8be3106a03343f887c90fb6142418287ef04561f8209cccaf1a8635ac04284e9019a1aca041c27f04f242f4279803b038a020c0a6819705b608ac48d813914f2069c0d48caf1ad61f0413180cd0a121fba0d4c16b062223ca0d3cf75209606b209ccc41188e308409c8c3a832f08c430685591fda31046578d6b019a0f8a0a6c22d012e08a488a82431ad5020e0a68171032e08b433a89d5010608a43ee4197856e30846578183995632a4176816a82e33dd459181ac82d724cc3ed414d8062093c09f82b7184232bc6558cb7196a13a42b281478bca105c09a413f845a14ec28e891714ed04e610b892e826b162c7b1872681e744b425740238046232c1168a450e3e28ac5ec86ab0cc6217c49a8135025a03cc08c8a3708a2290209ac029146d03ce1698445026a2b1a011c8cb027e08a40a689df01520b7442f81a9056208b45228a2b22961aac33185a9004603cc0a38279173e04e40978af11a9e3b8c0184139941e045c15881a9026a04e20a3cd29026b03dc51e40f390be0b745078117015224d4158822d148a28ac07981d907ce111451b813503c645ba09acf931b19008e42f89df05ba283c08b893503520ac41168a4522961aac34d8663028e03cc09a820103e60a442fc8022828f073449a8a3d01ee051a0a6c935049e217c46580f5027e073c7cf80811a5104fe465832322361c7c17089de81af069c11680d68267167c89540d389c2034a085c029070504260149150816b00a405a4035845a00d2083c4c90f5d04065e48bc681ff06dc21940ef838e2682070c19716a9037e29880fe81a713540e540998336153a04bc22d006a03847ba853881271ba445886a30f79019e2628abe808f08c401ac035012e011c381802901322e1481090e9217a034c5a28f410126019c13389ee812f014c01a40478452011c01a8097015200a42e08552812f13cc01a80290a3e02e404b81b5203602a414581071442015c03e4097806a13cc049c0290152408487480d30516019c5a24035817202641d48047018e03bc127803509e614d41c1915102023fb410e916f079100d6077851f0172026402381c90e0619d408483f7006a17bc2f88b4b02020b9a01ac7030282037c049903301321c0c0a080df012e0f1402383f7021208a4049855501de00ec1278b570216264488d803481bf011c381809907ee04240778b450452037c1734109808e04b2077c22901de011c171812c81df08a404c81c901de14d45ae91370a3e0724110821d02660abc1748625167a17545a28021081503be02388190706087c8a881011fda03ba080c1b901a903be10e8c0c81330264029853d170a026484e84f3005201a408080ef03320534178821d054e0a0c24c813e820300a48108b4481df011c04c85c1213a13cc01481c901a6408487483550516154a04cc047025a087c06a81b91f32011c1c1822101323cec2e48954813314f42aa8625194e14442cc8f4d04f62fa453f404782021174023810101de088422b8a6903c1011e023810108b9011e0238535020203bc10e82290442147c0e4816b021202644cd8456813316fc0b8809905062eea0b8c53521c6115c0e88721021e25a20b5c0290a6a147c0e482e7226e1ca408484e28203011c28f81c9020205ac29a8ca282d70404023862501de08741148221035e0c5483387892336164c0b581710972056454f89691e9a0fe489c833682e3164c3128eef02e200a44a64171a33611144a6837d03060dd400d8170830721f40fb416b808e040428f879d0c4a466c3c480ef043a2dd479d8b450042436425c81e0820303bc02382210f5217542f78f3b0c2617240f040ef845206bc080821d22362d140088f4701de45ba080c221043a011c07785d50202147c0e487a9189613cc65141018452011c0778f990aaa175410e8221035e147c0e48c4b09e63e7c5a090f10e463d3439084e3020216fc0b488e50213299c22b410184a6266c531837c81df00a48108b4521d242f406982290152011c10e8221017206bc033828b01de3d34080908b16c504062c98a1481df00a48108b45008e175410e822102b200a409e85c909720eec64e845c80cf07240778108808f087411481af0392206403380290152408406990e9168a011c60489d901de0a2a023c067005243a40699021008e190440c821d045208840d78445040e05ac17e810112e905ae5a280a9039227640b580ef85060bc41aa4067808e06bc1148641103208741108445040e019c07788b312ea05ac080c10112de25143118979114220bc58a85ff126a248c513893082d727640e98306820343844a286231e3e25e4450882f0d563edc58a8fb902321b844b989350bee108a077c1af05fa06bc023853d0c26019c3208819043a08a41108c4b22de060c4ec406780ce011c0d786410a7a206410e861301de0bf40408f0f12c2312a077c0470a7a1c0c1de8613041e019c0d783a909ca206410e80c703aa)) (q (ReplayFast.packedGroup 6 0x13cc00f90bd00763d1c007802b002200941158001986205740068001049e08c42ae855f010616fc4bd8051075206b43b6850503d60cac7f6802f1931020e304881701b621240cd8ad904ba32645738c2d18f6057c6474051846231142af855d186205742b685bf12f60b941d483bb18860a3c0288c39037e13e488a8c9918e22e7c64881170a2e0e32028c0010eb6092c64c8ae7005f30b463d8051191d00961168675012e009411487dd102e00bc61889d5154202ec0658b6505ba18c2017c8b1011600bc46185bf0105022e64c865b18f5020e6138c7918da1c6463a402f9162230c10b85e31852176461a401f84fe13cc017801f1e8e0044045880501060034055853d00d64152055c27f09e600bc00f8f47001e00ec0c08805015a43bc05585be815b00bc13f81810bde3d1c007803b100a15b42ae80ab902e089a045c51d026e234429f401f84fe00bc04184f3005a09e40e2803b1e8e003c0098181093e0eec2388805001a022c295855d0abe1714055801f01b603a4170876b129d007e089800d102e1d6c00f80d281572f8c23883a9001a05740558a2514f102ae12782e108ba44b41e580d90f31022e82585390462233c26d4083805e01a413f8024805f020c006803b045a00bc27982291e8e003c187806904fe1f7440b89d5045a13cc29d851d038a1e24047837d0706245c43580b31531020e01784f30076020c7a3800f011643bc11487dd102e275409f408b89e6020c017853b0a3a071413c803b034e00b40e68231079e0b8416d80ae810700ec01784f3005a09e412781c5045a05c415b808b02d629e418880828117343c6768d0d083a13a407e85650cb645d409581350c3202ac7d28694805f00ec04580c10aba157c200802f015a10840648f26815b071413f827909e60304295822d001a00ec04582410a66092c2af855d080200bc06984d51e8e003c01681cd01be0b8416e85b70f5207bc1958a790106062c2e38a35015a04e206fc22d001a1162069cb6b0416037a017c0c10aba022c2af840100760904116800d09aa14ac7a3800f09e600b413c827f038a0dcc1b8836301a6171c116800d0a66092c017824f045a00342998069056208ac1e7891b07760a34094810d0532020a045c0c1045a0034299808b04563fb2045c0c1045a022c3c2800d007609e40808505109104063c28533045a01a45a1810707760e542b684630a062a1411987c281170304116800d0a66022c53c8083065221dc4ac408b81160304116800d00d209fc0808af50fd626bc471811d129d04060458f47001e0304116800d02020dbc3c281c509e6151c13f8427023d03a6034834701d203343f5411f80d20642080c08b01820714279854704f209fc116800d0f0a0f4c2d0845901bf3cdc080408b81821e147a3800f102e14142b6822b01be022c64282e681170304116800d0a661e14282827900763d1c00788170ada08ac7f685c700260044016827f039a047c064822d0a6600340348139071e022c3328a85016642c44d788e31466058419680ac811708b4000800d0a660ea41588485077604bc23e80df0656050c04e8ced0e72022a0a1c8d311d206cc7dc413985621ed43f98129090a0c843f0812f85c21162094c0b30fd5047e1fd811f0ad90326060822d001a3d1c00788170a6600ec0168279039a110c811819905f229e4041822b0156092c1958143015a1fac07b87aa81833d1c007803b00d213cc13c81c5018219d406482290fba205c085837d1dc2141416e812910d60dd409784e30a5a1782097c4d90c8205fc08a412984e2042a08bc1df0689032627980c10cea071413c803b034e3d1c008800f005a00bc034827f049e08a43ee9115022e0f3c48d90110176147414682dd029e032429c84e31116219c09983a512c9045e11486750fba205c127919901960a3416e838111162c142df845d12c9032e33a87dd05ce04e40f78fbd0f06412a064c12f15e221c2060c1c504f200ec27981a7005a0734006823105c20b6c48d80af94f2003415880ab065a020c1888143015a1eac3f787bf0fe21f5c3f4812f0b22151454940ad800201a404e81ab071e33b410d80fd0d1e032c094818e8107204c3da402d84fe00c404182e1015200ec0168d6b196e311c6a48085042e13b4364402d810600ec27982e101520b742d4827f006209e412781c509ce00b46208adb187a308461d8565010a085c1768039015a003442883b7091e10446218ff502ca058c24980c9141a08dc42e40ad849e0ac411681a7131a265441c899f022e3a041f3402d810600ec279827f006209e40168caf195632a42b282ed195e16a4018824f015e45d465a8411118e32cc24982e50f5219d4055c00d02d500b613f803109ce020c01d84f305c202a416e85a9005a02ac7a3800f0f1a04e400682310ab21bac0a383b101823fbc056414789ea13dc0f783711a7104e611686750fba07bc40b906708f6412a016c02d09e6020c17082dd0b5209fc0188279038a3d1c01d81391236004412790971f7a0eec8589077222a353c4938d688273147417080a9001a08b433a87ad0af21f72055c27f0062139c6b1803b01563512057c4e7028d02ae04282170d91020e279803b01060034116867504521f7417380ab05362a8458240ab8106003413f90bd004a0e0c1be84f30cea09e4116803b049e) (ReplayFast.packedGroup 6 0x266c5ea8a1c833b101c08b4199843a246a0cbc197045a1e2489f85bf0b3218942f783eb20ce00d405c822701fa330c82b801b09161dba0cbd13f0c4a17bc1f58b85106d064605880810095063e158818316d100de67d8d59006e321c85e8dc117a21afc32986b51dda063c10e8e2d007e0854104867d22fa0c34733418f9ab200dc64390bd1b8216cc5ff8b3a831b157c0d0416582ca2092076c0ed21b9062e18f872a82bb06340ae4189999e0ba20c1c26d041905fe50485ab03ae1d120bbc267051613f45044171801245bc0c4416d8f0e224a066ca6713362dba042c44f0001012e6568d531aba13a40428c3f02da3c5435f86530ef2033402581fb1a6a08742ee8d40809713a40259045042e34d410e8d40810b42f404290bd1a4e08746a08cad042a05b40bb4085810a05c20bbc26722f905c685e8d2702da354c59d8219195905b61db8cac82d741d41e085510d8905a62c08030806700e4019803f184505760b488f082233c4c1ba850102210526158815d029200ba0b2c593056500be0ae82b10b262de4118802f153d058e00a8ca282bb0ac45bc888e823b057408e416188e615c20afc029025904763158fdd0cb2225c2e086090b360ddc08e415d845a00320a8d10d1d1d053e6fb81f51c8d05360fc8d98820f14d42968106828f04bc3168b1281ef03dc07c88ba828b015402b848a81570a040554143802a299209fc575025900ae01587dc82730b8c0f587dc825f02f422e412b9d1a370c1308e4480570b0c173400b882600ac0058d7e825311142e0912c824f1e746614121a2de0c7c527411d965e001a08cc401091a3c3c214846b01350346158887f06860aea017c229230e00a481090e9002a06d4158802f217a0344135851d1dae0d5477f40d1845a054429e402f911e461c1588029086e166c0908041005e03440c04113816603f2068c225017604f2017c0290b360484020814516fe03441dd802e821b140c63e41098f121a7a012c025001103f64b489c701fa29fc01481130c4604744428ac305a6163c18f86ab0d5a198c34d870b024e2aa42a29141099e2b040848abb08a20e0a084c0b9021223d444282d3021a00a408c81290c0a04ac5a48a1f07da40b422281fb1f4104a620f8029217202e4097412780520f3c2ab8385024e1d9447a4127910a0b4c2c786af0d4a2b0c1168f97157a1c9429e411d824e047431280fd14fe044c31180290252221447a8abb01720b4c2c781190d561a6c095811b167e287c81681e3025f00d4113412b910a0cc44fe87bb088a0ebc0964129823a29fc22885991111047e0da811e824f06d453f811f805245fa08ec0fd066220b41168a7f022604341c986ad0e161aac38d862300522b04284811f023a111409682e720a62aa42a2855a823b03f41168113066220b408683930d561c6c356870b15821424311811c823f1424198882d0c46111c08ec5b50bf2156a089c22d157d04360d88884820f44fc3b141018136174c1cf40fd8452298205bcb4713c209843b9408d81f602340148a76811b037c03f8377011a03f435a8ef1016e3824739846517620efc73d83e5212d03f606f90bd095a03a205bc0df217a023403f837701d203ec80883e5016e425c0f88e191c2e0f043fa887913720b4c16c82cd013a295454a89f122e223aa05bcd971bae11941df9097024d023607d807f217a037c074803909d20d3435a8ef306ee40441f29097011a02dc0ff81f91b220f047be88791b0e0b0416982cd168a286c52a822f13e1023684b808d03ea37fc70083c102ee26e207dc0df217a0edc074c6cf01d207c40ff8cda81d3332c0fc8cba81bf02a4114825881b3219c07740d39c060d346f58c590d623652005c4190015032e3048b1880e72554116905480df01bc040800880df0574037887b078e2132037c0f501ee27ca000c28900020a1201bc0690259002e20b80308013032c0048c41217a34a4005803701a6067201bc0091882002c85e8d291ad607fc0698d528017002462090bd1a5232bc01b8d6b09d6002c0fa8d37043a350c1a686bf0ca61b9c039400b801632bc0048c41217a34a46b580c7006a45346a1400b801201fc6204009995e01a46b5801501b234a427984e9019a2b5c1db86b50d7e1a44779864b01923e7c6a9812d049e080c3c5863500de34dc004800b1ac2087411286b31dc214146a1815d051a037c28e84e30ac208f411a8d4e81bf14146b183cf0e9a413443581a108be11842f884a881b335ac10081cd00d205b41db8d37043a1012069c0cb01a6032469440d3801a00d46a180c717a21afc3298073195d032e1db8cae819300047cf40c1805244da057c7b70a4a22c2056c51915ee3702033c067153102ae4428097901a03ec410408b89d22b5a042c7111a69020e02c8b0d00523dc2028c5ad0406421201dc41d09da41fa017c5570b9100b601e841d022d00ae20e841308323b0a012c9cf082a103c754401f805201da000c01f09e600b413c827f038a3d1c85e803b001e0044012800d0002022c015802f042e22c45f18217010a265c176843d18fe139c247402f9852196c61a402b98f2196c6364001838a09fc13c802d09e6007c85e803b1e8e003c0088025001a00ac127800105c200bc622892f00a2326420e834880a3059c1948c29186a10742b28116805f071413f8279005a)))) (q (q (q (ReplayFast.packedGroup 6 0xf404685310e86033422b403d809603fc00e8083217a00642ae8041005217d4030851f07ca08441bb86590abe02a401e8597109d00f6014804100ee015c04180a9007a20943908239054d00f60208077028a17d40548fdf12d2115c863810f050610a4379401d803242f4054815301fe42f400c804b0abe157401480150bfa0ddc05483e50bea013c0a6808d02e614ac2988743007a10741a7882d0d6a1a4400e821101320bac14585a300c611dc06f401da17a012c00c80a9029a10742fe803d069e1afc34080ff0aba02343a1882d01f600a42fa83e506ee19642af801501b603a40cd805510da0eec0708fbd0de2175c00e4055807a09dc0518632809f012c01485f506ee03fc00c90bd0cb2157c2ae80a900b2049c02a882d03c600a485e806902fa271c5308ac1009e1aac3448205039e0a2c4fe40558abe157407380e100aa0db41de81a281ff012c01480190461037e0a78da880ab157c2ae840107f6056c5aa404b89a6006411880350096212409e404b92a6006411882250106006405490bd025212c407380fc8033037c00c807f0e3e117400cc02900321e7407f401980aa057c85e828b04ce00a42fa80190dbe170c89f81c116aa27f422089228033006402a815f217a0a2c01485f5017a0ad4317855d1732070423b804a82bf00a432380ff845602f2073c6d90b0e07fc8b2409d84ae09bc692404b850e012c0c880b70d42107445e8921013a03a2051c0a302bd0156014804100ee051402a80830bea039a00cc0290bea0064020808300ee01540a280e78dee03fc073401d88fe00743048184803300a485e8377031e053411590110032412c7aa86470179063e85e815384ce0a2c4914151820606920a6c15102a607fc0a64173809605cc0ff81f91a4505ce69881f11a79059e01880a704aa02da0b2c22900fd057e67f81d722f9056e23584290ad904d63ba8183026a33320a9cbab1bdd02962c287d080cf06a403380a50f8d026e11082110ba2026a037c06f11e1051e412803680f301cc03c8186827f125c248896c826b095c65e41318c4a1e0404d412b877a00ec254412980f204f2092c18f0255048e22882e882330dc422883748213137c54c40a3842a054c37a407d9e420494109821919cd01b621a806d10e5007e00f807c814302f402386290142147c28e8cb10f1902860238629002a269432385c10a6a13cc0cc901106ee312c06140478452011c29a83d4808f028400c8f4b04520654098852d0c52005402340a1845240f200cc2290146006429683d480330f54112821d038e18a429a84e30e7a0e2459380190036042419e85f31eea028402e41098c5200ec2f940a389fe140c2df86290386148c1149067014604247848664821302f4006879c814708a42828b7281431274251815a813f00a44d840998abe157410e88dd042102460068029045a08a4320810b06fa1114821811f03b20ac407e875d18bd023e6e98d9d1b92372c0b58c5280cf027c05088b0807714cc016803b00ce051c17b40678a6614d4296802d002a17c4023c9a5017900ee2998231005b17c40178b130b8200b428e802f0a5a136426580150e3a01ca016c02f000a2e1401684c90a6a13cc01d8aa1104900ee39082cb05061694151812d027e413c04c8072805b00145c2801500762e1401680048077168c390402f82be2e140028015005e14b429a8ca308ae22340b2402f845a419c3c480350bde29f4002802f094e00a45c280150be20df47cc803b08ae164c159869f09e62694047851d06ea006c86c403b800a2e14216802d95420592002c1a7002a17c4002852d0a6a269401680bd005a17c4002852d002a14d44d284a30052042c22b888d0102042407e402d8be2001429680150a6a269422e912d006d00160168005025200da016c0050b82069c0af8122800b00b400285f1012100b60028b79034e08c2002c0471a0233fc2738197034e178c01d8cf9005a158c203804b00ce048c2d485831452129c389800508be0fc2033c4e700520204615824f026900ee0238197034e17c401d8067024500ee6798d01227e466c08c83f9009633ac16b803d0075019e2538469008e33cc01a8b8509261b0c3d9402d9a0233cc67c82750ac600b2023c5f1008e466c22e81a70be2011c8cd806703561e2407e80a3005204261d286d881d700a41af837c814700d42f78a7d094e00542f880810dee2d5c08d8aa114d204642d290970d3e011466a40678be2011c8cd80670123047c5894067834e04ba023c0a316f2115c0d38047227e164c04884a116f2069c7e68109046213cc3c483f5002a023c0338b410db1024625081a70be217bc07589f5130e02843ea81b50122172422440eb8f1205cc7e28315048e0b5a051c4570b2644fc0d387890be2178c051808102ce05cc16b831501d5059e040804b0b5206b40b388be832f17c458940a388ae44fc2f885e3049e06bc08c80a31cda399419b85630072045a051c5f108ae44fc0d78119049e069c0518273032e23c405087b8832f027405287f88147178c01a8b850146065c0528317042e295c2038e2a814723c445880a3062e085c7158563033906be12785a90bc6012c0d68167076e23c20d6c58d1cd906ae09182b6835323c41ed88b0834f069c294852f002a17bc2b6899b17aa115a0d3c0370a5214bc00a85ef0ada) (ReplayFast.packedGroup 6 0x1cc4a9800f14fe152c03f908d03da0f3c0b0846f0eb900462a5802b079e3efc11183d100ca3b84115881705860154043816100fe1d742128a230375003e0158187002a14a4297800f088a235c896400f8056061c039854b0c4e14bc29489530192003c03d80110096079422a84ae80970f3c06c82ac802314bc2948627002a174c2b68b4b07ba1d541158076801f00ac0c380730a96189c297852912a6032400a800f0022174c2b688b5164e1d54229807f095d00460088073026e0f3a015c02b009608b401a8229011a1f7409c85031542412a015c04b012208b401a801d045202343ee80c9015200ac2df853d075202ec1dd91991fda26c403e81e712a60804047402b845a00d4114808d0fba3efc02580b90152180c3048817053600ac00d82e30b2a3e6417f824d09160002025c01d045202a4046822d006a1f7404282e7012a466414980c9009502561168035003a08a404687dd010a0b9c06380a90192024404a824f012e2ccc88d845d0bd1025e1498035045a42c417c919102aa137429e4085812a02441168035003a08a404687dd03c602a415882dd010a32743d4904b0e2e025c2688a4a812f4384527842b06650216116808d006a08a43ee809505ba024406480a9045a16a400a80fd012e135427a904b20ce1e0c07e824f006a02147878033087e1d747e18402812f07bc37b80010caa02ca04ac095003a08a4064822d006a02343ee82e30526024418d800905de212c07b80fc812b0204048c229017202a48a8408d845202a48c380c9003a08a411280a9011a45bc52788e5063a26c2046c01d12a5017e00580fc809700d43b28557123602347ba911b20222124282805f01220ed44d8807d14ee0054025895320da1894546409187723014486408d806a1d9429e83a91ebe3e640178463077213ec4954063819200344a9903d136208c41e780c520223d7c2ab833f067a0eec28e839700c6013c04684630772087445940638a6a03640a0867300c502367e3901b03d201f416f824280eb1c7c050400d803a0032037c9e910c900be525864513b1008e19b8094803b00bc037801d004600a40968075011a0eec1d28091093e177c11480fd1496223c19b4091823e04aa046c0750c12182c0148023025a01bc00e83a506b2024404683bc812300a4116802f00ea008c096806f0c020e9430480990bbe047c1148a4b182603f417e816e80eb00a4011812d00de01d404880291f320e9423f409180ea00a400e837d004604b4017822d00de190438783bd08ae0d7c046cfbd016a06d45ab811280eb00a400e8023025a00bc03783bb1f320e94241811f095101be014801d06fa008c3ce913f025a1144116802f0c8200d438f811f00de007401a822d07761d343ee406f845a3e6417f87dd14963e147af80fd07ea040c0b7402f805e005400e852d0a6a008c651402f80de08a4017406f81220072017c023005204b4011802f08ae00742968535002a01d4046806f06ca138c39e87210266020405982bc811b00a41d2407580520e94011802f021e03f2037c01d0a5a14d4060827c804b11442e0401d804600a40968023045a14f4017801d0c4a05042de401d845a115c07581e1045a14f40118025170a00bc3c48029006a01bc1348c1301fa1d7404680ed003a00f2037c22d09e60e4429d851d111e06040ae40259f3e08b429e80230f1200d422482d104ce3f3404040238452047c0128029019200d411680230a6a14b403785f106fa3e6406c8f3f0fba046c07e88a3010205c4004916f01f2025a037c025229e008c29a8029006a08b43ee806f10ce0df2037c22d004a453c01480350fba008c2968535002a04c40c482e703d6138c09983a50215008e0148383004a036c01a811f01ba008c59f80c900ea009401a811f01b60374011811b167e01bc22b8a69005203245ab909701fa0e9448b84b280df009406d8035023e03740118b3f023608b42f8802a80470ac417490e1193a02042428a7d114601bc00480b110220ccc01186af0cd61a7447a88bf01f2207206ec22d0f12047c0128029019217bc2ea85d307060374451812307ea121c0b78c0512d1037601280db167e00a41c185ef0ba6182c08f80c9006a121c22b8a690772129206dc025006a0b8c08d8029045a0df477087dc80eb08b43c98074812300a48a24025823e036c012822d01221904014838306fa1c3c08940db89520096116853d209600a406482b1006a0df41c18445004a0eec11490b1079e292c07e8c5f22de0194435811910ea037403e81e704022502012c029045a14f41be809101b6412c0648035045200941dc891281b700a41be8103045a14f401480c9090a0244825803505fa08a4012d0b1149645bc3c980651ebe046401280fc819b00544fc40cb943a00da016c02d028102de46c81ff03fa30ca002c0050be5019e0d480670149026e04d8378814702dc0b3809d84da027204dc01906f901c609f8070813313cc5b2408d890e42c488d4085845a046c3ee9179010a044a03bc72105ce00da034c95313de073c4d840638136089a030cc831cc6389c735816b1cc101660c18bda80af1804065405189ce014202ac5210605013e0b280a8803b067c00e404b8a5a045201ec1051dfd00760c983a080330064054804b0052005407f855d0abe0074020808307ca17d4030851f0422)) (q (ReplayFast.packedGroup 6 0x2c28e853f09e6001400680071dc208ac00b8c13004e0a0c11c917900ee292a013c00d0a3a14fc2798069076e27d200bc00b0a3a14fc2798ee1045600141168977002e45e44914017801a01dc049816d0ddd002e00a800d0a5e189c294800b0a96003c003806510ce2c9a007c0190009002e002800d00160064003400b800a14bc56988670ad9001600a800d001600140078bd5001a0524065400f800a005c0068b99001642f400785c10516099c025400f802e0144116800f1fba3dc200bc38300a1003e028800116460034005837500b604b2002c00d025a42f402880010016001483c800d0b82003c2558071009e0994371891900fa0a2a007c001045a00344cc88fd09560122002c051000208b42ae8015001a178c297862717aa003c1b085490e7a15842008389000a004485e828304a228240338999015a17ec7ec803f022e05e468e400f8aba189c005805100020034096805b06ea135428085bf0202013c00b400b80a200541b2800b0aba1d02005c05106be003438a8001001e12ac038800b004e08ac0bb4027a0f208b4006804500922464525802707fe3bbc249404991f202bc68540279232292c01383fe808b01f4096400b80a200042559079002a13cc29f851d0092002c1ff804500e50126279853f0a3a005e48b8a98801f003c85e8010801f0144006800f051608b4556400f801a2e6438a800f04ce20ac0a3400f801a2e6402880010e2a0d7c1b3822d0f1e00541c18109104a005c44340018abe157429585330a620054006809b000201240ed800f043a08ac282806501de3b842718223052a015c2b7811100d6022441283bb04a22f740878aaa801f14ac2988015000201242af855d0a66026c006800706ee02141c4878514ce076c50e8037066a003c41240858136003400383770a5614c411680150002157c2ae81db010a0d9445a84e30ade2ab405180f0810b026c006800706ee14ac2988015000201240ed83a90116028c1c58084811708b4006809b000e0ddc5564001845a14c4000800d000e026c1bb8043155a0a2a042c33512ee380c05640018136157c2ae8531001a1414770829505060e44000407d845a2e647ae4051845a003417b4049801a26b201ccdb7001a01f401c85350a5a36a400a80a70506094465190628073021401c800d1b52029c03e808d077636bc65e808b0d6a1adc7788637069636243ad8dad00a20f043808c4f00923d0a046c039014e36d420b8a7e810b00e40538d25083a003414380a313d900e60428db5007219040068da9014e16b4046808f05062822047c00d04a1023603e808d0776029c00e800d007200947a78db1080e0f3c2a1408d814e00346928287014610744fe4085814e105c0068da9007216b400e802b1581020e00685c1158101f603e8039001a020c00e853d197a0214478825105060292042c00d029236a2041c07d14ed00e601c807d876e32f201cc039001a36a403e80190456034203ec559001a36a46278203174a1adc31b807c807332f42af855d075215640068da90072022c35b8637010a080c0fc8c4f1b1200646d985b1176613d426087850802029c1c38083013a05ea042c55900fb12ec2d680a680972094025407b9e6e116c01b40779712461c5c4807b0462003400380651dc207ac10e807700fa28842a68085010e115c1d28f1306be206c046853103190236046884112c626f2046c3b903463b2408440878a9a1b7c093408588aa117436f919a80fb088c003407b801a2e6403d800d002a2e2411180c50ea63f141934077885e11545c49137046210bc0038f85171244dc118811d00ed01ee0db8b8901aa005403d862d0c5218bc19f8077010e0dec0a5807d07c2306a03ecfc5017a190416889ee80f700343af4077885e115a03ac533003a0034050860c801f2e64007407381ca12047a4406d803a02f2034c0b70e5d018e07c8168801f0204007404f8a260ffc072800a80970e2c01b40319dc2417c1f5402b846200264e38a7f005623d400487fd157e00c45618749157a14f41ec8f5f155100c61708074801300ac040888511ea27f407a80090646271a015c00d0e190046006812c801f1b540558030801b00344d8800f00960044027802b00fe018c298852b0192157c5da912d178608744184063872a152c015807f077614c429980c9002a07b422e845500c601a41dc821d1e760bd458d406980da2002031d011019200541b48a6f0c26079a027c02b00fe003c02583bb002214c429580c9002a254c027845d04a618ac2ae856d00c61d7453f406381c211cc376404f801e00444a989b10a6214ac00a855f16d603240158077225a08745e1404b8022013c2af800f0a6214ac29983a9019200ac15889b1151e012c10e806300d2293c0be831f00e60b0c16e85c7151a1b5c53f407392a60ac45478a4f063e18740be801505ce1d5459a85c706ae3ee42dd844514fe106c439813b0fd901a6115801080c71d6c4d889ef00d20c94047404b8056012c4a980c908ba01da025c00f002214cc54789531362013c064804b05c20482025c00f002214cc54789531362013c06489ef064a45ba008c02b00c6003e01581870abe00ac53f800f1646061c039895301920044025807f08aa290a025c0c90056061c0398953001e2c8c53f801100962a4403bc07f01e5012e064802b030e) (ReplayFast.packedGroup 5 0xeec01b805b024a060c01c80ad04ae37a4206808280b742f400685c1141202b402d8219133100de01f800d0b8200dc5f8817f001a2fc4208813516a2075a032d0bd001a00fc00083cf04a2010201fc067007e09241228001001a01343208065003d00fe006803f0259019e02a805f00021b940364065807619ca02ac00d00a9018602683bb20b5016e3a2883d169d0136000804d000214f4000800d00b6007a02fc001003d001e00380be8013001c004402b800e00aa02dc0070141015e003812e802b00541b14055800e0bda029c01519a9014600383a2809b001c0c3404b802a2322024c0070d750116003860c8087001c3264041800e251a01fc0070be900f60038542806b001c2184033800e40f2018c007202500be00a873c803f001c118401d8fda001e006801d000e254a007c4550259002e768875e800f002c0da800722fd002e003822d003e00d40078c4b001613cc38f90f50fb9003e00f81c7003a08b4086871f001e44fc08386250f3a00c403c400f800e007c007801d1fda304a007c01d00163e7c38f8fed001d00b6003807e800b207c0024029951229fc2448a8e802f00346258001002e093c1188029043e088401686870066254c06780c300ea02f41dd85fd0e1a0bf4069885a805b003400b8001064d00a6006800110920c9a00bc007002e003400e80279896254a00bc00d002e007e003812d003a117200bc007226e007c7708f99045200f42b5801d2236005a00fc00d000e44dc7cc803d009a26c4472801f06520c745478b85149d007e00380179826254a007c4f30cea00d40e28007045a043400587ad0a7a293c28e83a90eb6254c03082d310e5002e01683c2800f014c00380190b81001e0058029000e150402140078052002c1168007013d002e0058b85111d001e1218006801704f4808805b003e01042ab822d003214f405d805e800f33fc01a81d6800b257c01b4001800a000404d400580a200342af8b128003005c0078001001600140068377000e035c116802709562e64167817d090a2b4c2ae855f0ada1e5c2e3818b1f72202455b83d71549009e0078001001a001400b8377000e21ac1168109153a10fc0878203109d003e00680172332003c003402380ee020200bc005003200fc2a5800b000a08b4006855f008a141403284b11f363b843ad822b043a021c21681a10a6213cc02a801700ee00bc60988630045005e7cd8505001a157c77081a109e614c4116875b00160194043917904ce009c00b4045801a001a01fc55f001a0014003800b000241e408e83cf1dc2087428e853f09e600fc127826705a2094403b90b105420ff441d403f8002))) (q (q (ReplayFast.packedGroup 4 0x4c22b80548027013429a852d001a058a007c04d0002003400f800f1ebe011a007c04d00360034009802d001d004e009804d1ebe0ef4000904b0a3a14e4880809b09e600647c2801680471e446f2401b9ebe002a009c02300263d1c026849d00021904011801b1e9e0fe400682870009008e026849d0002412c011802b005a3d7c880402b8022008e026849d093e000432080231e92412c1dd800d08ae115489f879d09060e740ab8b451506026a010c00d0515006e02683bb037a1274000904b001a004c010801b0096014c2798609000a08ec33040238bbe05647a4806108fd00160138005001640441af8457004e002c000853d2022008c1af86411ebe0f3c1fa83bb016600aa011c0050016008c8084027805a017c0058001001a412c01b862d227e466c15c897d0a3a14e42798026806f00044d88a8b151e00b44f7800d151a15f47cf89531896142410e81dc8017000401980070002002c82580050062010c01e804900c6418408c809a80630004036400b80020102003c001009a01d4019400580aa0034096800d0b8200fc00090bd000a00c402080ad000e0162002d0bd007e001410e804d22b63d7c1e783bb1e760004006801f001619cc320804f02a225a2002c00d0b82000401b89d300a2456c0024037809a019485e803f001a) (ReplayFast.packedGroup 3 0x2600480010026206427990f5209614e428e800f079e2a0a007c09b001242f422a80108013004c00086410042003400480130036115c3ce800f00be45c4254913f009a1bdc5ab801706ee1b3200bc05f0c5a330c00b401b8012006600685c10061002600783f508aa002479b802d0026017c006807b0e0e093c007804d0752000400c81b70ebe141c141828b0c0a038c00d83ff070e01bc0ba80170bf6017410c81430069006e02f800d0ebe1814026802d0a0e06dc1278013001e0ea40008029004605d400b805d028600ca00cc4a902060062004c05f0026003c0009171001212a41ff401987fe008a009c04d00ea)) (q (ReplayFast.packedGroup 2 0x45c4006803100590036000800d00ae04b2005c45100ad001e002800d004a00c2001c04d008a00347a58195009a18a429a803b000a03340018006801300140268009008a013400280090a5a14d4005801106d200bc1b5800f0c52155c00a4011a022002a007d15b00150026005915b004d001600480130009) (ReplayFast.packedGroup 1 0xe00045458003151e186c0198005009a3d7c0048003151e2a24472876900390016002800d13620004005400d80320152004c00900be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27456 : (runProg 6 (evenMask 217) (s27456,get4 s27456 0) p27456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h34 h36 h40 h48 h70 h76 h84 h86 h87 h88 h94 h98 h104 h106 h112 h116 h118 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s27456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4894 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,(R Z5571 u106 106),Z986,Z986⟩,⟨Z2139,Z6659,Z2139,Z2139⟩,⟨(R u127 Z3248 127),Z7335,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5029 u76 76) u106 106),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1335 u94 94),(R (R Z5771 u36 36) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2345,(R Z6817 u122 122),Z2345,Z2345⟩,⟨Z3496,(R Z7675 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z483,Z5191,Z483,Z483⟩,⟨(R Z1499 u95 95),(R Z6032 u70 70),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2634 113),(R (R Z6981 u70 70) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3794⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5330 u36 36) u86 86),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6252 u94 94),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2984,(R Z7166 u122 122),Z2984,Z2984⟩,(R (R Z4606 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4923 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u87 Z1159 87) 88),(R (R Z5639 u48 48) u112 112),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨Z2191,(R Z6713 u70 70),Z2191,Z2191⟩,⟨(R u63 Z3271 63),(R (R Z7396 u116 116) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z263,(R (R (R Z5069 u48 48) u84 84) u112 112),Z263,Z263⟩,⟨Z1382,(R (R Z5811 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2384,(R Z6878 u116 116),Z2384,Z2384⟩,⟨Z3595,(R Z7723 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5228 u84 84) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R Z6079 u70 70),Z1516,Z1516⟩,⟨(R u113 Z2738 113),(R (R (R Z7035 u70 70) u116 116) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3866⟩,⟨⟨(R u79 Z753 79),(R Z5362 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1919,(R Z6408 u94 94),Z1919,Z1919⟩,⟨(R u127 Z3061 127),Z7197,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4716 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1268,(R (R Z5694 u48 48) u112 112),Z1268,Z1268⟩,⟨Z2240,(R Z6737 u94 94),Z2240,Z2240⟩,⟨Z3327,Z7570,Z3327,Z3327⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z5114,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1402,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1402,Z1402⟩,⟨(R u49 Z2515 49),(R (R Z6906 u70 70) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3642,(R (R Z7841 u116 116) u122 122),Z3642,Z3642⟩⟩,⟨⟨Z618,(R Z5262 u84 84),Z618,Z618⟩,⟨(R (R Z1655 u94 94) u95 95),Z6136,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u118 (R Z2805 u86 86) 118),Z7070,(R u118 (R Z2805 u86 86) 118),(R u118 (R Z2805 u86 86) 118)⟩,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1978 40),(R Z6504 u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7233,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R Z4775 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5001 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1297,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1297,Z1297⟩,⟨Z2300,Z6767,Z2300,Z2300⟩,⟨Z3433,(R Z7634 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z437 65),(R Z5148 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1433,Z5968,Z1433,Z1433⟩,⟨(R u113 Z2538 113),(R Z6940 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3719⟩,⟨⟨Z678,(R Z5284 u84 84),Z678,Z678⟩,⟨Z1797,Z6199,Z1797,Z1797⟩,⟨Z2912,(R Z7119 u94 94),Z2912,Z2912⟩,(R (R (R Z4298 u48 48) u86 86) u112 112)⟩,⟨⟨(R Z915 u86 86),Z5531,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6588,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3175,Z7279,Z3175,Z3175⟩,(R Z4849 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4900 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1044 u23 23),(R (R Z5582 u48 48) u112 112),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u34 Z2145 34),(R Z6672 u122 122),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3253 127),(R Z7340 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5779 u36 36) u48 48) u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2354,Z6825,Z2354,Z2354⟩,⟨Z3510,(R Z7681 u122 122),Z3510,Z3510⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5196 u84 84) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1504,(R Z6040 u70 70),Z1504,Z1504⟩,⟨Z2665,(R (R Z6987 u70 70) u94 94),Z2665,Z2665⟩,Z3828⟩,⟨⟨(R u15 Z731 15),(R Z5337 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1874,Z6276,Z1874,Z1874⟩,⟨Z2989,Z7175,Z2989,Z2989⟩,(R (R Z4634 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4928 u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1216 87) 88),(R Z5656 u106 106),(R u88 (R u87 Z1216 87) 88),(R u88 (R u87 Z1216 87) 88)⟩,⟨Z2218,(R Z6718 u70 70),Z2218,Z2218⟩,⟨(R u127 Z3294 127),Z7425,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z269,(R Z5077 u86 86),Z269,Z269⟩,⟨(R Z1389 u95 95),(R (R (R Z5819 u48 48) u106 106) u112 112),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6886 u70 70),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3615,(R (R Z7729 u94 94) u122 122),Z3615,Z3615⟩⟩,⟨⟨Z567,(R (R Z5237 u36 36) u84 84),Z567,Z567⟩,⟨Z1520,(R Z6087 u70 70),Z1520,Z1520⟩,⟨(R u118 Z2781 118),(R Z7042 u94 94),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3875⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1924,(R Z6440 u116 116),Z1924,Z1924⟩,⟨Z3071,Z7215,Z3071,Z3071⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4968 u76 76),Z88,Z88⟩,⟨Z1285,Z5706,Z1285,Z1285⟩,⟨Z2246,(R Z6747 u122 122),Z2246,Z2246⟩,⟨Z3357,(R Z7577 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u40 Z357 40),(R Z5131 u106 106),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1406,(R (R Z5863 u48 48) u112 112),Z1406,Z1406⟩,⟨(R u113 Z2525 113),(R Z6913 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3649⟩,⟨⟨(R u79 Z645 79),(R Z5267 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),Z6152,(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,⟨(R u127 Z2837 127),(R Z7079 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4142⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5400 u86 86) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,(R Z6515 u94 94),Z2015,Z2015⟩,⟨(R u63 Z3127 63),(R Z7239 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4789 u36 36) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5008 u48 48) u76 76) u112 112),Z141,Z141⟩,⟨Z1301,(R (R Z5743 u48 48) u112 112),Z1301,Z1301⟩,⟨Z2326,(R Z6776 u116 116),Z2326,Z2326⟩,⟨Z3452,(R Z7639 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z447 65),(R Z5156 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5988 u94 94),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R (R Z6945 u70 70) u122 122),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3733⟩,⟨⟨Z689,(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),Z689,Z689⟩,⟨Z1808,Z6211,Z1808,Z1808⟩,⟨(R u49 Z2932 49),(R Z7124 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4408 u48 48) u112 112)⟩,⟨⟨Z941,(R (R Z5538 u48 48) u112 112),Z941,Z941⟩,⟨Z2086,(R Z6600 u122 122),Z2086,Z2086⟩,⟨(R Z3199 u54 54),(R Z7286 u122 122),(R Z3199 u54 54),(R Z3199 u54 54)⟩,(R Z4860 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4910 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1074 u86 86),(R Z5598 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u34 Z2150 34),(R Z6687 u122 122),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u127 Z3258 127),(R Z7349 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1366,Z5791,Z1366,Z1366⟩,⟨Z2365,(R Z6831 u94 94),Z2365,Z2365⟩,⟨Z3553,(R Z7700 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1508,(R Z6052 u70 70),Z1508,Z1508⟩,⟨(R Z2672 u36 36),(R Z7012 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3832⟩,⟨⟨(R u79 Z742 79),(R (R Z5345 u86 86) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u33 33),Z6300,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u63 Z3025 63),Z7180,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R (R Z4660 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4935 u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5662,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2225,(R Z6727 u70 70),Z2225,Z2225⟩,⟨(R Z3316 u112 112),(R Z7433 u122 122),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z273,(R (R (R Z5084 u48 48) u86 86) u112 112),Z273,Z273⟩,⟨Z1394,(R (R Z5828 u48 48) u112 112),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6895 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3619,Z7804,Z3619,Z3619⟩⟩,⟨⟨Z581,(R Z5247 u84 84),Z581,Z581⟩,⟨Z1606,(R (R Z6099 u70 70) u122 122),Z1606,Z1606⟩,⟨(R u118 Z2791 118),(R Z7050 u116 116),(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3882⟩,⟨⟨(R u15 Z764 15),(R (R (R (R Z5378 u36 36) u48 48) u86 86) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u34 Z1931 34),Z6464,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z3091,Z7221,Z3091,Z3091⟩,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4980 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1289,(R Z5715 u36 36),Z1289,Z1289⟩,⟨Z2276,Z6752,Z2276,Z2276⟩,⟨Z3378,(R (R Z7585 u94 94) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u88 Z385 88),Z5137,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1410,(R (R Z5870 u48 48) u112 112),Z1410,Z1410⟩,⟨(R u113 Z2529 113),(R Z6920 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3689⟩,⟨⟨(R u79 Z656 79),(R (R Z5272 u36 36) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z6160 u116 116),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z7106 u122 122),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,(R (R (R Z4238 u48 48) u84 84) u112 112)⟩,⟨⟨Z877,(R (R (R Z5408 u48 48) u86 86) u112 112),Z877,Z877⟩,⟨(R Z2028 u104 104),(R (R Z6524 u94 94) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3152 127),(R Z7244 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4817⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5014 u36 36) u76 76) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1305,Z5751,Z1305,Z1305⟩,⟨Z2330,(R Z6782 u94 94),Z2330,Z2330⟩,⟨Z3462,Z7655,Z3462,Z3462⟩⟩,⟨⟨Z455,(R (R Z5161 u48 48) u112 112),Z455,Z455⟩,⟨Z1490,Z6011,Z1490,Z1490⟩,⟨(R u49 (R u34 Z2551 34) 49),(R (R Z6970 u70 70) u122 122),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3741⟩,⟨⟨Z694,(R Z5302 u84 84),Z694,Z694⟩,⟨Z1814,Z6219,Z1814,Z1814⟩,⟨(R u113 Z2956 113),(R Z7144 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4480⟩,⟨⟨Z972,Z5551,Z972,Z972⟩,⟨(R Z2108 u33 33),Z6615,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u118 Z3217 118),Z7295,(R u118 Z3217 118),(R u118 Z3217 118)⟩,(R Z4866 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4914 u76 76) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,(R (R (R Z5613 u36 36) u48 48) u112 112),Z1093,Z1093⟩,⟨(R u34 Z2154 34),(R Z6699 u122 122),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u63 Z3265 63),(R Z7374 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z244 u70 70),(R Z5062 u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1375,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1375,Z1375⟩,⟨(R Z2369 u48 48),(R (R Z6838 u94 94) u122 122),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3572,(R (R Z7711 u94 94) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z519 15),(R Z5222 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1512,(R Z6067 u70 70),Z1512,Z1512⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7026 u70 70) u122 122),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3854⟩,⟨⟨(R u79 Z747 79),(R Z5354 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1906,Z6335,Z1906,Z1906⟩,⟨(R u127 Z3050 127),(R Z7187 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4694 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4940 u76 76) u86 86),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1262,(R Z5671 u36 36),Z1262,Z1262⟩,⟨Z2235,Z6732,Z2235,Z2235⟩,⟨Z3322,(R (R Z7443 u94 94) u122 122),Z3322,Z3322⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z5104,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1398,(R Z5838 u106 106),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6900 u70 70) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3635,Z7833,Z3635,Z3635⟩⟩,⟨⟨Z588,(R (R Z5258 u36 36) u84 84),Z588,Z588⟩,⟨(R Z1630 u24 24),Z6111,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z7059,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,(R Z4024 u106 106)⟩,⟨⟨(R u79 Z792 79),(R Z5382 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u34 Z1942 34),(R Z6492 u122 122),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z3116,(R Z7226 u122 122),Z3116,Z3116⟩,(R (R Z4764 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4989 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1293,(R (R Z5721 u48 48) u112 112),Z1293,Z1293⟩,⟨(R (R Z2292 u76 76) u106 106),Z6760,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3417,Z7618,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5144 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,(R Z5956 u70 70),Z1414,Z1414⟩,⟨(R u113 Z2534 113),(R Z6928 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3703⟩,⟨⟨(R u79 Z660 79),(R (R Z5276 u36 36) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6175,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2859,Z7113,Z2859,Z2859⟩,(R Z4284 u86 86)⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5517 u48 48) u112 112),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u40 Z2040 40),Z6572,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3163 127),Z7267,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4838⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5021 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1316,(R (R (R Z5764 u36 36) u48 48) u112 112),Z1316,Z1316⟩,⟨Z2341,(R Z6792 u122 122),Z2341,Z2341⟩,⟨Z3488,Z7663,Z3488,Z3488⟩⟩,⟨⟨Z475,(R (R Z5183 u48 48) u112 112),Z475,Z475⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z6019 u116 116),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2598 49),(R Z6976 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3765⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R (R Z5309 u48 48) u84 84) u112 112),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z6231 u122 122),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2976,Z7159,Z2976,Z2976⟩,(R (R Z4538 u48 48) u112 112)⟩,⟨⟨Z979,Z5561,Z979,Z979⟩,⟨(R Z2133 u106 106),(R Z6625 u122 122),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3241 63),(R Z7321 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z4872 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4896,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z990,(R (R Z5573 u48 48) u112 112),Z990,Z990⟩,⟨(R u34 Z2141 34),Z6660,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z3249 127),Z7337,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z194,(R (R (R Z5032 u48 48) u76 76) u112 112),Z194,Z194⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5772 u36 36) u106 106),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2347,(R Z6818 u94 94),Z2347,Z2347⟩,⟨Z3498,(R Z7677 u122 122),Z3498,Z3498⟩⟩,⟨⟨Z484,Z5192,Z484,Z484⟩,⟨Z1501,(R Z6035 u70 70),Z1501,Z1501⟩,⟨(R u113 Z2635 113),(R (R Z6983 u70 70) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3797⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5331 u86 86),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z6260,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2986,(R Z7169 u122 122),Z2986,Z2986⟩,(R (R Z4608 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4924 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u87 Z1161 87) 88),(R (R Z5643 u48 48) u112 112),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨Z2212,(R Z6714 u70 70),Z2212,Z2212⟩,⟨(R u63 Z3273 63),Z7411,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z266,(R Z5072 u84 84),Z266,Z266⟩,⟨Z1383,(R (R Z5812 u48 48) u112 112),Z1383,Z1383⟩,⟨Z2394,(R Z6880 u122 122),Z2394,Z2394⟩,⟨Z3596,(R (R Z7724 u94 94) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1517,(R Z6080 u70 70),Z1517,Z1517⟩,⟨(R u113 Z2743 113),Z7037,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3868⟩,⟨⟨(R u79 Z755 79),(R (R Z5363 u36 36) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1920,Z6416,Z1920,Z1920⟩,⟨(R u127 Z3062 127),Z7198,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4718 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4950 u76 76) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1274,(R (R Z5698 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2241,Z6742,Z2241,Z2241⟩,⟨Z3328,Z7573,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z344 79),Z5127,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1403,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1403,Z1403⟩,⟨(R u49 Z2518 49),(R Z6909 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3644,(R Z7845 u122 122),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z621 15),(R Z5263 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6139,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R Z7071 u94 94),Z2806,Z2806⟩,(R (R (R Z4108 u48 48) u76 76) u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5397 u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1980 40),(R Z6511 u94 94),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z3122 u116 116),Z7234,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R (R (R Z4780 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5002 u36 36) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1298,(R Z5736 u106 106),Z1298,Z1298⟩,⟨Z2312,(R Z6768 u94 94),Z2312,Z2312⟩,⟨Z3434,(R Z7635 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5150 u36 36) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5980,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2540 113),(R Z6941 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3722⟩,⟨⟨Z679,(R Z5286 u84 84),Z679,Z679⟩,⟨Z1798,Z6200,Z1798,Z1798⟩,⟨(R u49 Z2920 49),(R Z7120 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R (R Z4300 u48 48) u86 86) u112 112)⟩,⟨⟨Z917,(R Z5532 u36 36),Z917,Z917⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R Z6591 u116 116),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨Z3177,(R Z7282 u122 122),Z3177,Z3177⟩,(R (R Z4855 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4903,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1046 u23 23),(R (R Z5583 u48 48) u112 112),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2146,Z6675,Z2146,Z2146⟩,⟨(R u127 Z3254 127),(R Z7342 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R Z5783 u36 36) u48 48) u112 112),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2355,(R Z6826 u116 116),Z2355,Z2355⟩,⟨Z3517,(R Z7682 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5197 u84 84) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1505,(R Z6043 u70 70),Z1505,Z1505⟩,⟨(R Z2668 u36 36),(R (R Z6988 u70 70) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3829⟩,⟨⟨(R u15 Z737 15),(R Z5339 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1879,Z6280,Z1879,Z1879⟩,⟨Z2990,Z7176,Z2990,Z2990⟩,(R (R Z4636 u48 48) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z4929 u76 76) u84 84),Z35,Z35⟩,⟨(R u88 (R u87 Z1217 87) 88),(R (R Z5659 u48 48) u112 112),(R u88 (R u87 Z1217 87) 88),(R u88 (R u87 Z1217 87) 88)⟩,⟨Z2219,(R Z6719 u70 70),Z2219,Z2219⟩,⟨(R u127 Z3295 127),Z7428,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z270,(R (R Z5078 u36 36) u86 86),Z270,Z270⟩,⟨(R Z1390 u95 95),(R Z5821 u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6888 u70 70),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3616,(R (R (R Z7731 u94 94) u116 116) u122 122),Z3616,Z3616⟩⟩,⟨⟨Z576,(R Z5238 u84 84),Z576,Z576⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6088 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 Z2782 118),Z7047,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3879⟩,⟨⟨(R u15 Z760 15),(R Z5372 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u34 Z1925 34) 40),(R Z6448 u122 122),(R u40 (R u34 Z1925 34) 40),(R u40 (R u34 Z1925 34) 40)⟩,⟨Z3085,(R Z7216 u94 94),Z3085,Z3085⟩,(R (R Z4741 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4969 u36 36) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1286,Z5707,Z1286,Z1286⟩,⟨Z2252,Z6748,Z2252,Z2252⟩,⟨Z3359,(R Z7580 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z5134 u48 48) u112 112),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1407,(R (R Z5864 u48 48) u112 112),Z1407,Z1407⟩,⟨(R u113 Z2526 113),(R (R Z6914 u70 70) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3661⟩,⟨⟨(R u79 Z646 79),(R (R Z5268 u36 36) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),Z6155,(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨(R u127 Z2840 127),(R Z7081 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4146⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5401 u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,(R Z6516 u94 94),Z2016,Z2016⟩,⟨(R u63 Z3128 63),(R Z7240 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4792 u86 86) u106 106)⟩⟩,⟨⟨⟨Z146,(R Z5010 u76 76),Z146,Z146⟩,⟨Z1302,(R (R Z5747 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2327,(R Z6778 u122 122),Z2327,Z2327⟩,⟨Z3456,(R (R Z7640 u94 94) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z449 65),Z5157,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,Z5996,Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R Z6959 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3735⟩,⟨⟨Z690,(R (R Z5296 u84 84) u106 106),Z690,Z690⟩,⟨Z1809,Z6212,Z1809,Z1809⟩,⟨(R u113 Z2952 113),(R (R Z7125 u94 94) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4444 u106 106)⟩,⟨⟨(R u87 Z961 87),Z5541,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2096,Z6607,Z2096,Z2096⟩,⟨Z3200,(R Z7287 u116 116),Z3200,Z3200⟩,(R (R Z4861 u36 36) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4911 u36 36) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1081,Z5599,Z1081,Z1081⟩,⟨(R u34 Z2151 34),(R Z6688 u122 122),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z3260 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5057 u84 84) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1369,(R (R Z5792 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2366,(R Z6834 u94 94),Z2366,Z2366⟩,⟨Z3557,(R (R Z7702 u94 94) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1509,(R Z6056 u70 70),Z1509,Z1509⟩,⟨(R Z2673 u36 36),(R (R Z7013 u70 70) u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3842⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u33 33),(R Z6308 u94 94),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u63 Z3037 63),Z7183,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4936 u76 76) u84 84),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1235,(R (R Z5665 u36 36) u106 106),Z1235,Z1235⟩,⟨Z2229,(R (R Z6728 u70 70) u116 116),Z2229,Z2229⟩,⟨Z3317,(R Z7439 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z309 15),(R Z5085 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1395,(R (R Z5832 u48 48) u112 112),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6896 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3620,(R Z7807 u122 122),Z3620,Z3620⟩⟩,⟨⟨Z585,(R (R Z5248 u36 36) u84 84),Z585,Z585⟩,⟨(R Z1627 u24 24),(R (R Z6100 u70 70) u122 122),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u118 Z2793 118),(R Z7052 u122 122),(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3883⟩,⟨⟨(R u15 Z766 15),(R (R Z5379 u36 36) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1933,Z6472,Z1933,Z1933⟩,⟨Z3094,Z7222,Z3094,Z3094⟩,Z4754⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4981 u36 36) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1290,(R Z5716 u36 36),Z1290,Z1290⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6753 u94 94),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3380,(R (R Z7587 u94 94) u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u88 Z396 88),(R Z5138 u36 36),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1411,(R (R Z5871 u48 48) u112 112),Z1411,Z1411⟩,⟨(R u113 Z2530 113),(R (R Z6921 u70 70) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3690⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5273 u36 36) u48 48) u84 84) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z6167 u122 122),Z1765,Z1765⟩,⟨(R u127 Z2849 127),(R Z7107 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R (R Z4240 u48 48) u84 84) u112 112)⟩,⟨⟨Z887,(R (R (R Z5412 u48 48) u86 86) u112 112),Z887,Z887⟩,⟨Z2029,(R (R Z6531 u94 94) u122 122),Z2029,Z2029⟩,⟨(R u127 Z3153 127),(R (R Z7245 u94 94) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4819 u106 106)⟩⟩,⟨⟨⟨Z174,(R (R (R (R Z5017 u36 36) u48 48) u76 76) u112 112),Z174,Z174⟩,⟨Z1306,Z5752,Z1306,Z1306⟩,⟨Z2338,Z6788,Z2338,Z2338⟩,⟨Z3463,(R Z7657 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z459,(R (R Z5168 u48 48) u112 112),Z459,Z459⟩,⟨Z1491,Z6012,Z1491,Z1491⟩,⟨(R u118 (R u113 Z2574 113) 118),(R (R Z6971 u70 70) u94 94),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3746⟩,⟨⟨Z695,(R (R (R Z5303 u48 48) u84 84) u112 112),Z695,Z695⟩,⟨Z1815,Z6220,Z1815,Z1815⟩,⟨(R u113 Z2958 113),Z7146,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4498 u48 48) u112 112)⟩,⟨⟨Z973,(R Z5552 u106 106),Z973,Z973⟩,⟨Z2121,Z6616,Z2121,Z2121⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7296 u94 94),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩,(R Z4867 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4916 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5617,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2155,(R Z6700 u122 122),Z2155,Z2155⟩,⟨(R u63 Z3266 63),(R Z7387 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z255,(R (R Z5063 u36 36) u84 84),Z255,Z255⟩,⟨Z1376,(R Z5800 u106 106),Z1376,Z1376⟩,⟨(R Z2370 u48 48),Z6870,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3575,(R Z7718 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z531 15),(R Z5224 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1513,(R Z6068 u70 70),Z1513,Z1513⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7028 u70 70) u116 116),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3860⟩,⟨⟨(R u79 Z748 79),(R (R Z5356 u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,Z6336,Z1911,Z1911⟩,⟨(R u127 Z3051 127),Z7190,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4696 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4941 u76 76) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1264,Z5679,Z1264,Z1264⟩,⟨Z2236,Z6733,Z2236,Z2236⟩,⟨Z3324,(R Z7480 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z335 79),(R Z5105 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1399,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2509 49),(R Z6901 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3637,(R Z7836 u122 122),Z3637,Z3637⟩⟩,⟨⟨Z589,(R Z5259 u84 84),Z589,Z589⟩,⟨(R Z1631 u24 24),Z6112,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z7062,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,(R (R Z4034 u48 48) u112 112)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5383 u86 86) u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u118 Z1958 118),(R Z6499 u94 94),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7227 u94 94),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,Z4766⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4991 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1294,Z5723,Z1294,Z1294⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6761 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3418,(R Z7626 u122 122),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z415 1),Z5145,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1421,Z5959,Z1421,Z1421⟩,⟨(R u113 Z2535 113),(R (R Z6929 u70 70) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3704⟩,⟨⟨Z669,(R (R Z5278 u84 84) u106 106),Z669,Z669⟩,⟨(R (R Z1788 u33 33) u36 36),Z6176,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7114,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,(R (R Z4288 u86 86) u106 106)⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5521,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u40 Z2046 40),Z6580,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3164 127),Z7268,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4839 u36 36)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5022 u76 76) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1317,(R (R Z5768 u36 36) u106 106),Z1317,Z1317⟩,⟨Z2342,(R Z6807 u94 94),Z2342,Z2342⟩,⟨Z3489,(R Z7664 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z478,(R (R Z5187 u48 48) u112 112),Z478,Z478⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z6027 u122 122),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2610 49),(R Z6977 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3771⟩,⟨⟨(R Z719 u70 70),(R Z5312 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6232 u122 122),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2977,(R Z7160 u116 116),Z2977,Z2977⟩,(R (R Z4540 u48 48) u112 112)⟩,⟨⟨Z980,(R (R Z5562 u48 48) u112 112),Z980,Z980⟩,⟨(R Z2134 u106 106),(R Z6627 u122 122),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3242 63),(R Z7331 u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4879 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4898 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z991 u24 24),(R (R Z5577 u48 48) u112 112),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2143,(R Z6663 u116 116),Z2143,Z2143⟩,⟨(R u127 Z3250 127),Z7338,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5773 u36 36) u106 106),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2348,Z6823,Z2348,Z2348⟩,⟨Z3505,Z7678,Z3505,Z3505⟩⟩,⟨⟨Z491,(R (R Z5194 u84 84) u86 86),Z491,Z491⟩,⟨Z1502,(R Z6036 u70 70),Z1502,Z1502⟩,⟨(R u113 Z2636 113),(R (R Z6984 u70 70) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3799⟩,⟨⟨(R u15 Z727 15),(R (R Z5333 u86 86) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,Z6264,Z1871,Z1871⟩,⟨Z2987,(R (R Z7171 u116 116) u122 122),Z2987,Z2987⟩,Z4620⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4926 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u87 Z1162 87) 88),(R Z5653 u36 36),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨Z2214,(R Z6715 u70 70),Z2214,Z2214⟩,⟨(R u127 Z3291 127),(R Z7422 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z267,(R Z5074 u86 86),Z267,Z267⟩,⟨Z1387,(R (R Z5813 u48 48) u112 112),Z1387,Z1387⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6882 u116 116) u122 122),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3613,(R (R Z7726 u94 94) u122 122),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z557 79),(R Z5234 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1518,(R Z6083 u70 70),Z1518,Z1518⟩,⟨(R u113 Z2744 113),Z7040,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3873⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5364 u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1922,Z6428,Z1922,Z1922⟩,⟨(R u127 Z3063 127),(R Z7199 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4720 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4951 u76 76) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1282,(R (R Z5702 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2242,Z6744,Z2242,Z2242⟩,⟨Z3351,Z7574,Z3351,Z3351⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z5128 u36 36),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1404,(R (R Z5853 u48 48) u112 112),Z1404,Z1404⟩,⟨(R u49 Z2522 49),(R Z6911 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3645,(R (R Z7850 u116 116) u122 122),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6140,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),Z7074,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5398 u86 86) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1983 40),(R Z6512 u94 94),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7235 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,(R Z4783 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5003 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1299,(R Z5737 u106 106),Z1299,Z1299⟩,⟨Z2318,Z6774,Z2318,Z2318⟩,⟨Z3437,(R Z7637 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5153 u36 36) u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5984,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2541,(R Z6942 u70 70),Z2541,Z2541⟩,Z3726⟩,⟨⟨Z685,(R (R (R Z5288 u48 48) u84 84) u112 112),Z685,Z685⟩,⟨Z1799,Z6203,Z1799,Z1799⟩,⟨(R u49 Z2921 49),(R Z7122 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4396 u106 106)⟩,⟨⟨(R Z939 u23 23),Z5533,(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z2083,(R Z6597 u122 122),Z2083,Z2083⟩,⟨Z3196,Z7283,Z3196,Z3196⟩,Z4858⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4904 u76 76) u84 84),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1048,(R Z5588 u36 36),Z1048,Z1048⟩,⟨(R u34 Z2147 34),(R Z6679 u116 116),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u127 Z3255 127),(R Z7344 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R (R (R Z5784 u36 36) u48 48) u112 112),Z1341,Z1341⟩,⟨Z2357,(R Z6828 u122 122),Z2357,Z2357⟩,⟨Z3521,(R Z7684 u122 122),Z3521,Z3521⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z5198 u36 36) u84 84) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1506,(R Z6044 u70 70),Z1506,Z1506⟩,⟨(R Z2670 u36 36),(R (R (R Z6989 u70 70) u94 94) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3830⟩,⟨⟨(R u15 Z739 15),(R Z5340 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1892 u33 33),(R Z6284 u116 116),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2991,(R Z7177 u94 94),Z2991,Z2991⟩,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1218 87) 88),Z5660,(R u88 (R u87 Z1218 87) 88),(R u88 (R u87 Z1218 87) 88)⟩,⟨Z2223,(R (R Z6720 u70 70) u94 94),Z2223,Z2223⟩,⟨(R u127 Z3297 127),Z7429,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z271,(R Z5079 u86 86),Z271,Z271⟩,⟨(R Z1392 u95 95),Z5823,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2401,(R Z6889 u70 70),Z2401,Z2401⟩,⟨Z3617,(R Z7775 u122 122),Z3617,Z3617⟩⟩,⟨⟨Z579,(R (R (R Z5243 u48 48) u84 84) u112 112),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6091 u70 70) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 Z2787 118),Z7048,(R u118 Z2787 118),(R u118 Z2787 118)⟩,Z3880⟩,⟨⟨(R u15 Z761 15),(R (R Z5373 u36 36) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1928 40),(R Z6452 u94 94),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3086,Z7218,Z3086,Z3086⟩,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4970 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1287,(R (R Z5710 u36 36) u106 106),Z1287,Z1287⟩,⟨Z2258,Z6749,Z2258,Z2258⟩,⟨Z3372,(R Z7583 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u40 Z366 40),Z5135,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1408,(R (R Z5865 u48 48) u112 112),Z1408,Z1408⟩,⟨(R u113 Z2527 113),(R (R Z6916 u70 70) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3663⟩,⟨⟨(R u79 Z647 79),(R (R Z5269 u36 36) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),Z6156,(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨(R u127 (R u87 Z2841 87) 127),Z7095,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,(R (R Z4174 u48 48) u112 112)⟩,⟨⟨Z864,(R (R Z5402 u86 86) u106 106),Z864,Z864⟩,⟨(R Z2024 u104 104),(R Z6520 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3140 63),(R Z7242 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4795 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z158,(R Z5011 u76 76),Z158,Z158⟩,⟨Z1303,(R (R Z5748 u48 48) u112 112),Z1303,Z1303⟩,⟨Z2328,Z6780,Z2328,Z2328⟩,⟨Z3458,(R (R Z7642 u94 94) u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z450 65),(R Z5158 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,Z5999,Z1452,Z1452⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z6960 u70 70) u94 94),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3737⟩,⟨⟨Z691,(R (R Z5297 u84 84) u106 106),Z691,Z691⟩,⟨Z1812,Z6215,Z1812,Z1812⟩,⟨(R u113 Z2953 113),(R (R Z7127 u94 94) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4456 u48 48) u112 112)⟩,⟨⟨(R u87 Z962 87),(R (R Z5544 u36 36) u106 106),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R Z2104 u33 33),Z6608,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3201 u54 54),(R Z7289 u122 122),(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R (R (R Z4864 u36 36) u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4912 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R (R Z5604 u48 48) u112 112),Z1082,Z1082⟩,⟨Z2152,(R Z6691 u116 116),Z2152,Z2152⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7352 u94 94) u122 122),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z5059 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1370,Z5794,Z1370,Z1370⟩,⟨Z2367,(R Z6835 u94 94),Z2367,Z2367⟩,⟨Z3559,(R Z7707 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z512,(R (R Z5206 u84 84) u86 86),Z512,Z512⟩,⟨Z1510,(R (R Z6059 u70 70) u94 94),Z1510,Z1510⟩,⟨Z2700,(R Z7022 u70 70),Z2700,Z2700⟩,Z3847⟩,⟨⟨(R u79 Z744 79),(R Z5352 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1899,Z6316,Z1899,Z1899⟩,⟨(R u127 Z3045 127),Z7184,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4676⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4938 u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1259,(R Z5667 u36 36),Z1259,Z1259⟩,⟨Z2230,(R (R Z6730 u70 70) u122 122),Z2230,Z2230⟩,⟨Z3318,(R Z7440 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z328 79),(R Z5087 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1396,(R (R Z5833 u48 48) u112 112),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6897 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3632,(R Z7811 u122 122),Z3632,Z3632⟩⟩,⟨⟨Z586,(R (R (R Z5254 u48 48) u84 84) u112 112),Z586,Z586⟩,⟨(R Z1628 u24 24),Z6104,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u118 Z2796 118),Z7056,(R u118 Z2796 118),(R u118 Z2796 118)⟩,Z3885⟩,⟨⟨(R u79 Z786 79),(R (R Z5380 u36 36) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u34 Z1935 34) 40),Z6476,(R u40 (R u34 Z1935 34) 40),(R u40 (R u34 Z1935 34) 40)⟩,⟨Z3096,Z7223,Z3096,Z3096⟩,(R Z4758 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4982 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1291,Z5717,Z1291,Z1291⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6758,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3397,(R Z7604 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5139,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1412,(R Z5942 u116 116),Z1412,Z1412⟩,⟨(R u113 Z2531 113),(R Z6926 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3691⟩,⟨⟨(R u79 Z658 79),(R (R Z5274 u36 36) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,(R Z6168 u122 122),Z1783,Z1783⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7109,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,(R Z4266 u86 86)⟩,⟨⟨Z888,(R (R (R Z5413 u48 48) u86 86) u112 112),Z888,Z888⟩,⟨(R u40 Z2033 40),(R (R Z6532 u94 94) u122 122),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3154 127),(R (R Z7247 u94 94) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4822 u48 48) u112 112)⟩⟩,⟨⟨⟨Z180,(R (R Z5019 u36 36) u76 76),Z180,Z180⟩,⟨Z1307,(R Z5756 u36 36),Z1307,Z1307⟩,⟨Z2339,Z6789,Z2339,Z2339⟩,⟨Z3465,(R Z7659 u122 122),Z3465,Z3465⟩⟩,⟨⟨Z471,(R (R (R Z5174 u48 48) u106 106) u112 112),Z471,Z471⟩,⟨Z1492,Z6015,Z1492,Z1492⟩,⟨Z2594,(R Z6973 u70 70),Z2594,Z2594⟩,Z3756⟩,⟨⟨Z704,(R (R (R Z5307 u48 48) u84 84) u112 112),Z704,Z704⟩,⟨Z1817,(R Z6223 u116 116),Z1817,Z1817⟩,⟨(R Z2961 u122 122),(R Z7151 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R (R Z4500 u48 48) u112 112)⟩,⟨⟨Z974,(R (R Z5555 u48 48) u112 112),Z974,Z974⟩,⟨(R Z2130 u106 106),(R Z6619 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3235 63),(R Z7304 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R Z5625 u106 106),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R u34 Z2156 34),(R (R Z6707 u116 116) u122 122),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u63 Z3268 63),(R Z7389 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z261,(R Z5064 u84 84),Z261,Z261⟩,⟨Z1377,Z5802,Z1377,Z1377⟩,⟨Z2382,(R Z6873 u122 122),Z2382,Z2382⟩,⟨Z3578,(R Z7719 u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5225 u36 36) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1514,(R Z6071 u70 70),Z1514,Z1514⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z7030 u70 70) u122 122),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3861⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1912,(R Z6340 u116 116),Z1912,Z1912⟩,⟨(R u127 Z3056 127),(R Z7191 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4710 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1265,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1265,Z1265⟩,⟨Z2237,Z6735,Z2237,Z2237⟩,⟨Z3325,(R (R Z7487 u116 116) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z5108 u106 106),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1400,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1400,Z1400⟩,⟨(R u49 Z2510 49),(R Z6904 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3639,(R Z7837 u116 116),Z3639,Z3639⟩⟩,⟨⟨Z590,(R Z5260 u84 84),Z590,Z590⟩,⟨(R u88 Z1649 88),Z6120,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u118 (R Z2803 u86 86) 118),(R Z7065 u116 116),(R u118 (R Z2803 u86 86) 118),(R u118 (R Z2803 u86 86) 118)⟩,(R (R Z4036 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R Z6500 u94 94),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7229,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R (R Z4768 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4992 u36 36) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1295,Z5724,Z1295,Z1295⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6763 u122 122),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3420,(R Z7629 u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z426 1),Z5146,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1424,Z5960,Z1424,Z1424⟩,⟨(R u113 Z2536 113),(R (R Z6931 u70 70) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3716⟩,⟨⟨Z671,(R (R (R Z5281 u48 48) u84 84) u112 112),Z671,Z671⟩,⟨(R (R Z1789 u33 33) u36 36),Z6184,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7115 u116 116),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,(R Z4292 u86 86)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5525 u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),Z6584,(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u127 Z3165 127),(R Z7269 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4845 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5025 u48 48) u76 76) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1322,(R (R Z5769 u36 36) u106 106),Z1322,Z1322⟩,⟨Z2343,Z6812,Z2343,Z2343⟩,⟨Z3491,Z7673,Z3491,Z3491⟩⟩,⟨⟨Z480,(R (R Z5188 u48 48) u112 112),Z480,Z480⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z6028 u122 122),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2632 113),(R Z6978 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3773⟩,⟨⟨(R Z720 u94 94),(R Z5328 u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z6244,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2978,(R Z7162 u122 122),Z2978,Z2978⟩,(R (R (R Z4574 u36 36) u48 48) u112 112)⟩,⟨⟨Z984,(R (R (R Z5568 u48 48) u106 106) u112 112),Z984,Z984⟩,⟨Z2135,(R Z6628 u122 122),Z2135,Z2135⟩,⟨(R u63 Z3244 63),(R Z7332 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R (R (R Z4885 u48 48) u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4899 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z5581 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u34 Z2144 34),(R Z6664 u116 116),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3251 127),Z7339,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z5040 u76 76) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1338 u122 122),(R (R (R Z5775 u36 36) u48 48) u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2353,Z6824,Z2353,Z2353⟩,⟨Z3506,(R Z7679 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z502,(R (R Z5195 u84 84) u86 86),Z502,Z502⟩,⟨Z1503,(R Z6039 u70 70),Z1503,Z1503⟩,⟨(R Z2645 u116 116),(R (R Z6986 u70 70) u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3823⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5336 u48 48) u86 86) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1873,Z6272,Z1873,Z1873⟩,⟨Z2988,Z7173,Z2988,Z2988⟩,(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5654,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2217,(R Z6716 u70 70),Z2217,Z2217⟩,⟨(R u127 Z3292 127),(R Z7423 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z268,(R Z5076 u86 86),Z268,Z268⟩,⟨(R Z1388 u95 95),(R Z5817 u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6884 u70 70),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3614,(R (R Z7727 u94 94) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R Z562 u76 76),(R Z5236 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1519,(R Z6084 u70 70),Z1519,Z1519⟩,⟨(R u113 Z2745 113),Z7041,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3874⟩,⟨⟨Z758,(R (R Z5366 u86 86) u106 106),Z758,Z758⟩,⟨Z1923,Z6436,Z1923,Z1923⟩,⟨Z3068,(R Z7201 u122 122),Z3068,Z3068⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R Z4966 u76 76),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1283,(R (R Z5704 u48 48) u112 112),Z1283,Z1283⟩,⟨Z2245,(R Z6745 u116 116),Z2245,Z2245⟩,⟨Z3352,(R Z7575 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z353,Z5129,Z353,Z353⟩,⟨Z1405,(R (R Z5858 u48 48) u112 112),Z1405,Z1405⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6912 u70 70),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3647⟩,⟨⟨(R u15 Z634 15),(R Z5266 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2834 127),Z7077,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,(R Z6513 u94 94),Z1989,Z1989⟩,⟨Z3124,(R Z7237 u122 122),Z3124,Z3124⟩,(R Z4785 u86 86)⟩⟩,⟨⟨⟨Z139,(R (R Z5005 u76 76) u106 106),Z139,Z139⟩,⟨Z1300,(R (R Z5739 u48 48) u112 112),Z1300,Z1300⟩,⟨Z2319,Z6775,Z2319,Z2319⟩,⟨Z3451,(R Z7638 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z446 65),(R Z5155 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5985 u94 94),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2543 49),(R (R Z6943 u70 70) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3729⟩,⟨⟨Z688,(R Z5290 u84 84),Z688,Z688⟩,⟨Z1800,Z6204,Z1800,Z1800⟩,⟨(R u49 Z2930 49),(R Z7123 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4406 u48 48) u112 112)⟩,⟨⟨(R Z940 u23 23),(R Z5535 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2084,(R Z6599 u122 122),Z2084,Z2084⟩,⟨(R Z3198 u54 54),(R Z7284 u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩,(R Z4859 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4905 u76 76) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1063 87),(R (R Z5594 u48 48) u112 112),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2149,(R Z6680 u116 116),Z2149,Z2149⟩,⟨(R u127 Z3257 127),(R Z7348 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,(R (R (R Z5785 u36 36) u48 48) u112 112),Z1364,Z1364⟩,⟨Z2358,(R Z6830 u94 94),Z2358,Z2358⟩,⟨Z3533,(R (R Z7686 u116 116) u122 122),Z3533,Z3533⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5199 u84 84) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1507,(R Z6051 u70 70),Z1507,Z1507⟩,⟨(R Z2671 u36 36),(R (R (R Z6991 u70 70) u94 94) u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3831⟩,⟨⟨(R u15 Z741 15),(R Z5341 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1893 u33 33),(R Z6292 u122 122),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u63 Z3024 63),Z7179,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R (R Z4658 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1228 88),Z5661,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2224,(R Z6726 u70 70),Z2224,Z2224⟩,⟨(R u127 Z3299 127),(R Z7431 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z272,(R (R Z5081 u86 86) u106 106),Z272,Z272⟩,⟨(R Z1393 u95 95),(R (R Z5824 u48 48) u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6890 u70 70) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3618,(R Z7786 u122 122),Z3618,Z3618⟩⟩,⟨⟨Z580,(R Z5245 u84 84),Z580,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6092 u70 70) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 Z2790 118),Z7049,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3881⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u34 Z1929 34),Z6460,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z3087,Z7219,Z3087,Z3087⟩,(R (R (R Z4747 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1288,(R (R (R Z5713 u36 36) u48 48) u112 112),Z1288,Z1288⟩,⟨(R (R Z2263 u36 36) u48 48),Z6751,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3375,(R Z7584 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z374 u24 24),Z5136,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1409,(R (R Z5869 u48 48) u112 112),Z1409,Z1409⟩,⟨(R u113 Z2528 113),(R Z6917 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3665⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R Z6159 u116 116),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u127 Z2846 127),(R Z7096 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R Z4176 u48 48) u112 112)⟩,⟨⟨Z875,(R (R (R Z5404 u48 48) u86 86) u112 112),Z875,Z875⟩,⟨(R Z2027 u104 104),(R (R Z6523 u94 94) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3151 127),(R Z7243 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5012 u36 36) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1304,(R (R Z5749 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2329,Z6781,Z2329,Z2329⟩,⟨Z3460,Z7654,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z452 65),Z5159,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,Z6000,Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R Z6965 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3739⟩,⟨⟨Z693,(R (R (R Z5299 u48 48) u84 84) u112 112),Z693,Z693⟩,⟨Z1813,Z6216,Z1813,Z1813⟩,⟨(R u113 Z2955 113),Z7139,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4470⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5547 u36 36) u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2107 u33 33),Z6611,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u118 Z3211 118),(R (R Z7291 u116 116) u122 122),(R u118 Z3211 118),(R u118 Z3211 118)⟩,(R Z4865 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4913 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1084,Z5606,Z1084,Z1084⟩,⟨(R u34 Z2153 34),(R Z6692 u116 116),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3264,(R Z7367 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z239 65),(R Z5061 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,(R Z5796 u106 106),Z1371,Z1371⟩,⟨Z2368,(R (R Z6836 u94 94) u116 116),Z2368,Z2368⟩,⟨Z3560,(R Z7708 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5207 u84 84) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1511,(R (R Z6060 u70 70) u94 94),Z1511,Z1511⟩,⟨(R u49 Z2719 49),(R (R Z7024 u70 70) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3848⟩,⟨⟨(R u79 Z746 79),(R (R Z5353 u36 36) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1901,Z6320,Z1901,Z1901⟩,⟨(R u127 Z3049 127),(R Z7185 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4680 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4939 u76 76) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1260,(R (R (R Z5668 u36 36) u48 48) u112 112),Z1260,Z1260⟩,⟨Z2231,Z6731,Z2231,Z2231⟩,⟨Z3320,(R (R Z7441 u94 94) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z331 79),Z5103,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1397,(R (R Z5834 u48 48) u112 112),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6898 u70 70) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3633,(R Z7814 u122 122),Z3633,Z3633⟩⟩,⟨⟨Z587,(R Z5257 u84 84),Z587,Z587⟩,⟨Z1629,Z6108,Z1629,Z1629⟩,⟨(R u118 Z2800 118),(R Z7057 u94 94),(R u118 Z2800 118),(R u118 Z2800 118)⟩,(R Z4009 u36 36)⟩,⟨⟨(R u79 Z787 79),(R (R Z5381 u36 36) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 (R u34 Z1937 34) 40),(R Z6484 u116 116),(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,⟨Z3107,(R Z7224 u116 116),Z3107,Z3107⟩,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1292,(R Z5718 u106 106),Z1292,Z1292⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6759,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3412,(R Z7611 u122 122),Z3412,Z3412⟩⟩,⟨⟨Z406,(R Z5141 u106 106),Z406,Z406⟩,⟨Z1413,(R Z5955 u70 70),Z1413,Z1413⟩,⟨(R u113 Z2532 113),(R Z6927 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3697⟩,⟨⟨(R u79 Z659 79),(R (R Z5275 u36 36) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6172,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7112,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,(R Z4270 u86 86)⟩,⟨⟨Z889,(R (R (R Z5414 u48 48) u86 86) u112 112),Z889,Z889⟩,⟨(R u40 Z2034 40),Z6571,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3162 127),(R Z7262 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4828 u36 36)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5020 u36 36) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1308,(R (R (R Z5757 u36 36) u48 48) u112 112),Z1308,Z1308⟩,⟨Z2340,(R Z6790 u116 116),Z2340,Z2340⟩,⟨Z3467,Z7662,Z3467,Z3467⟩⟩,⟨⟨Z472,(R Z5177 u106 106),Z472,Z472⟩,⟨Z1493,Z6016,Z1493,Z1493⟩,⟨(R u49 Z2597 49),(R Z6974 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3763⟩,⟨⟨Z710,(R (R (R Z5308 u48 48) u84 84) u112 112),Z710,Z710⟩,⟨Z1853,(R Z6224 u116 116),Z1853,Z1853⟩,⟨Z2966,Z7158,Z2966,Z2966⟩,(R Z4528 u106 106)⟩,⟨⟨Z978,(R Z5559 u106 106),Z978,Z978⟩,⟨(R Z2131 u106 106),(R Z6620 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3237 63),Z7320,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4869 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u87 Z1158 87) 88),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨Z2189,(R (R Z6708 u116 116) u122 122),Z2189,Z2189⟩,⟨(R u63 Z3269 63),(R Z7392 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z262,(R (R Z5066 u84 84) u106 106),Z262,Z262⟩,⟨Z1381,(R (R Z5807 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2383,(R Z6875 u116 116),Z2383,Z2383⟩,⟨Z3589,(R (R Z7722 u94 94) u122 122),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z551 79),(R Z5226 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1515,(R Z6072 u70 70),Z1515,Z1515⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7031 u70 70) u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3863⟩,⟨⟨(R u79 Z751 79),(R Z5360 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1918,(R Z6348 u122 122),Z1918,Z1918⟩,⟨(R u127 Z3057 127),Z7196,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4712 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1267,(R Z5692 u106 106),Z1267,Z1267⟩,⟨Z2238,Z6736,Z2238,Z2238⟩,⟨Z3326,(R Z7567 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5111 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R Z6905 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3641,(R Z7839 u122 122),Z3641,Z3641⟩⟩,⟨⟨Z591,(R (R Z5261 u84 84) u106 106),Z591,Z591⟩,⟨(R u88 Z1650 88),(R Z6128 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u118 (R Z2804 u86 86) 118),(R Z7067 u122 122),(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5389 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z6503 u94 94),Z1977,Z1977⟩,⟨(R Z3120 u122 122),Z7230,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R (R Z4774 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1296,(R (R Z5728 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2295,Z6764,Z2295,Z2295⟩,⟨Z3432,(R (R Z7631 u116 116) u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z434 65),Z5147,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1427,Z5964,Z1427,Z1427⟩,⟨(R u113 Z2537 113),(R Z6934 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3718⟩,⟨⟨Z676,(R Z5283 u84 84),Z676,Z676⟩,⟨Z1796,(R Z6192 u94 94),Z1796,Z1796⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7117 u122 122),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,(R Z4296 u86 86)⟩,⟨⟨(R Z914 u84 84),(R (R Z5528 u48 48) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),Z6587,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨(R u127 Z3166 127),Z7278,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4848⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5027 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1328,(R (R (R (R Z5770 u36 36) u48 48) u106 106) u112 112),Z1328,Z1328⟩,⟨Z2344,(R Z6815 u116 116),Z2344,Z2344⟩,⟨Z3495,Z7674,Z3495,Z3495⟩⟩,⟨⟨Z481,(R (R Z5189 u48 48) u112 112),Z481,Z481⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z6031 u70 70),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2633 113),(R (R Z6979 u70 70) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3793⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5329 u86 86),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R Z1868 u98 98) u116 116),Z6248,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2981,Z7163,Z2981,Z2981⟩,(R (R (R Z4576 u36 36) u48 48) u112 112)⟩,⟨⟨Z985,(R Z5569 u106 106),Z985,Z985⟩,⟨(R u34 Z2138 34),Z6656,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u63 Z3247 63),Z7334,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4887 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27456 ok27456)
