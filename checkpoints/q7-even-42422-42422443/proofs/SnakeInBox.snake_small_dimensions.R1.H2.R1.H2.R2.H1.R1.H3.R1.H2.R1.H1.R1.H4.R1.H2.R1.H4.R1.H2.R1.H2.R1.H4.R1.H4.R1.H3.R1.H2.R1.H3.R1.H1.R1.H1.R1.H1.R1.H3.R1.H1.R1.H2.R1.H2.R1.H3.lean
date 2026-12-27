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
private def s26181 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14362894422) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 102260219002924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644899552838074382) (lf 122606687060006) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2072827) (lf 909820588183748650) (lf 2072827) (lf 2072827))) (node (node (lf 1138699) (lf 918829986595848216) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 1080973873812209716) (lf 133603213615283) (lf 133603213615283)) (node (lf 16644776150) (lf 6272559592575707807752) (lf 16644776150) (lf 16644776150)) (lf 3359007)) (node (node (lf 98966516703378) (lf 810733698323677212) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524816023593) (lf 136352327729216) (lf 66524816023593) (lf 66524816023593)) (node (lf 860261) (lf 97863514603532) (lf 860261) (lf 860261)) (lf 3391835)) (node (node (lf 221207) (lf 819754091852234792) (lf 221207) (lf 221207)) (node (lf 178127595274316) (lf 122604674154504) (lf 178127595274316) (lf 178127595274316)) (node (lf 1990835) (lf 8117315080136474017828) (lf 1990835) (lf 1990835)) (lf 1116982328255512604))) (node (node (node (lf 1335435) (lf 98965710602256) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 136352864600108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271052682756112) (lf 860288695843356722) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 2105567) (lf 990889780730888242) (lf 2105567) (lf 2105567))) (node (node (lf 81000834017446539126980612) (lf 12214255640) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 105565330604086) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191345281055680184474) (lf 8117315064743311228936) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391789)) (node (node (lf 31338296188949) (lf 810733700471226396) (lf 31338296188949) (lf 31338296188949)) (node (lf 138001260109995) (lf 9150512914241415659596) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282196226605860044900) (lf 115455700910092) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457393)) (node (node (lf 1237135) (lf 12482723880) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 122608834625548) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121147479) (lf 7969822192339821985828) (lf 8121147479) (lf 8121147479)) (lf 1335340))) (node (node (node (lf 10000343173) (lf 85764859985944) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594852390) (lf 16912449580) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995624981) (lf 122608834625596) (lf 51132995624981) (lf 51132995624981)) (node (lf 8658034801) (lf 8117540271112959230008) (lf 8658034801) (lf 8658034801))) (node (node (lf 11745222791) (lf 112163608428568) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 9150666024534118629430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733389981) (lf 74773770502152) (lf 121510733389981) (lf 121510733389981)) (lf 3473723)) (node (node (lf 6107389979) (lf 9150449837458353291292) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 9150666037728258162766) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980517099) (lf 7453250299084138692628) (lf 16980517099) (lf 16980517099)) (lf 3383707)) (node (node (lf 303139) (lf 138551887888424) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 1004403881905946644) (lf 50033081278475) (lf 50033081278475)) (node (lf 13872528070710259417176) (lf 8117513238520078680100) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 878304194132918326))) (node (node (node (lf 13356032135) (lf 327704) (lf 13356032135) (lf 13356032135)) (node (lf 16107552912) (lf 1116988373153251374) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164807) (lf 1004421478253002834) (lf 135804116164807) (lf 135804116164807)) (node (lf 3211529) (lf 8117540285406610391122) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 14362001432) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 9298239979323086733370) (lf 31339772813353) (lf 31339772813353)) (node (lf 876645) (lf 990882084149297164) (lf 876645) (lf 876645)) (lf 3162439)) (node (node (lf 51131384569869) (lf 9150666010240467468316) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581247) (lf 105013293342740) (lf 1581247) (lf 1581247)) (node (lf 16175194287) (lf 972858889278554132) (lf 16175194287) (lf 16175194287)) (lf 10939105304)) (node (node (lf 98967120789636) (lf 11677319212) (lf 98967120789636) (lf 98967120789636)) (node (lf 8634004080183119200394) (lf 105014366797860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980599019) (lf 828753597881057318) (lf 16980599019) (lf 16980599019)) (lf 13087801408)))) (node (node (node (node (lf 155659) (lf 16107724912) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 918839882200645676) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 1004421475300212774) (lf 131405532684431) (lf 131405532684431)) (node (lf 17249050845) (lf 7969885246033140170794) (lf 17249050845) (lf 17249050845))) (node (node (lf 11476787339) (lf 837768490630152216) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 927840484922605620) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1794139) (lf 6125057697579801018376) (lf 1794139) (lf 1794139)) (lf 3178789)) (node (node (lf 1237015) (lf 109961632120860) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 13691846732) (lf 136901614297269) (lf 136901614297269)) (node (lf 7986815079) (lf 972878680487821324) (lf 7986815079) (lf 7986815079)) (lf 3277149)) (node (node (lf 778263) (lf 918833285130780712) (lf 778263) (lf 778263)) (node (lf 1459221260487196676) (lf 122606552645644) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16846315699) (lf 7305676355290286866468) (lf 16846315699) (lf 16846315699)) (lf 102265520603176))) (node (node (node (lf 7158066364012550996100) (lf 13422952464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 981896874993221676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63228026216531) (lf 1004418177570586674) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056415) (lf 972875383026942002) (lf 2056415) (lf 2056415))) (node (node (lf 1171471) (lf 864793387331960856) (lf 1171471) (lf 1171471)) (node (lf 12416622771) (lf 963880283634581558) (lf 12416622771) (lf 12416622771)) (node (lf 1810525) (lf 7453250292487068925960) (lf 1810525) (lf 1810525)) (lf 3440943)) (node (node (lf 48932092846101) (lf 7084387479601361141788) (lf 48932092846101) (lf 48932092846101)) (node (lf 1126004372998078634) (lf 117661435084876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13282196226605860028456) (lf 6789140490831622602772) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375481)) (node (node (lf 1826959) (lf 105558753935400) (lf 1826959) (lf 1826959)) (node (lf 8486466154191170060422) (lf 118760074313740) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712130791) (lf 909817289648865316) (lf 16712130791) (lf 16712130791)) (lf 878304193596047406))) (node (node (node (lf 1105927) (lf 109961631989784) (lf 1105927) (lf 1105927)) (node (lf 11745452175) (lf 7084360467899201519662) (lf 11745452175) (lf 11745452175)) (node (lf 6241820693) (lf 122610311200828) (lf 6241820693) (lf 6241820693)) (node (lf 17249050865) (lf 108858631045180) (lf 17249050865) (lf 17249050865))) (node (node (lf 1140957193) (lf 1638424) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 105565599039546) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510666272924) (lf 828743699054886924) (lf 121510666272924) (lf 121510666272924)) (lf 3408193)) (node (node (lf 14698127515) (lf 1117002669220626460) (lf 14698127515) (lf 14698127515)) (node (lf 35738221912093) (lf 16643981396) (lf 35738221912093) (lf 35738221912093)) (node (lf 138554573144268) (lf 7969795161945964691476) (lf 138554573144268) (lf 138554573144268)) (lf 878287698908119056)) (node (node (lf 1351843) (lf 1117004865827602472) (lf 1351843) (lf 1351843)) (node (lf 120410416455883) (lf 1004418175557320724) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130745) (lf 990882084955062308) (lf 16712130745) (lf 16712130745)) (lf 963877534855512118))) (node (node (node (lf 9739988966106397196292) (lf 100059182366744) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466419) (lf 7084369478396991160372) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 122610042863704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195149)) (node (node (lf 14161436819) (lf 16912449560) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 1117002671636545600) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 91263491948556) (lf 942187) (lf 942187)) (lf 3162443)) (node (node (lf 121506572230805) (lf 100059182366760) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 122608834625599) (lf 1581121) (lf 1581121)) (node (lf 16040911023) (lf 8117477200926966628372) (lf 16040911023) (lf 16040911023)) (lf 1335320)) (node (node (lf 98967120789636) (lf 109963242799148) (lf 98967120789636) (lf 98967120789636)) (node (lf 630859) (lf 1004418176631062564) (lf 630859) (lf 630859)) (node (lf 16846315707) (lf 91266444918822) (lf 16846315707) (lf 16846315707)) (lf 1638595)))) (node (node (node (node (lf 1204357) (lf 9663873040) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 1116998268757737516) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998018190) (lf 105014769451050) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1056863) (lf 8117513241818613563434) (lf 1056863) (lf 1056863))) (node (node (lf 13624500363) (lf 98961684070424) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579237) (lf 119858847760436) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 7969732104954111623176) (lf 121510733439179) (lf 121510733439179)) (lf 3309861)) (node (node (lf 12282159251) (lf 1116978477548273692) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780468) (lf 14362935382) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16040911047) (lf 111055640952844) (lf 16040911047) (lf 16040911047)) (lf 3342691)) (node (node (lf 1319063) (lf 109963377033256) (lf 1319063) (lf 1319063)) (node (lf 1468229558850871302) (lf 122606955347980) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16980533429) (lf 765702103586127908) (lf 16980533429) (lf 16980533429)) (lf 1597480))) (node (node (node (lf 2483101701) (lf 113259361976336) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 1135019264605519916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 122607895019576) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023615) (lf 972878680487854136) (lf 2023615) (lf 2023615))) (node (node (lf 5301723143) (lf 12482723864) (lf 5301723143) (lf 5301723143)) (node (lf 101716973625493) (lf 7600977392753112088630) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133398229021) (lf 801715507442368520) (lf 51133398229021) (lf 51133398229021)) (lf 3326259)) (node (node (lf 84628054144109948558278664) (lf 8855274910680699322396) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738222026805) (lf 9150666036628746534988) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056427) (lf 8117306064141126238228) (lf 2056427) (lf 2056427)) (lf 3187075)) (node (node (lf 2214830097) (lf 112163608428584) (lf 2214830097) (lf 2214830097)) (node (lf 118760746303624) (lf 12818645004) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577880247) (lf 90166933291044) (lf 16577880247) (lf 16577880247)) (lf 819754099167117364))) (node (node (node (lf 9597689991) (lf 1134992876326060056) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 837765193840148526) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 1004421477447696454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952513) (lf 972892974139195452) (lf 17248952513) (lf 17248952513))) (node (node (lf 1204243) (lf 927853678659469336) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 13423296570) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 765702099425329164) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 14698111115) (lf 113260167282716) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 136353804124246) (lf 68723570810925) (lf 68723570810925)) (node (lf 16913400012) (lf 7453313349478921994260) (lf 16913400012) (lf 16913400012)) (lf 819744752043212816)) (node (node (lf 1351717) (lf 14362001448) (lf 1351717) (lf 1351717)) (node (lf 120410282221707) (lf 1004423673115541524) (lf 120410282221707) (lf 120410282221707)) (node (lf 16711884985) (lf 7969759143044550311974) (lf 16711884985) (lf 16711884985)) (lf 864793393975787578))) (node (node (node (lf 110510650499207) (lf 112155286667288) (lf 110510650499207) (lf 110510650499207)) (node (lf 92484965266054652776169490) (lf 9150404814656219037748) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777753) (lf 747672307484426248) (lf 1777753) (lf 1777753)) (lf 3293461)) (node (node (lf 46732801155093) (lf 819740897712603164) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136281) (lf 9298077853035035983936) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 828755793682972684) (lf 1892547) (lf 1892547)) (lf 3539279)) (node (node (lf 990879889489084564) (lf 112155286667304) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705601568) (lf 1004384089891045384) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1657395039200723048) (lf 972858890352525332) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 810737553593761820)) (node (node (lf 56628540203047) (lf 864791188308672556) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 105014367158308) (lf 51132458688525) (lf 51132458688525)) (node (lf 9298289549712696230074) (lf 990883184466690086) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 13691805772)))) (node (node (node (node (lf 1204359) (lf 918813493921382416) (lf 1204359) (lf 1204359)) (node (lf 25841543503883) (lf 13422460972) (lf 25841543503883) (lf 25841543503883)) (node (lf 7583948817) (lf 972882534281707562) (lf 7583948817) (lf 7583948817)) (node (lf 115457138689183988937637950) (lf 7453313365971596410930) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 42333143965709) (lf 864791188308672536) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 837769591886659638) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855819) (lf 6567788562548890320904) (lf 138003407855819) (lf 138003407855819)) (lf 3326247)) (node (node (lf 14429905047) (lf 6715425576528734748700) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 16913072252) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 6979813388) (lf 15503777959) (lf 15503777959)) (lf 3342697)) (node (node (lf 1269911) (lf 1116992771199516712) (lf 1269911) (lf 1269911)) (node (lf 113812943986823) (lf 122607894986764) (lf 113812943986823) (lf 113812943986823)) (node (lf 16644980916) (lf 828752495416639524) (lf 16644980916) (lf 16644980916)) (lf 102265520603180))) (node (node (node (lf 106501) (lf 131951059927056) (lf 106501) (lf 106501)) (node (lf 33538124849165) (lf 14362001452) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 972882535221231672) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105473) (lf 891813888269008952) (lf 2105473) (lf 2105473))) (node (node (lf 11745239183) (lf 918839882200645656) (lf 11745239183) (lf 11745239183)) (node (lf 828761849185206420) (lf 117659958689846) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725718491165) (lf 7969822176946659196936) (lf 68725718491165) (lf 68725718491165)) (lf 3473719)) (node (node (lf 84628054252200188107194376) (lf 7527136358968959959068) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064504365) (lf 119860592590926) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040943787) (lf 7748380189865518874644) (lf 16040943787) (lf 16040943787)) (lf 3416479)) (node (node (lf 4362346513) (lf 119860189937704) (lf 4362346513) (lf 4362346513)) (node (lf 14497161352) (lf 1004393986301149204) (lf 14497161352) (lf 14497161352)) (node (lf 9150697582724241866934) (lf 7969903257133114802212) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981883685752750132))) (node (node (node (lf 11208351879) (lf 105557411561496) (lf 11208351879) (lf 11208351879)) (node (lf 16174669969) (lf 1080973873409556526) (lf 16174669969) (lf 16174669969)) (node (lf 119311441748119) (lf 1004418179181199434) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 118754235842620) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 13825064984) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 12482936890) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 891802890870751244) (lf 1827035) (lf 1827035)) (lf 3227973)) (node (node (lf 15944730714125) (lf 117658213859356) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 138553095848026) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 828743702276407316) (lf 7449731119) (lf 7449731119)) (lf 918823943845543952)) (node (node (lf 88253503491431971867082756) (lf 16912449576) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129206509461643) (lf 1004396186398179364) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389615707) (lf 7305739406784581795878) (lf 8389615707) (lf 8389615707)) (lf 918839888039215168))) (node (node (node (lf 900799099506311300) (lf 138546786959384) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92487031319406406267060242) (lf 864790090139303988) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 66526426865689) (lf 909801896485683208) (lf 66526426865689) (lf 66526426865689)) (lf 3490073)) (node (node (lf 99516339626131) (lf 918820090991149084) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638497305) (lf 1135012667535818816) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925283) (lf 990885382684229644) (lf 1925283) (lf 1925283)) (lf 3227987)) (node (node (lf 270363) (lf 138546786959400) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 1004411577682149384) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7718199347) (lf 747687702123823140) (lf 7718199347) (lf 7718199347)) (lf 864780749122306076)) (node (node (lf 819750800901554310) (lf 1116992771199516716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738507) (lf 1004400584578973734) (lf 14832738507) (lf 14832738507)) (node (lf 1711438235534573628) (lf 7453313361573549899818) (lf 1711438235534573628) (lf 1711438235534573628)) (lf 688163))))) (node (node (node (node (node (lf 155653) (lf 14631067738) (lf 155653) (lf 155653)) (node (lf 31338833174565) (lf 12482723884) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717255) (lf 1004411579695415334) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980599005) (lf 972870983906459690) (lf 16980599005) (lf 16980599005))) (node (node (lf 2885787659) (lf 11677319192) (lf 2885787659) (lf 2885787659)) (node (lf 6863008549520194945170) (lf 1135017069340753972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136354006221000) (lf 6789068426640514777096) (lf 136354006221000) (lf 136354006221000)) (lf 3408159)) (node (node (lf 98966046916740) (lf 819740897712635932) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524816023577) (lf 138551351017536) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258149) (lf 101159096745996) (lf 7047258149) (lf 7047258149)) (lf 3490139)) (node (node (lf 221199) (lf 837768490630152232) (lf 221199) (lf 221199)) (node (lf 178126521466884) (lf 105013292728332) (lf 178126521466884) (lf 178126521466884)) (node (lf 16577880275) (lf 747687705076613156) (lf 16577880275) (lf 16577880275)) (lf 1134996726765027356))) (node (node (node (lf 1597579) (lf 900819990696345616) (lf 1597579) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 138551887888428) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 184725470281744) (lf 122607492366386) (lf 184725470281744) (lf 184725470281744)) (node (lf 2105535) (lf 97863514685490) (lf 2105535) (lf 2105535))) (node (node (lf 81000834017453136398098442) (lf 1080963973643681816) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11363464596172608667668) (lf 9150449851752004452406) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 9224371956933029675162) (lf 747672311913824264) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457325)) (node (node (lf 48930482233365) (lf 98966515908636) (lf 48930482233365) (lf 48930482233365)) (node (lf 138001260109979) (lf 963882476215369804) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282160193960349040680) (lf 990910671452045324) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3482023)) (node (node (lf 1564823) (lf 1135009369000722472) (lf 1564823) (lf 1564823)) (node (lf 8486466157489772093634) (lf 111063492804620) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121147447) (lf 8117396144929766834212) (lf 8121147447) (lf 8121147447)) (lf 1597484))) (node (node (node (lf 11074084997) (lf 810733698323546136) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 1117024657037197356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5704933397) (lf 122609103093820) (lf 5704933397) (lf 5704933397)) (node (lf 8658034753) (lf 972878681561825336) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892706439) (lf 113263120072728) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 900825491073138746) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 972852293282758664) (lf 139103053766813) (lf 139103053766813)) (lf 3277117)) (node (node (lf 10537361555) (lf 9298023790048298139676) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977645) (lf 14362001492) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175161549) (lf 7969759133148945661972) (lf 16175161549) (lf 16175161549)) (lf 3408255)) (node (node (lf 319523) (lf 927853678659469352) (lf 319523) (lf 319523)) (node (lf 12175256455500821782538) (lf 122605479100436) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13872528070710259286072) (lf 945846088681275428) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 864791194952532022))) (node (node (node (lf 1122313) (lf 136347495235608) (lf 1122313) (lf 1122313)) (node (lf 131954281660560) (lf 119858445107246) (lf 131954281660560) (lf 131954281660560)) (node (lf 118211661586583) (lf 1004423677276291154) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 990907373722501202) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 14630469656) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 9298276008120105762874) (lf 31339772813337) (lf 31339772813337)) (node (lf 942181) (lf 90166933094412) (lf 942181) (lf 942181)) (lf 3211591)) (node (node (lf 85837127537679366701088780) (lf 9298239962830412316700) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 105014769737770) (lf 1564859) (lf 1564859)) (node (lf 16040943823) (lf 990873288056471572) (lf 16040943823) (lf 16040943823)) (lf 98966985670680)) (node (node (lf 12080947362) (lf 819754091852234796) (lf 12080947362) (lf 12080947362)) (node (lf 8634058123378647646346) (lf 122606552842276) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980599003) (lf 945847186716327974) (lf 16980599003) (lf 16980599003)) (lf 1135012670153392192)))) (node (node (node (node (lf 9518673074317735018500) (lf 16644595832) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 57728185999399) (lf 105558753935404) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998051014) (lf 1004423674323501094) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2072797) (lf 7748542331546732412970) (lf 2072797) (lf 2072797))) (node (node (lf 13624270987) (lf 864790088797028376) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 113261777895476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 6272631650169745866760) (lf 51133398278219) (lf 51133398278219)) (lf 3195173)) (node (node (lf 3691192343) (lf 918820090991181852) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 1117004871196672076) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047274567) (lf 990893079265738764) (lf 7047274567) (lf 7047274567)) (lf 3318163)) (node (node (lf 516111) (lf 12080021544) (lf 516111) (lf 516111)) (node (lf 1630279) (lf 105014500835340) (lf 1630279) (lf 1630279)) (node (lf 16309182643) (lf 7453250307880231714852) (lf 16309182643) (lf 16309182643)) (lf 105564055535656))) (node (node (node (lf 1089541) (lf 1135017066924834832) (lf 1089541) (lf 1089541)) (node (lf 1053944579064422562) (lf 13690830892) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618214931) (lf 1004423675128807474) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056383) (lf 891813885987225656) (lf 2056383) (lf 2056383))) (node (node (lf 3154255887) (lf 109963645501464) (lf 3154255887) (lf 3154255887)) (node (lf 99517816152213) (lf 13423263798) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398294605) (lf 7969759126551875895304) (lf 51133398294605) (lf 51133398294605)) (lf 3457327)) (node (node (lf 48930482233353) (lf 900822190524940316) (lf 48930482233353) (lf 48930482233353)) (node (lf 1126004372998078618) (lf 119860458373196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925227) (lf 738671706776043540) (lf 1925227) (lf 1925227)) (lf 3424633)) (node (node (lf 8191210140627507527822) (lf 12885426216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 122610042732556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712130775) (lf 945846087204700196) (lf 16712130775) (lf 16712130775)) (lf 109964250431534))) (node (node (node (lf 2617319431) (lf 10469212184) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 810743596075876398) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 12818645052) (lf 1761367) (lf 1761367)) (node (lf 17249050817) (lf 972888576092618812) (lf 17249050817) (lf 17249050817))) (node (node (lf 9731956873) (lf 131954818023448) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669479) (lf 8855301948771138011194) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944732) (lf 81367887151116) (lf 138553297944732) (lf 138553297944732)) (lf 3440961)) (node (node (lf 12550627475) (lf 1135017067730141212) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311917) (lf 16912449620) (lf 68723839311917) (lf 68723839311917)) (node (lf 16913400042) (lf 8117369114535909539860) (lf 16913400042) (lf 16913400042)) (lf 89619861667856)) (node (node (lf 1368227) (lf 13825065000) (lf 1368227) (lf 1368227)) (node (lf 129206509478091) (lf 972858889748545556) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905775325369) (lf 6789167522324991524902) (lf 136905775325369) (lf 136905775325369)) (lf 12215148598))) (node (node (node (lf 9740061023700435124228) (lf 102258474057752) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32439284441139) (lf 900819993112264756) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061571222) (lf 122610311299164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301)) (node (node (lf 1220629) (lf 85764860084252) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 1135017070146060352) (lf 66524816023607) (lf 66524816023607)) (node (lf 13060808272824844976162) (lf 909818389160312844) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3195211)) (node (node (lf 121506840682645) (lf 102258474057768) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806208975238779568160) (lf 120959097626716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040714415) (lf 8117513229723985657876) (lf 16040714415) (lf 16040714415)) (lf 1597464)) (node (node (lf 1368103) (lf 98961684070444) (lf 1368103) (lf 1368103)) (node (lf 5167996941) (lf 972882533879054372) (lf 5167996941) (lf 5167996941)) (node (lf 16846250203) (lf 891803992664358950) (lf 16846250203) (lf 16846250203)) (lf 131954818703472)))) (node (node (node (node (lf 1335429) (lf 702640709391581200) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 1135012667535654956) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 122606955495466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007711) (lf 8117540263416377835562) (lf 1007711) (lf 1007711))) (node (node (lf 909820593553129611) (lf 12080021528) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 31339638579221) (lf 131953475846196) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 8117306057544056471560) (lf 138003542139091) (lf 138003542139091)) (lf 3326245)) (node (node (lf 14429642899) (lf 1134992876326191132) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475188) (lf 14631370842) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040911015) (lf 115454224334860) (lf 16040911015) (lf 16040911015)) (lf 3178857)) (node (node (lf 1319055) (lf 918834384642424872) (lf 1319055) (lf 1319055)) (node (lf 1468229559387742214) (lf 105015306240012) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16980582581) (lf 6789203550022498926628) (lf 16980582581) (lf 16980582581)) (lf 138549404860456))) (node (node (node (lf 73733) (lf 9664364560) (lf 73733) (lf 73733)) (node (lf 33538124898341) (lf 13825065004) (lf 33538124898341) (lf 33538124898341)) (node (lf 981902380672499858) (lf 1004411580903374904) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1958111) (lf 990893079265771576) (lf 1958111) (lf 1958111))) (node (node (lf 5301985295) (lf 1080966172666970136) (lf 5301985295) (lf 5301985295)) (node (lf 12416622757) (lf 113261912113206) (lf 12416622757) (lf 12416622757)) (node (lf 68725718605853) (lf 828737102253850632) (lf 68725718605853) (lf 68725718605853)) (lf 3424565)) (node (node (lf 84628054252200188107210772) (lf 9150422815860589019164) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026797) (lf 13825114190) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925323) (lf 738671709728833556) (lf 1925323) (lf 1925323)) (lf 3219847)) (node (node (lf 4362346525) (lf 113263120072744) (lf 4362346525) (lf 4362346525)) (node (lf 13490503816) (lf 14966128652) (lf 13490503816) (lf 13490503816)) (node (lf 16577781975) (lf 7969885242734605287460) (lf 16577781975) (lf 16577781975)) (lf 837768497676632116))) (node (node (node (lf 10134560903) (lf 2953117720) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 9298023799943902789678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 1004423676470984774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1157563659344281792) (lf 990907372917112892) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3422724115) (lf 13690830872) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 1135017069743407162) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 801730896981164044) (lf 778331) (lf 778331)) (lf 3547567)) (node (node (lf 14698373275) (lf 981870486714220572) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 138552827412566) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584211023) (lf 7748461254658811691028) (lf 7584211023) (lf 7584211023)) (lf 878301992559493136)) (node (node (lf 29140078370853) (lf 14630469672) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206375243915) (lf 122605479460884) (lf 129206375243915) (lf 129206375243915)) (node (lf 141303956054201) (lf 765703203097755686) (lf 141303956054201) (lf 141303956054201)) (lf 12483584058))) (node (node (node (lf 110510650499205) (lf 5637505048) (lf 110510650499205) (lf 110510650499205)) (node (lf 92487031319406406334308386) (lf 837768492375031860) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526426882133) (lf 765686706262343688) (lf 66526426882133) (lf 66526426882133)) (lf 3326229)) (node (node (lf 46732801187861) (lf 837755296490520604) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 113262583201856) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892515) (lf 93462515236876) (lf 1892515) (lf 1892515)) (lf 3211601)) (node (node (lf 120957017759898) (lf 113254932512808) (lf 120957017759898) (lf 120957017759898)) (node (lf 11806492703664705568800) (lf 1004392885984198664) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1974511) (lf 990873288862040084) (lf 1974511) (lf 1974511)) (lf 819744752848519196)) (node (node (lf 88859811084653856798556166) (lf 918834384642424876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 761933) (lf 122606553202724) (lf 761933) (lf 761933)) (node (lf 2072701) (lf 6789203553321033809962) (lf 2072701) (lf 2072701)) (lf 13825761358)))) (node (node (node (node (lf 1335431) (lf 9664004112) (lf 1335431) (lf 1335431)) (node (lf 58827026571307) (lf 117661166649388) (lf 58827026571307) (lf 58827026571307)) (node (lf 7583932433) (lf 1004423674591936554) (lf 7583932433) (lf 7583932433)) (node (lf 2105595) (lf 7969822200036403380274) (lf 2105595) (lf 2105595))) (node (node (lf 42334217707533) (lf 109963377033240) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538930286629) (lf 900825490804703286) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410684874907) (lf 6789149491433807593480) (lf 120410684874907) (lf 120410684874907)) (lf 3162411)) (node (node (lf 963870385950048390) (lf 6862999529118679597084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 1117024662405972080) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108016365720617126) (lf 972888576092618764) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3285391)) (node (node (lf 1269903) (lf 1135007169977434152) (lf 1269903) (lf 1269903)) (node (lf 127008023060679) (lf 12818284556) (lf 127008023060679) (lf 127008023060679)) (node (lf 16913416372) (lf 7305739405685070168100) (lf 16913416372) (lf 16913416372)) (lf 105564055535660))) (node (node (node (lf 2483200005) (lf 136349106503696) (lf 2483200005) (lf 2483200005)) (node (lf 1351112876580225060) (lf 14630469676) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 5973385299) (lf 1004421476508172344) (lf 5973385299) (lf 5973385299)) (node (lf 8658067577) (lf 909828286778523704) (lf 8658067577) (lf 8658067577))) (node (node (lf 13892722831) (lf 12885426200) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 119858981978166) (lf 1499191) (lf 1499191)) (node (lf 105181121517887267174711324) (lf 828737105206640648) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3506487)) (node (node (lf 1269787) (lf 864776895999770652) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 131955220676686) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846250187) (lf 8117315071340380995604) (lf 16846250187) (lf 16846250187)) (lf 3441021)) (node (node (lf 10805813393) (lf 1638440) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 1004396185324437524) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 8117477209723059650596) (lf 2039929) (lf 2039929)) (lf 12080930868))) (node (node (node (lf 13355835527) (lf 13422100504) (lf 13355835527) (lf 13355835527)) (node (lf 16174817425) (lf 9150503890549486485550) (lf 16174817425) (lf 16174817425)) (node (lf 135804250415303) (lf 990902981514461258) (lf 135804250415303) (lf 135804250415303)) (node (lf 3219847) (lf 120953259130940) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 1080977167783411736) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 117660227125306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 909817289648668684) (lf 1827031) (lf 1827031)) (lf 3260741)) (node (node (lf 33537050976269) (lf 119857237147676) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 136355548954736) (lf 516155) (lf 516155)) (node (lf 16175194347) (lf 891794094777925652) (lf 16175194347) (lf 16175194347)) (lf 10939924496)) (node (node (lf 88255274378863047984037892) (lf 1117024657037197352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314768011) (lf 1004400584444756004) (lf 129207314768011) (lf 129207314768011)) (node (lf 8389615675) (lf 7453313359374526644262) (lf 8389615675) (lf 8389615675)) (lf 927847087293972544))) (node (node (node (lf 109960357789828) (lf 810743593928343576) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816619602099) (lf 105565196386356) (lf 102816619602099) (lf 102816619602099)) (node (lf 136903762043081) (lf 972852292208394248) (lf 136903762043081) (lf 136903762043081)) (lf 3391773)) (node (node (lf 99516339626117) (lf 10469310492) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279119913) (lf 117660629778496) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990851) (lf 93465468026892) (lf 1990851) (lf 1990851)) (lf 3359063)) (node (node (lf 270359) (lf 109962840096808) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 1004418174752014344) (lf 1630403) (lf 1630403)) (node (lf 2023667) (lf 7305658340891777351716) (lf 2023667) (lf 2023667)) (lf 10940022812)) (node (node (lf 1035927981531652258) (lf 1135007169977434156) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14765629642) (lf 860288695038050342) (lf 14765629642) (lf 14765629642)) (node (lf 14020102025499227422780) (lf 7969822195638356869162) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 1335380))))) (node (node (node (node (node (lf 90119) (lf 14631329882) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 1116994970222805036) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 1004413778718703654) (lf 113813078204559) (lf 113813078204559)) (node (lf 2105597) (lf 990885382684377130) (lf 2105597) (lf 2105597))) (node (node (lf 5033271307) (lf 1080959575597105176) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273753084066) (lf 7600977391653600460852) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136354006221000) (lf 666607515668217864) (lf 136354006221000) (lf 136354006221000)) (lf 3440927)) (node (node (lf 810733704834072708) (lf 837755296490553372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279021593) (lf 9298239982621621616704) (lf 66524279021593) (lf 66524279021593)) (node (lf 827429) (lf 891813885987192844) (lf 827429) (lf 827429)) (lf 3539291)) (node (node (lf 778267) (lf 864790088797028392) (lf 778267) (lf 778267)) (node (lf 178127595208708) (lf 122605478772748) (lf 178127595208708) (lf 178127595208708)) (node (lf 16577880243) (lf 6789167521225479897124) (lf 16577880243) (lf 16577880243)) (lf 98966985670696))) (node (node (node (lf 1335443) (lf 900825488254566416) (lf 1335443) (lf 1335443)) (node (lf 102816082649227) (lf 927853678659469356) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 1004411580500721714) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 8117513246216660074546) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017453136196747268) (lf 1116992771199516696) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101716973740197) (lf 9298023804341949300790) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029609626) (lf 6789167505832317108232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359023)) (node (node (lf 31337759285257) (lf 7084369465202851627036) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260044443) (lf 981896874993287244) (lf 138001260044443) (lf 138001260044443)) (node (lf 13282196222757368004648) (lf 118754235842572) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3539313)) (node (node (lf 1826967) (lf 109964048203816) (lf 1826967) (lf 1826967)) (node (lf 7896134315035445444742) (lf 115461539381260) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986667575) (lf 828752498369429540) (lf 7986667575) (lf 7986667575)) (lf 136350381572140))) (node (node (node (lf 11074183301) (lf 837755296490422296) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594819598) (lf 6715425586424339398702) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241853525) (lf 122609640030268) (lf 6241853525) (lf 6241853525)) (node (lf 8657969217) (lf 990893080071340088) (lf 8657969217) (lf 8657969217))) (node (node (lf 13892968591) (lf 13422460952) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 7527136375461634375738) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053652125) (lf 990866691792273416) (lf 139103053652125) (lf 139103053652125)) (lf 3350935)) (node (node (lf 10537361547) (lf 13423050780) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977629) (lf 14630469716) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980467917) (lf 765693307493105684) (lf 16980467917) (lf 16980467917)) (lf 3473791)) (node (node (lf 352291) (lf 13690830888) (lf 352291) (lf 352291)) (node (lf 12175328513094859710474) (lf 1004411578487455764) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 113643749955258445145505848) (lf 8117540260117842952228) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 109964250497078))) (node (node (node (lf 22541666164743) (lf 138546786926616) (lf 22541666164743) (lf 22541666164743)) (node (lf 131954281660560) (lf 9150666020136072118318) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116066455) (lf 122609640210514) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 990910672257384536) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 16107044888) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 918844288031883328) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 765703198936973324) (lf 942183) (lf 942183)) (lf 3227975)) (node (node (lf 85837127663781805736280084) (lf 9298275991627431346204) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 105015306608690) (lf 1564855) (lf 1564855)) (node (lf 16040943791) (lf 81370840268820) (lf 16040943791) (lf 16040943791)) (lf 100066497314840)) (node (node (lf 11074289796) (lf 837768490630152236) (lf 11074289796) (lf 11074289796)) (node (lf 8634058124478159274122) (lf 1004411579561197604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980598971) (lf 972868784883204134) (lf 16980598971) (lf 16980598971)) (lf 113263121031246)))) (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 963875879145439276) (lf 57727112241161) (lf 57727112241161)) (node (lf 999912930287337614) (lf 122606687420454) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1056891) (lf 7969903260431649685546) (lf 1056891) (lf 1056891))) (node (node (lf 11476885643) (lf 109963242799128) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 12080283700) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 6789140484234552836104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227941)) (node (node (lf 5838675991) (lf 85767544471580) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184565) (lf 13826064462) (lf 136902151184565) (lf 136902151184565)) (node (lf 7047274535) (lf 101162049536012) (lf 7047274535) (lf 7047274535)) (lf 3514795)) (node (node (lf 86441664369572614215221262) (lf 1135006070465789992) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 122606686879756) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980582643) (lf 7969759141945038684196) (lf 16980582643) (lf 16980582643)) (lf 13423370280))) (node (node (node (lf 872488965) (lf 7600977371862391160848) (lf 872488965) (lf 872488965)) (node (lf 1053937981793255562) (lf 1080976068271767596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470512451469814947858) (lf 122607492726834) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 2023663) (lf 909828284765143096) (lf 2023663) (lf 2023663))) (node (node (lf 5301739535) (lf 918836583665713176) (lf 5301739535) (lf 5301739535)) (node (lf 12148170917) (lf 1080973873946427446) (lf 12148170917) (lf 12148170917)) (node (lf 68725718605909) (lf 765686710423339016) (lf 68725718605909) (lf 68725718605909)) (lf 3162419)) (node (node (lf 48932092846089) (lf 7527109337371195686940) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126004372998013082) (lf 131955086458956) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181262891) (lf 7748371182666264117268) (lf 7181262891) (lf 7181262891)) (lf 3449251)) (node (node (lf 1318945) (lf 1116998268757737512) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 120959097602060) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712130743) (lf 972867685371576356) (lf 16712130743) (lf 16712130743)) (lf 11678277678))) (node (node (node (lf 4764803079) (lf 1080949679992307736) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 900819992709611566) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 14966128700) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018097) (lf 990902974870536252) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805715081) (lf 136352864600088) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 9150449853951027707962) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135028616763637916) (lf 972858889278226444) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3473729)) (node (node (lf 14698111123) (lf 7600977378459460927516) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 119861129461846) (lf 68723839311901) (lf 68723839311901)) (node (lf 16108044492) (lf 828743699323617300) (lf 16108044492) (lf 16108044492)) (lf 89619861700624)) (node (node (lf 1400995) (lf 688168) (lf 1400995) (lf 1400995)) (node (lf 113813212455051) (lf 1004421474092253204) (lf 113813212455051) (lf 113813212455051)) (node (lf 17249018073) (lf 765703200144965670) (lf 17249018073) (lf 17249018073)) (lf 13087719478))) (node (node (node (lf 9740061028098481635332) (lf 105557411594264) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 63225610018867) (lf 819754093865517108) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798002144061472918) (lf 666607512983797768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326221)) (node (node (lf 29139004497941) (lf 783712100156768284) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772715033) (lf 7600977398250670227520) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 972868784883023884) (lf 1925351) (lf 1925351)) (lf 3244363)) (node (node (lf 87971467575444) (lf 105557411594280) (lf 87971467575444) (lf 87971467575444)) (node (lf 11806492703664705601592) (lf 14966128703) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8855513644349823500462) (lf 945837292588253204) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 89620666974236)) (node (node (lf 30239724216359) (lf 12080021548) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241755211) (lf 1004421475165995044) (lf 6241755211) (lf 6241755211)) (node (lf 16846250171) (lf 909818391173873702) (lf 16846250171) (lf 16846250171)) (lf 112155823800355)))) (node (node (node (node (lf 1597573) (lf 900805697044971536) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 112163608428588) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583948877) (lf 1004411579963850794) (lf 7583948877) (lf 7583948877)) (node (lf 974959) (lf 972870984980430890) (lf 974959) (lf 974959))) (node (node (lf 24740957888523) (lf 1080962874132037656) (lf 24740957888523) (lf 24740957888523)) (node (lf 33538661834789) (lf 136351522422836) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439131) (lf 738665112659066888) (lf 121510733439131) (lf 121510733439131)) (lf 3162407)) (node (node (lf 12282159239) (lf 783712102706954268) (lf 12282159239) (lf 12282159239)) (node (lf 136352328261814) (lf 16107765872) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577781959) (lf 118753161871372) (lf 16577781959) (lf 16577781959)) (lf 3211625)) (node (node (lf 1564833) (lf 100061195714600) (lf 1564833) (lf 1564833)) (node (lf 118211393167559) (lf 122607492284428) (lf 118211393167559) (lf 118211393167559)) (node (lf 16913465586) (lf 7969795170742057713700) (lf 16913465586) (lf 16913465586)) (lf 98966985670700))) (node (node (node (lf 1409392645) (lf 117657408552976) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 117653516222508) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089988771729391762) (lf 1004413779926663224) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1958079) (lf 101162049568824) (lf 1958079) (lf 1958079))) (node (node (lf 9731956875) (lf 1116994970222805016) (lf 9731956875) (lf 9731956875)) (node (lf 12416622741) (lf 12214501430) (lf 12416622741) (lf 12416622741)) (node (lf 51132995575837) (lf 7305739390291907379208) (lf 51132995575837) (lf 51132995575837)) (lf 3359031)) (node (node (lf 84628054252196339615170568) (lf 9297996768450533867548) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222026781) (lf 1117005965339295822) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925291) (lf 6789149498030877360148) (lf 1925291) (lf 1925291)) (lf 3375485)) (node (node (lf 2214797329) (lf 13422460968) (lf 2214797329) (lf 2214797329)) (node (lf 118760746303624) (lf 1004392886789505044) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577781943) (lf 8117459195324550135844) (lf 16577781943) (lf 16577781943)) (lf 963869287243235380))) (node (node (node (lf 11208302727) (lf 98959536488472) (lf 11208302727) (lf 11208302727)) (node (lf 12953444497) (lf 918844286823923758) (lf 12953444497) (lf 12953444497)) (node (lf 119311441748167) (lf 122608834904134) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 115455700910140) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 1080976068271767576) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 9298077849736501100602) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 828752495148040204) (lf 778327) (lf 778327)) (lf 3178821)) (node (node (lf 8043618171440365453450) (lf 10469670940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 131956025983066) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584210991) (lf 7969822183543728963604) (lf 7584210991) (lf 7584210991)) (lf 109960826740752)) (node (node (lf 24741763391493) (lf 16107044904) (lf 24741763391493) (lf 24741763391493)) (node (lf 129207314800843) (lf 860278799299035172) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153058410315055288) (lf 801731997163995174) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 13087752250))) (node (node (node (lf 79174032212100) (lf 360472) (lf 79174032212100) (lf 79174032212100)) (node (lf 92487031301390908245950482) (lf 102266661453876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106603545) (lf 828737101985054728) (lf 48934106603545) (lf 48934106603545)) (lf 3375385)) (node (node (lf 83418980840614172431630340) (lf 864776894657396764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 12885590080) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 909820588183601164) (lf 1990891) (lf 1990891)) (lf 3244369)) (node (node (lf 120956816408724) (lf 360488) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953526433) (lf 1004393985495842824) (lf 12953526433) (lf 12953526433)) (node (lf 2105585) (lf 6272640672762163413028) (lf 2105585) (lf 2105585)) (lf 878301993364799516)) (node (node (lf 88859811120682653817520134) (lf 100061195714604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 630797) (lf 860280998456541222) (lf 630797) (lf 630797)) (node (lf 70926889361469) (lf 828755793951522858) (lf 70926889361469) (lf 70926889361469)) (lf 13826023502)))) (node (node (node (node (lf 1597575) (lf 109960826814480) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 1638444) (lf 58827831894059) (lf 58827831894059)) (node (lf 184725470298188) (lf 105014769811498) (lf 184725470298188) (lf 184725470298188)) (node (lf 2105591) (lf 828760194950823986) (lf 2105591) (lf 2105591))) (node (node (lf 42334217805837) (lf 918834384642424856) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538930286613) (lf 7527136373262611120182) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407790235) (lf 747672308961034248) (lf 138003407790235) (lf 138003407790235)) (lf 3244331)) (node (node (lf 31337759301653) (lf 7084360458003596869660) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558541550600218) (lf 927853679062138956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642341) (lf 990902974870536204) (lf 66528037642341) (lf 66528037642341)) (lf 3375473)) (node (node (lf 1564827) (lf 864793387331960872) (lf 1564827) (lf 1564827)) (node (lf 118210990497927) (lf 14965768204) (lf 118210990497927) (lf 118210990497927)) (node (lf 16913465524) (lf 7453313358275015016484) (lf 16913465524) (lf 16913465524)) (lf 117658683621420))) (node (node (node (lf 172037) (lf 138548129792016) (lf 172037) (lf 172037)) (node (lf 1351112876580225036) (lf 16107044908) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 48933972369429) (lf 105015709335608) (lf 48933972369429) (lf 48933972369429)) (node (lf 8658067569) (lf 7969939296925250109496) (lf 8658067569) (lf 8658067569))) (node (node (lf 11745222795) (lf 1116998268757737496) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 136351656640566) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492372788570325020) (lf 972852292208787464) (lf 12839492372788570325020) (lf 12839492372788570325020)) (lf 3359035)) (node (node (lf 3959660571) (lf 105563585773596) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 136353267253326) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846250155) (lf 6789167512429386874900) (lf 16846250155) (lf 16846250155)) (lf 3539325)) (node (node (lf 12953329821) (lf 131954818023464) (lf 12953329821) (lf 12953329821)) (node (lf 50033081294923) (lf 1004400583371014164) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528440295481) (lf 909817291662245924) (lf 66528440295481) (lf 66528440295481)) (lf 13087703092))) (node (node (node (lf 11208417415) (lf 112155286634520) (lf 11208417415) (lf 11208417415)) (node (lf 12886327440) (lf 113261375242286) (lf 12886327440) (lf 12886327440)) (node (lf 119311441649815) (lf 1004423676739420234) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 8117513259410799607882) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 688152) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 945846087204503564) (lf 1827023) (lf 1827023)) (lf 3293509)) (node (node (lf 51129237020685) (lf 136349911810076) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 138555109113976) (lf 516151) (lf 516151)) (node (lf 16175194343) (lf 909808493555843092) (lf 16175194343) (lf 16175194343)) (lf 13087408144)) (node (node (lf 88255274414891845003001860) (lf 1135043453861691432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478226456770) (lf 860288694903832612) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255135803) (lf 7969822193439333613606) (lf 8255135803) (lf 8255135803)) (lf 981890282822516800))) (node (node (node (lf 109960827576454) (lf 837765192095219736) (lf 109960827576454) (lf 109960827576454)) (node (lf 100617462112403) (lf 9150449850652492824628) (lf 100617462112403) (lf 100617462112403)) (node (lf 136354006221000) (lf 74773770108936) (lf 136354006221000) (lf 136354006221000)) (lf 3490077)) (node (node (lf 810733704834072708) (lf 1116978477548240924) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279119897) (lf 119859653066816) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990819) (lf 828760191729549324) (lf 1990819) (lf 1990819)) (lf 3424599)) (node (node (lf 270351) (lf 11677319208) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 1004421473286946824) (lf 1663171) (lf 1663171)) (node (lf 2056435) (lf 7453232293481722200100) (lf 2056435) (lf 2056435)) (lf 13087506460)) (node (node (lf 1035923583015338118) (lf 109963645501484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1004403883113906214) (lf 1695823) (lf 1695823)) (node (lf 1711436586065559612) (lf 828755796904312874) (lf 1711436586065559612) (lf 1711436586065559612)) (lf 1597524))))) (node (node (node (node (node (lf 155655) (lf 16107462768) (lf 155655) (lf 155655)) (node (lf 57727112241189) (lf 109964048203820) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 1004418176765280294) (lf 131405532717199) (lf 131405532717199)) (node (lf 17249050845) (lf 93465468174378) (lf 17249050845) (lf 17249050845))) (node (node (lf 5033517067) (lf 819754091852234776) (lf 5033517067) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 112162266251316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16644776136) (lf 666607518621007880) (lf 16644776136) (lf 16644776136)) (lf 3522847)) (node (node (lf 98966516703364) (lf 864776894657429532) (lf 98966516703364) (lf 98966516703364)) (node (lf 106115288719541) (lf 9298276011418640646208) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892455) (lf 909828284765110284) (lf 1892455) (lf 1892455)) (lf 3244381)) (node (node (lf 188431) (lf 109963242799144) (lf 188431) (lf 188431)) (node (lf 178127595274244) (lf 105014366601228) (lf 178127595274244) (lf 178127595274244)) (node (lf 16846315731) (lf 765702100633337892) (lf 16846315731) (lf 16846315731)) (lf 107214597963816))) (node (node (node (lf 1597587) (lf 105562780467216) (lf 1597587) (lf 1597587)) (node (lf 129204361715851) (lf 963882476215304236) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 1004413779524010034) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056431) (lf 8117540267814424346674) (lf 2056431) (lf 2056431))) (node (node (lf 81000834017453136398098436) (lf 1135007169977434136) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716973740181) (lf 918844287360794678) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 765686707470549000) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408175)) (node (node (lf 48929945329673) (lf 819740899725983772) (lf 48929945329673) (lf 48929945329673)) (node (lf 855786745484361882) (lf 13690896460) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13282196226605860044840) (lf 6272631656766815633428) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3252619)) (node (node (lf 1564815) (lf 918839882200645672) (lf 1564815) (lf 1564815)) (node (lf 8486430125394151096454) (lf 122609640030220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712130803) (lf 891802890870947876) (lf 16712130803) (lf 16712130803)) (lf 878301994572759086))) (node (node (node (lf 90169886703749) (lf 864776894657298456) (lf 90169886703749) (lf 90169886703749)) (node (lf 11745452199) (lf 6862999539014284247086) (lf 11745452199) (lf 11745452199)) (node (lf 5973385237) (lf 120952655151164) (lf 5973385237) (lf 5973385237)) (node (lf 17249050873) (lf 972886377069330492) (lf 17249050873) (lf 17249050873))) (node (node (lf 1187857) (lf 117661166649368) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 864793388674187322) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553297944780) (lf 738671705165299724) (lf 138553297944780) (lf 138553297944780)) (lf 3375425)) (node (node (lf 12550643867) (lf 1080973872201596956) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311925) (lf 16107044948) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980517069) (lf 801722101559345172) (lf 16980517069) (lf 16980517069)) (lf 3506559)) (node (node (lf 417827) (lf 1080976068271767592) (lf 417827) (lf 417827)) (node (lf 12175328519691929477130) (lf 1004413777510744084) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16712130777) (lf 972867686445547556) (lf 16712130777) (lf 16712130777)) (lf 107214598209590))) (node (node (node (lf 22541666230281) (lf 98959536521240) (lf 22541666230281) (lf 22541666230281)) (node (lf 16107700368) (lf 6863008549512073887796) (lf 16107700368) (lf 16107700368)) (node (lf 9076798002144061571270) (lf 118760074444888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178765)) (node (node (lf 14161240211) (lf 16643981336) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 13423345728) (lf 35737953558569) (lf 35737953558569)) (node (lf 843811) (lf 828753594659684364) (lf 843811) (lf 843811)) (lf 3293511)) (node (node (lf 85837127663781805736280076) (lf 98959536521256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 12818571324) (lf 1564847) (lf 1564847)) (node (lf 16040911055) (lf 8117459186528457113620) (lf 16040911055) (lf 16040911055)) (lf 13423370264)) (node (node (lf 98967120789636) (lf 864790088797028396) (lf 98967120789636) (lf 98967120789636)) (node (lf 1679437) (lf 1004413778584485924) (lf 1679437) (lf 1679437)) (node (lf 16846315739) (lf 990883183661121574) (lf 16846315739) (lf 16846315739)) (lf 1638563)))) (node (node (node (node (lf 1138821) (lf 16913031292) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 12885426220) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998050958) (lf 860288695306485802) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1056887) (lf 909820590197129258) (lf 1056887) (lf 1056887))) (node (node (lf 13624369291) (lf 918833285130780696) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286643) (lf 117659824472116) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 738665109706276872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260709)) (node (node (lf 5838921751) (lf 10469343260) (lf 5838921751) (lf 5838921751)) (node (lf 105565532897460) (lf 1638484) (lf 105565532897460) (lf 105565532897460)) (node (lf 6912794663) (lf 108856349261836) (lf 6912794663) (lf 6912794663)) (lf 3162467)) (node (node (lf 1319067) (lf 864791188308672552) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 105014769303564) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712097973) (lf 8117333094534983532580) (lf 16712097973) (lf 16712097973)) (lf 1335336))) (node (node (node (lf 1409359877) (lf 112159850332176) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578863022218) (lf 1117004865827602476) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668838203410) (lf 105015708975160) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 2023647) (lf 945857082320977976) (lf 2023647) (lf 2023647))) (node (node (lf 5301723147) (lf 102260219002904) (lf 5301723147) (lf 5301723147)) (node (lf 12148170901) (lf 1117002670965456950) (lf 12148170901) (lf 12148170901)) (node (lf 51133398294557) (lf 801715504489578504) (lf 51133398294557) (lf 51133398294557)) (lf 3227955)) (node (node (lf 84626873552489231146975240) (lf 102265050841116) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 136353133035596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1958123) (lf 7969732111551181389844) (lf 1958123) (lf 1958123)) (lf 3506553)) (node (node (lf 2214830105) (lf 1135012667535654952) (lf 2214830105) (lf 2214830105)) (node (lf 14497161414) (lf 122610311200780) (lf 14497161414) (lf 14497161414)) (node (lf 16577880279) (lf 990882084149493796) (lf 16577880279) (lf 16577880279)) (lf 13087653934))) (node (node (node (lf 4765048839) (lf 1116978477548142616) (lf 4765048839) (lf 4765048839)) (node (lf 16040452263) (lf 9150404811357684154414) (lf 16040452263) (lf 16040452263)) (node (lf 65426915254355) (lf 1004418178912763974) (lf 65426915254355) (lf 65426915254355)) (node (lf 17249018049) (lf 111057654333500) (lf 17249018049) (lf 17249018049))) (node (node (lf 87970662170760) (lf 138551887888408) (lf 87970662170760) (lf 87970662170760)) (node (lf 135801968418983) (lf 9298023806540972556346) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297830044) (lf 747687700647411724) (lf 138553297830044) (lf 138553297830044)) (lf 3506497)) (node (node (lf 12550627467) (lf 112160655638556) (lf 12550627467) (lf 12550627467)) (node (lf 33538661785629) (lf 131955757547606) (lf 33538661785629) (lf 33538661785629)) (node (lf 16913350860) (lf 7305739396888977145876) (lf 16913350860) (lf 16913350860)) (lf 810737552788455440)) (node (node (lf 1466531) (lf 136347495596072) (lf 1466531) (lf 1466531)) (node (lf 129207314784459) (lf 990873288258060308) (lf 129207314784459) (lf 129207314784459)) (node (lf 17249018041) (lf 7453250308979743342630) (lf 17249018041) (lf 17249018041)) (lf 1135007172595253302))) (node (node (node (lf 9740061028098951421956) (lf 13422133272) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 63225878470707) (lf 100067638165556) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 738665108095467528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277077)) (node (node (lf 46731190542357) (lf 810733698323644444) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136297) (lf 112163071557696) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 91266444738572) (lf 1990887) (lf 1990887)) (lf 3457359)) (node (node (lf 990879889489084564) (lf 13422133288) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 96718788228421268288241696) (lf 122604673400840) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974385) (lf 8117540251321749930004) (lf 1974385) (lf 1974385)) (lf 89620667007004)) (node (node (lf 30239724199943) (lf 837769590141796396) (lf 30239724199943) (lf 30239724199943)) (node (lf 5167996941) (lf 1004423674189283364) (lf 5167996941) (lf 5167996941)) (node (lf 16846119099) (lf 972868785957175334) (lf 16846119099) (lf 16846119099)) (lf 13691543628)))) (node (node (node (node (lf 1138823) (lf 79167790317584) (lf 1138823) (lf 1138823)) (node (lf 32438747504683) (lf 113263120072748) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302231057) (lf 909832139498405930) (lf 5302231057) (lf 5302231057)) (node (lf 974943) (lf 828760191998033970) (lf 974943) (lf 974943))) (node (node (lf 24740957921293) (lf 1116991671687872536) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661834773) (lf 138550545711156) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139035) (lf 6272640657369000624136) (lf 138003542139035) (lf 138003542139035)) (lf 3309863)) (node (node (lf 14429642887) (lf 9150368772665060474908) (lf 14429642887) (lf 14429642887)) (node (lf 136352328261812) (lf 16644636792) (lf 136352328261812) (lf 136352328261812)) (node (lf 16577781927) (lf 120952453562380) (lf 16577781927) (lf 16577781927)) (lf 3309929)) (node (node (lf 1826977) (lf 12214255656) (lf 1826977) (lf 1826977)) (node (lf 127007486189767) (lf 105015708942348) (lf 127007486189767) (lf 127007486189767)) (node (lf 138555110080692) (lf 801730900605157412) (lf 138555110080692) (lf 138555110080692)) (lf 100066497314860))) (node (node (node (lf 2483134469) (lf 119856431841296) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 688172) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089990970752647314) (lf 1004418177973239864) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9445859000902036996286) (lf 7748524324844804292664) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731956871) (lf 109964048203800) (lf 9731956871) (lf 9731956871)) (node (lf 12148056213) (lf 1116992771199762486) (lf 12148056213) (lf 12148056213)) (node (lf 68725718556701) (lf 7453313342881852227592) (lf 68725718556701) (lf 68725718556701)) (lf 3424567)) (node (node (lf 84628054252200188107210760) (lf 900825489059872796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311931) (lf 117661569302606) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943819) (lf 747678906030800916) (lf 16040943819) (lf 16040943819)) (lf 3391869)) (node (node (lf 4362346521) (lf 117661166649384) (lf 4362346521) (lf 4362346521)) (node (lf 118760746303624) (lf 860278798225293332) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577650871) (lf 891802893152731172) (lf 16577650871) (lf 16577650871)) (lf 963877534721294388))) (node (node (node (lf 13355786375) (lf 100059182333976) (lf 13355786375) (lf 13355786375)) (node (lf 16174817455) (lf 13423198254) (lf 16174817455) (lf 16174817455)) (node (lf 135804250415315) (lf 945866978798223434) (lf 135804250415315) (lf 135804250415315)) (node (lf 3187075) (lf 990910671452045372) (lf 3187075) (lf 3187075))) (node (node (lf 5570453523) (lf 1117004865827602456) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 113262180548666) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 90163980304396) (lf 778319) (lf 778319)) (lf 3195205)) (node (node (lf 1286173) (lf 1134992876326518812) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 136354072559706) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7449960527) (lf 8117396136133673811988) (lf 7449960527) (lf 7449960527)) (lf 109964250185744)) (node (node (lf 55528357437477) (lf 16643981352) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416439435) (lf 1004393987374891044) (lf 120410416439435) (lf 120410416439435)) (node (lf 2056315) (lf 828753594928267302) (lf 2056315) (lf 2056315)) (lf 1135009371618508858))) (node (node (node (lf 900799099506311300) (lf 136347495268376) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92487031319405306755432466) (lf 900825490670485556) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882073) (lf 74770817318920) (lf 66526426882073) (lf 66526426882073)) (lf 3424537)) (node (node (lf 83418980840616371454885892) (lf 109961632088092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023605) (lf 1116998268757901376) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925315) (lf 972870983906312204) (lf 1925315) (lf 1925315)) (lf 3162451)) (node (node (lf 120957017759892) (lf 136347495268392) (lf 120957017759892) (lf 120957017759892)) (node (lf 17248559289) (lf 122604673794056) (lf 17248559289) (lf 17248559289)) (node (lf 1990771) (lf 6789149506826970382372) (lf 1990771) (lf 1990771)) (lf 837759151358033948)) (node (node (lf 127005875364007) (lf 12214255660) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241755149) (lf 860285396503117862) (lf 6241755149) (lf 6241755149)) (node (lf 1711438235534573660) (lf 7305739408983605051434) (lf 1711438235534573660) (lf 1711438235534573660)) (lf 117660831105108)))) (node (node (node (node (lf 1204363) (lf 9664036880) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 131954818023468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 184723188580368) (lf 122606955855914) (lf 184723188580368) (lf 184723188580368)) (node (lf 2105583) (lf 972875381952970802) (lf 2105583) (lf 2105583))) (node (node (lf 81000833945388945089052676) (lf 100061195714584) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 864791189650931766) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675210) (lf 7969741112153366380552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309867)) (node (node (lf 48929945346057) (lf 900818891990007836) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816351084699) (lf 113263388508236) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642281) (lf 111057654333452) (lf 66528037642281) (lf 66528037642281)) (lf 3408241)) (node (node (lf 1826971) (lf 109963645501480) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 108864469516300) (lf 127008023109831) (lf 127008023109831)) (node (lf 2023543) (lf 7748461263454904713252) (lf 2023543) (lf 2023543)) (lf 119857706909740))) (node (node (node (lf 303109) (lf 85764591550488) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 16643981356) (lf 1433647) (lf 1433647)) (node (lf 6241820755) (lf 122607895380024) (lf 6241820755) (lf 6241820755)) (node (lf 8658067521) (lf 8117513249515194957880) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892706443) (lf 1135012667535654936) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 138550679928886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766861) (lf 990866690986704904) (lf 139103053766861) (lf 139103053766861)) (lf 3391803)) (node (node (lf 6107144219) (lf 8855301932278463594524) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 138552290541646) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772246187) (lf 765693304540315668) (lf 15772246187) (lf 15772246187)) (lf 3359103)) (node (node (lf 12953329809) (lf 136352864600104) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 828743701672427540) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500640313) (lf 7969939285930133831716) (lf 66527500640313) (lf 66527500640313)) (lf 837769597188259894))) (node (node (node (lf 13355901063) (lf 5637472280) (lf 13355901063) (lf 13355901063)) (node (lf 16107700398) (lf 11677630510) (lf 16107700398) (lf 16107700398)) (node (lf 135804250415255) (lf 122609103339594) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 8117540281008563880010) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 136347495596056) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 138550948364346) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 972867685371379724) (lf 843877) (lf 843877)) (lf 3342661)) (node (node (lf 51131384569877) (lf 138548935098396) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 9298276037806919712880) (lf 516143) (lf 516143)) (node (lf 16175194319) (lf 945837291111677972) (lf 16175194319) (lf 16175194319)) (lf 89620666875928)) (node (node (lf 88255274414894044026257412) (lf 109962840096812) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8043708269824413548682) (lf 1004403882979688484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980599027) (lf 8117396146029278461990) (lf 16980599027) (lf 16980599027)) (lf 12886237248))) (node (node (node (lf 109960827576452) (lf 109962840096792) (lf 109960827576452) (lf 109960827576452)) (node (lf 133602945179827) (lf 13423247412) (lf 133602945179827) (lf 133602945179827)) (node (lf 14564376776) (lf 6051198663690790535176) (lf 14564376776) (lf 14564376776)) (lf 3522845)) (node (node (lf 85771907383428) (lf 1134992876326158364) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953443865) (lf 131954281152576) (lf 35737953443865) (lf 35737953443865)) (node (lf 1089999768120737954) (lf 97860561813516) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3539287)) (node (node (lf 778273) (lf 1116988373152940072) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 1004423672310235144) (lf 1728707) (lf 1728707)) (node (lf 1990867) (lf 7969741127546529169444) (lf 1990867) (lf 1990867)) (lf 1080953531236483100)) (node (node (lf 1035927981061849222) (lf 918836583665713196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 105014501015590) (lf 5302214727) (lf 5302214727)) (node (lf 1711438235534327868) (lf 891806189405831210) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 14362632278))))))
set_option maxRecDepth 524288 in
private def p26181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c37a46ed8e4e1bb2335c7270cd51bce39986f289d71cc427546558e62195237bc7310ded18663a286188e231d0c30c470f8e8e1862343c73f0c3113ae38784ea8d0b1c44275418d8d0e0632340c68503191966340818c8017196400546558caa002a18ec35b06391236269848c88a31354228445389aa114a200c4d7080135ae2238d6a9e4707347914f1f89b23c7a788c3631e21040626c81009dcb0d847724ef183963bc2774c3631dd13bfe1bf8efe9d9314b476443df86fa0f7a759c58b1d65036e1b180da9cfb130c73e41e1808a0782129c36704a5078e0e481e2882713742094229839a08a2116c1cd045908ae0e6822a893f136424f43e586fa0f921eec37d07b9103626e840c88171374205441189ba104216ac36505a90b661b282d885b70d9416d443186fe10c2197c363065d0ca61b18328864f0d8c19341ff839607fa0fdc1cb03f508060e58200845f07341174283839e0a0a143c1cf050d10e61bf843888670dfc21941f9839607e21d4c37b075111be26d846e88db136c236446b89b611aa169c36505a50b5e1b282d68517073c1454285839e0a12144c1cf051108c60e6823087570dec1d543a786f60e9a1d1c37b07450e961bd83a487c30df41f043e386fa0f8a21bc37f086d119e26d846688d3136c234437986c20de273cc55f1cf1129e26c84a68947136425144a189b21282252c4d9094939b61be8e6c9e3b0dec78e4eef86fe3bba76bc1cd1dad3a3e26d8e8e9d230d9474846778e5a19da0fec51903f91a0e341818c95472a8c07b46b78e5a1ada792c14702d93c8e124808904593c862a084fe9e3f05440804f1d80c214641d54f1b839e17942ef828a8183030405e80289e3300540f24f1789e200747544ee19e2e3b8442d82e913213b8617f8ee09e2f22dc54d82ed13493c5602181e49e27054405a81aa8cff1b4c33f4f118bca0ca2787c47908e62382786cd71089239924c7c55d0ab613fa395c72d0e55226644c898f10b20bac42b498f86060bc44c74899860a0bbc18088989e170154784c04100e93c1e123822a9e0300f407a8aa39d8e0e1a502caa31e012446502894112660ccc4884f0589b616cc1cd846c9dd7344c2218cca940b3bac508833514090cae1b1832a9e07010c02a807495472a8c17f82e913312a8e4d682ed15453c06452886305ce22f277fc0df086d3bf600a801d00e93bee7768ef09df3010407f8ef7803201d277ac4db09013bce1458029044a053c1964ef180aa07fa777c4d909b610c2776c5170a2618da13ac1c704e93bae19e8349159910d61bf80df08693ba62f2832a9dcf3b9c696843f1a613b9e22484431b813b9632583789dc70dfc21a4ee191360b9c45b470b8a160134292806d0cc71c5c38586629dbf010403d4edd8376131476c432d86c60cb276dc3630bca0cb276cc14702e53b5e29f8091045d3b562808524843f0714041821e9da715a42b284fe9da311dc58b4e759cea04b40938cc89ceb34240928ccc94fb14041c34a71994a34f40938dfa912f39d444b8a7d14d20c0c5384a7d85d20bc453e48979cea225c44382eb11153b3e02280fc9d9b189430d85d49d970d8c2be858106513b260e2808704451b7638586dc8ce31c2c3384ec78dbe19ce36286729d8b13b427785f09cf7146473d4ec381e60592760c55506be02ac1214ebf8c7e0dba0f3c1c9056e079a75ec5e10c8e18da75dc37b09ba136c1d54eb9810e0882356c7310d59079e02281e69d6f02ec0674eb589fe16342a44eb381d210e215fc35d057d198633086d69d6300cc1c24eaf86f6016c06283aa83fb072c030824f03f90f7e0a4814507bd3ab636386a58e821a92755c195034e033a33dc7390cf517862f085df09fd3aa60e581fc9cf7072c73d440f89ba03142074ea78a6615320c3c35d03da15541228187058117b61b185ed0ab618da752c4d906c617bc31b41778af613fc2d4859882eb05d40c781769d47034c07b4a9d85fe0bb454e4ea18a06077274fc50f009e0e4a74ec06b0d16198639986609d37179431b4e998df61d0433a4e9787ea342274ac6570da93a4e2b782609d2316dc08c82d68dd31ba439886d49d1f16dc08c846a8cdf03dc347871b0cdd3a3637487310ccd1cbe33c870d0e5d3a2e29a84ff004608ba083c35d0216168c16085c50d6a1d0439441018bc6128a03fc1070022040203ec07f001a01f2743c37d1d0d3a2606c80fc9d0f14fc04883e081b717b419440d981b603640d54e8388ca16e234ace830d29103e2b5840e9d0b13742b584129ce3073c1578e708d331374207465d8cba1a62373c70b0dcd1b8639886e88caf195c3704e838e621c4a34dc7310d35041600f81048e2b0ac437546e38a160e4232dc65b0e290ac632d86e283c3072415881e083cb07240f246af8e621a5234ec6af0e4e1a720f4c1c903d13a062868524822f044c08b80289cff045408880289cfb178c0a484a29cf701840ff4e7989b20f24207418b8316060c2ed831d0bf639de35e87410e690dc61ac83709ceb39d473b82fd05ca226273bce7515460b8c45e4e7585ee0b7c17a88a49ce739cc1a18331140539ce5648339141d2b1e19c8ac69c7b111421f8e3c9ce303742c082869cdf06440cc81729cdb05140a483e29cd7064c0cd817283b707040ed4e69882a2c326b5c43b088a35aa733c4470705) (q (ReplayFast.packedGroup 6 0x1c0c34886dd1fca2e9480bc443070d3f4e1b18365051a3f4a132c36706c209927f6c50b009a3fb24f1c04d13c5405603586630a45278e1ff839080070c6c0014905920a3f4475589e2a027142c29147158e2a0f12808c57f1dc5403e0ee900d9e760e12805c4f504614026330838680db085401986df0dae199432d806d05e23b52803c2b703d14016276854ea00700340f250018a0214145f846818d6e1a027ffc59509ea15227fec4ed0a993fee39781329ff3182c2ca4ff5807e3fd40ee4ff789ea165a7fac68b0cb62fda7f9cf6303b93fc6026812500d93fbe04180a09fdb1b8c03584190a453fae1b183671e9b14fc0488230976f2edc5944bd58a5a0f125dbcb2f08ee234a158c5031e9a1c0a005c2b100152e2e58684171051278e1b3836104b924164828bd513c60a345db8505007e077c34886dd17160e127f4c05700f52e2e1fa8b8a97ff015c1d443c7810e14b41e34bb7976e2ffa7f3c57f0b293f961b1836501d2162c1454bfb8a6615220ecc1d917eb19ac05040038002000c111869d04ed2ede4828bd504662fd2488c229001e0792482cb8b1fca2fec4f18363032a06741b2836117fe3f9c15b8bb702da056c4818905120e0bac19b89110b26244a7f3c23717e93f9615989e297eb2fd47f1c36306ce3d12346c083014919ae335868c9fc30d941b08fdd8ba20c427ecc60b0b393f5e305859a9fab142c026839297ef142c76a443588aa10d2522c0df0205278e4f18fd517ed278e0f18bd506ca0d847eb836506ce3f64522836314ce278c10b8f4517e93f661b28361061e3f641b08fdd17f53f7e2bf8efe9fbb3f7417382ed11153f7642a82e913093f6e1b28361061d3f667ea8bf706ca0d847ec8bd51faf0a447eb4fd99faa2fdc1b2836103ce2edc1498fd7861e2fea7eac36306ca3f4e2c082849fa30d941b38fcf80aa07e27e6c35b0bb61a1a7e5c6b50d8d3f2658a8b0d083220a22c2c5890b093f1e2ed85fa9f8b06642534f2b8d3210441ea8f2a9f8706ec0b94fc1809600cc0368fbf8cc20e0a7dec1530bde128a7ddc0b5016e00a27dcc5b505b5043e2d2810f05813d261aa82171e91059e1a081669f6f39fc014827d05ad3ed625984af16953ece178810b0b460b027d8c47708f22d0a083c51f020d3b464648ed1162133360af816119993ebe08c846e8287050c0b640e381ce038c0d54fad82e63b640a2822e9f57010407f4fa986c6051c0d54f698186157c7b44fa7828e0cb27d2c149079e12927b7c22d0ac63dba41dcb5b1076106459e4fa38ad603142084e67817e399a155c2ab1e9d3e8618e83710d7e1b227bfcf7f07093e7e29a822c9f3b051c7744f9b8b0216627c9c6c706e53b0e09f84af1d851a0e7c981530d060cb27ccc04b03e925764ae84b9165d3e5e08c846c9f2b17e438d86a68317085c0c54f9387a205442524f9187923e2a7c7cf89026d3e360a681aa9f17186c30f84a51e5b066c34c4167827a176c79681669f1319dc340448d827e12327c3c19b09493e1601c83851f0702847c0c66d0dbd3dfe2928f7d8cb61b5a7bdc1751cd605cc067804100e23d827bcc0bb0abe0e542084f399e720dca7bbc0d902053d561b18f549eeb010444c80289ee7226403a4f718d960dca7b7c53f0d313afe2f18ebe9edb01040814f6b89ea1662341c22d045214fc3414f69873210427b3c395075d058e07781629ecb0dc40b3867d0d9d3d8e79d83869e8f04f47a34f61828605140144f4786823d1a7afc1711ebb15fc21a4f5b83560b341294f59828e3b6a7abc5af0c6d3d562f4832b0b0b161431b4f538ab2090a7a8c1bd1db13d3e02281e89e9b149432d868a9e9718b41294f49827a3d1e2ed831c9e8b14d41154f438c7e3d061b885fb1e7f1c6c36446698cb619a279ec1491d7d3cee34986de891f17741de848e9e733a2c09b4f379cfe0b6279ac5ef094d3cce07781329e631694797c10f08a51a0e0a984a48cf719ec3414f2d8bf619fe33f873c9e570e5c27f4f2980aa3aa2793c10d026d3c4e0a484a49e0f14641d44efb8336033a779c13f096617642474ebf87921292733c3cd01251c761e4840e8d7b1c7435286bd1cce090a0c5c5db0bf6062c39a86a504853ae60d98ea18c8a0dc2392c6d10e493a2e33c86ce9ccf060c18e4a7d8ab20912502c08901221a6244cc05100a606aa3a3c55f08211d161ca846c8e87010c0f4474181d2162c144473f839e3bca39cc1cb1df5041e17881068e6f0734745473389b23c4a398c03314f91cb60e58f068e4f2264502472386b23afa386c52d1d711c0e0e08ea084e3071c13841d9838207621b9c35906e5090e1af8242844707141114221838a0882160c35d058107d60e181f483e7070c0f9424586be0912120c35f048107760e081dc83bf07040ef4279838e09e213bc1c704ed09ce0e3827286df0d641b7436d86b20db21b5c35906d51b4e01e8e66891f134c247418d8da60632368c6d30da119f6386867c8d8b1c3438146798e1a19e2349c6c50d2519b6362866c8ccb1b1433246b18d8a1ac2390c7230e411bbe39186ee8d571c8c35546a38e461a8a359c72d0d651bf639686fc8e371ce439b47018e721c0235fc7390d7d1a8639c86a08d0f1d0434346598e82196237dc7410df51af63a086bc8d6b1d0435a47098e361c22361c71b0d851c1e39387068deb) (ReplayFast.packedGroup 6 0x2d145a18b330ff204342158429089a02bc62a8f1d089e2f4c0918b9d09da141c27583bf0aae317c2008bf707ba0f943788c1f04a60f9c040818d14be2ecc09f821b0149113e317862109b602c46348fb11692175426e8b33205231943fc86d509b22d145a1842b015e113c22686db0e121b7c33682b500fe055c2ec85f3097a182c63544bd891612f462f85f587ce3f922ecc2b5151a01fc26e84db18aa3c7459984d9168a40a46328b6d0c6606a42688b4b0bb2409c635848b18be2fdc1298a5f0ab2100437786190bea3132813c15709b2131c1f390269ddf136c26c84331dde00642778ebaa04f0fe45d98c5f010a02941a88c4ca04b079c5e9501f80ae3aea7f6c3ef07113d4e1c48f3b04e13cfe00f84328ce319c436f4b9d89b61374634835717392fde26c84dd012214fc1f242b78b020a22058c2b7205231945fb842711b902be05780b10ca93b3e79f85f89d67136c26c8eb2985b03740814bf789b2238a5d5c28d053a0a3c14d8bd3185a3b3c5f94ba1832e067c0b94b9d889a31525c8c0b31ea52e3611c8c4c8e2f079c5f9468b875a3a022cec443205231921b6c64506d90ade26d88e081eb136c26e8bb30a020adc5d580f5173a407c38b85bb0b7e2e6415a859d070e1b543578b9116de3fb45d08f1d171a1a2c15d831297230ad40d284db0c5e1374020831304460b6c02a8f1d17211c5e15b8bab01ea407c5ce8bb30a022fdc38b86dd0b3a0e1a80fc43b203a2e9a5cecbb309b613740f38b89040e084c5c68b6f00aa3c740208b91875e01ea2cec03f03ce2e2207acb85007a2ecc28082b71756111c1c386df0ce640bc0cb819f09b203d42dd859d051a164c07b8b9d02da132c0af8bae8b3b00f428083870dae196c5fb86df0d2619cc81784db09ba2e740f18b89040e0a845c680f704e23c740af823317422ebc5c8850b0c1614d4290856f0a9503d65c2803d0a022eac22383870dae196c36f86930ce603d45fb901f17321674817803d0c52067c14682b3055203dc5ce8b890656057c1388baf06aa0cf43058ae281eb2e1401e85011756111c1c386df0d2619cc817862909b6067c2df8b990b3a0a3415982a901ea03dc5ce8b89065611dc138833d15b516765ce859d17090ade5d98501173a409415b9027170a00f481583870dae196c5fb85bb205940be26d84d901a203540698ba7172a162c21c502d807a40ac1c386df0ce616762ce85990c1615fc2c08baf174e2e540af80d5052e03da813c2b71766409c01f8f4f1711409e812850109b6065c0cf84d900fe12040b985bb0c162fdc263871707ce1b741c2501d89b613648134ecf81ba3b3a15bd01d007e00f45c482b7170940765d990250a0240b480e8386a05b0a345d9850120562e1477a85bb17ee0adc38c8b890d260772815c443174e40a62bf8eeea04f037c2194eb386fe3aca812d01f1732408e26d90218ba2120280fc211042a2e2478a8b6ea03b1b5c32d8bf70b763bd27f6c6d70cb61b7c33286d50cae3fb280dcba11e3a2e327f2c4d909ba3f8629983dc9d03015c1d24bf78a02136c26e8bf717423c747408b8c9fbb17bc0a9832c9e8318fc2ec8f409e0f01847834fdb8c9a175274dc6491d353ebe7be85229df7063c77d4f9b809e07ca337c2390cdd3d9627a822e9dff3ef41f24bb1840e148a5d2c42509522e925d6c5e3093d2e9624f848b07e22c925cfc48b16492e4e29a854c971f091c7cf4b838b761202337c2a102b619bc0ef4a698a660f82529c22d09da3aa2525c5e30c6d2926007822c948f121c48c864d0c6d278e0a484a69233121c2d5847e8d87142c4f1468f858607fa345c50d1f3119c633980f48923023c048832c886b16dc7d7435787460eac02b83b884e300fc0ef426f81ae0a5413b826f03bd088e1578f9a83872e4c0e1828d05223f6c5cb41c39736070c11182b51fc22ea4222843b175a2e942bf8fd684473f9401f850503be1a2434d86ad0386088c5c78feb0d5e24143158623033a18c45cb82bd040609c413a84e50aee15e40fa8ba5009e3bfc5cf84a5086a17547fc4271920a001c0fa850d1761088e482831b1d922e8c11182bd172e0ad47f08ba9088a10ec5d68ba50afe124477f422384e609c427480090445070e01f85051fca077c344890506c60d94534831b03862a6415a82bd172d09be3568688843b06cc7b241f181ae15e421741ef83de2e6a0e1c90503860d8c1b2836714da29cc525826f043907be5c38703120a06540ce8b93170605b401f8505052a034c7f281df0d121a44347868b0d261ab433886c30cb607c415c81ef04ee13942bb83570b762ec4342c2071da90d5e7fc8595175a17cc0af835683df034c0f780f7088611242238ba5175a2ea42bf85d11ff107be18d8b8f01a60d941b3836102be0d0419a8bad0c162a94529826f120a070c1b1836703dd07c6069890512320af45cb8fdd0d0a0c6c0f88b8e8d0b24141b18a4683e324140e1836306ce0d841378335149207be0f881ef0d0a1954295808104613f761b283611242111c7ee8ba89fcb08cc534cfe3171d291e1b38a4703da260a533c4f50b2924661b1836506c2299c53483351231197632e86de8e071c0c7f28b86a03304947804fe586c60d942c082ad05091c0e0e890010e062ec210ec1f1043a13aa7e9c4f50a9d1c0e1b28e7117063f4c01f8905040e))) (q (q (ReplayFast.packedGroup 6 0x1c2421e84710a161434310862f0a122dc42ea812d0b7e237a284c7090a12143428581270b021a3c0758197033e2db40b6815b107d1a3e286850b015e0a3428384db09ba2e0460182c3050e0064347412189b6137409047098a161434378902301ea142c2868b71024a142c2869029023a110c46e46ff85363102284c50b0a1a10ca214c21303b9048e2218428815f02bc285850d02461bc42e88ef50de1139e15d82c3184a034c13a44e5980610be02a868e8247142c2868123085340a408e4123887a142c28684df09ce10a421984df09ca035401e8f01070e048c36a86df0dee19cc21780f7151a164c7da44e789b210cc06a803d1e020e1c09186df0ce603dc0ab8a8d0b26132a21ec50b0a1a40a408e843d086502be285850d015e10ce13c8b6c8243309478e8bf8815f02bc285850d0de22dc4094862f0c4217542df88e6815f14342858b7109be10cc75980af16f203d408e80d50886406208ec4db09ba301c78e8c4e815f10cc759850b0d16313c5c28709088600f42868b7109be3d8c759850b0d16313c221803d01aa2da4238850909be139427384d1070e3c0436a86df0242047437b8673085e10b407b8453027e1bfc0c680af15120ab43fc8b8d84220772544c4dd15112dd61568742886714342858b71170a1c242198c03034a18bc16b85071de214342858b71170a1c245bc8125042a10cc42f850b2052110c62744338a1a137c28384db09b2137478e8ebb0d162fe45ba801901a6049478084430866301a5bcc4db09ba2de478e8b74970b03ac07a4b819e3a30025b8c4db09ba30cc78e8bfc96db136c26e901a964b0a9c6164b23840e084c5ba4a9f807e3fca3fcc4db09ba1fe24b9c43f07da2e7a07ac27901e9113e32b8e9e871f2e1413cc4d909ba09e45fb80fd0a660f940078a9f00720e3c0f28bd8871f113c26c84dd0a660f9400b8081001e3f941f380b1071e1b7c3368973013e055c26c84dd0a660f9458ec01f001e03fa4b9c0c703ca25ca227cfe507ce02c422780c91639029611b816101492c767f284d909ba14cc1f2800f07ce3fbc11b900717c52a7e0f28bb4945312cc5a249219efa0e12377d00d03b50f0636f866d1fdd03f613c80fd046a08e45fb8c1281fb09e47f283e7006e02c4281892109b209e426e853307ca007c040800f1fca0f9c1e08037016219b434980a50db60a340ab80fd0ddd26561ff838c8bb3176436b472d80823bdc08141f38a1a012c10681f2897b140c0ed444f8cda1b7c1c7c501070909e613c838f089e00e40f384bd17ce0fbc04280b117c608dc5ec8535203a2fa42808629033e182c3f6854b17b60cac0e380d70e5a08ac117838517ae096400780170daa1954025897380ea2dca25ec0b10a0218a40cf82350472182c3f6897307ce0e14609832b0dae14d4396865b0a9630042b7850d1761113e05880390a020e3c13c844f132a1b7c33684bc944f14d411744bd89b2182c4b984cb07ce055c0528085097926564b983e7070925ce26c860b098d113e05884d90a0600dc30584c709960f9c0ab844f12431b7c1c2444f806e140c3368693014a076c36d80850422081c22747f98a1a142c5eb8f1d17c91fb62c082af1fad0e461f7838484f302c426e8bc70e1202143f6850100720fbc1c286d50cae1ab437083ff07220e341e2800700922ee4274852b0a5a2eec123872d1f3e07e418c800f0576079413c8bb5177a0b0c5e18bc1047208444b947ed871e2f1c5e2808501620fbc01c8501070a1b5c32d86df0cda137426d8f1d17721c2426c87ed0a4a148c30584cb02ae027c20c80c9166e2ccc5b884730d162f323f6c207041a2ed478a8b708e13136c26e850d0a162ee478e8bc482633e24098468b89b6137434546f189b613746048f1d18a11676020842b80aa01ea214c4db09ba143428583bf98163c74629438f81621bc438487f907f60fbc01c80b10a0240a4631808509b6136426e892116462c9458e87ed071210a421583bf0daa19542758049071e1672490c3ef2052318c49084db09b228a42138a269243079c5f7823918911fe63848085205218a41f883fb0a0200e43fc8921070a1b7c3368995014a079c5f482391889265626c84af165524861f88b268ff310fc5d247178a6a152a384d02918b231741fb843f07f62c9a378d029032e067c26c8bd1178e05bc5e4848b0dde10fc4a946ef97a205845e146db8a0600dc0ef41f1891607c22ecc65b0a4116762838ebb18a5155e2c080dd055e0a2225ec1e717cd113e6218295180a30d461382c31ce11006282827087830fe47f241239692136c7d840b1989a048c5f9902918ca02c421d8c6909b612042e88c3f0536048c5f98505007e40a463280b1087e31ac26c860b1766131c5c683e7201a077a091c0b10b3a4092058c0b1024600f401f871717a502c62828bf30162086e15981e2816302c40d28621032e18bc61f821b05ae0de41e082ed05fe2a7a1e0c0b113520ba44ca421b832e067c2c082ad1fae31ac5d98c4d02e605845d589208247048c587838704361b521c6c04f0a1e0e4210dc4db0902174461f902918ca136426e8b4516862ccc3fc842b0852086c62a8f1d075a30345c082091399086e26c84dd071e0e3432a84eb01020f0429583e518bd048e1c386df0cda1b548148c6501622db431981a909b6134426c84dd18d2) (ReplayFast.packedGroup 6 0x10ce2b38432943318d431980d901fd241e1a9890688e7286c51084731431310e510886f08f22862620c0f1184930fe1bf837b08cd30f60e7837f0b1613fa3d1c7a10f4613fa61bc3ab00be0b6a053c0a710ce21cc0798840986b11e443a4c33829210da609c46d1826119a618c089045919fe253819908dd059633f8164985b30b418182f710cd30b643682fd13cd30a61a6890e984f130c7894c259ff6170a611c27b1d21240608c82da814f308c0538900984703b407789ea983f06d440d46e780ae103234bc6970dcd305674c81369827044c21b4c0d803e05143454c0984f63ba2603c27b1dd230160cc82da9807042c15f4c01894a127c0a68ee288a716842294afd89562bf25fecf1d07652fe635b82c097e700fc1c44663809a198c8094be581b2046a5f1c31f03552f7e1ca856c97b73e240994bd981ca06aa397c1370e5e170a5ebc11905b12f4e01f81dc8ddf00fc37746e78a1e3e6a335c6e7147d05ee0718436827300dc09c8fee800300dc00081398cd6076a09ac13902f604d20c0c18102c92f463a082da979b014c2374bc990b603b447b4bc782a60cba330c0611d5101be330806e8d2b012c5d841f38a1a07cc34a85229767190c0db8bb288bb017c22e83a8978b08b45e1c00f002e01ea5e0c05500a60b6a5dec6cb0d660a8a5ddc2f512d91b9e23b8a388d2f1a5c3738e9e97731b2c5dac6b7021d2ece7d98fcb06dd2436178830512d1198e331806a814f03c448640a38ba2121a000c0a70002028a5d8c03300d619847584bab92da25e419b896a974b03841434b9f837605b25cec1bb09952e6602b83a6972b3ebc1c24b8d935e0d5447a4b89802e08b25c1c08d04591c0e2808f7e84df15e413741c38e06070a0f8c43f03e1029604180a4872300e41c847398a023fd2341c5ef0d0518a67e8873889cb039431444299e1e13921dac5050769048e2818428807700ec0914b8180723fb25bdc3631d35123e0a0848e96db14145b64b7989823e925bbc4bf1d7d2dd62608f3c8e1b07143864b7181761d1a5b7c4d91cf92db601f838496d3051c1974b518a023ac2551c50508920ed2544c1bb1ef523161e680bf08191fe602b83ad1dbd1c2e280803f17191c262db8f968e0f16041548598857f168c15f46ff8292128a1d2c05f07491be629b83e48de314441d3468f80b606aa14bc2971a920a54697429785420a5c6ca468b820605ba344c1bb016e06aa337c905040e080c61e4629833e06742dfc5850511142626e80bb035512ee0e5837b0a3217820f8c3ed091607c425d87070df113a626a8b5089cf0cc419a892289cb239c23a8b508867158c27f442f8b0216521dac03f1ea509c626c8f8c81d706ec75b40af837a0de201ac0f501d600d4057838b075e2c3a0f4c5810b2d00d628081e9076a10cc108827117c62e2413c803502b603ac06a829d15450e1e76380f684e3085428080f501d600f406a83870daa1b7c3568673085e13943a18b75051a308c1388b9488670ed40f4850109ce03d4075803d01aa10cc1c386df0ce63c54272cb7709ca2dba273c3b503d203d428080eb007a03541c386df0ce61a4c0918be31712139614e8270886700cc057850101d640247f8442f81aa15e41498f0105da09d21dad02303d214045cc8279006a03ac06a83870dbe19cc1da8bdf1862056c07b828d03c50ed65cc8279006a140407581e901aa19bc618427182b603da0f4c50120522e9c13c803501d60e1c36f869303d230dc13c85012052086c5f48c45054208e413841e984f200d4057850101d60e1c36f86930cca19cc1da8211042a2fa40f48b7a876b00d47f88b7b02462fa40f4c74316ea0a346228c2902b63a8a091c29f03b904865f7815f17c5047608e8bdb0542308a08ec299052e2f8a075c0eb023a0a8481484431889047681480eb0a0602bc26d8447088631848118c3704222e0c7fa40fd882a272a075c443015e40a45f48501007a111c630821b1e2a30dc5bd8ef5042a04942dd870a81a32fdc314819f09b2137419685330512007c1f240af81ea048c07580f501a22de405786f1076a049c46240af81a22de439886d70cb602ba075c0f501d603445bc87310dae196c07e80af9dea03445bc80af0b76174476a821516e103f65bc86f1024e0ee446240eb9dde0472068c0eb188203ac5b680d11e2a2f92068c12109de140c07e80d10076048c337411d88860472068c4db09b2034406a8439023903ae26d84dd1e3a03ac78a8bd681d740a4075838f023a035426e84db1e3a1a2c37884470a0200f45b6866f180103ae07584328243407c0f48121085e2dd45f2442f83d204842178b71203e1bfc21981e9024210bc5b882110a063acc08e803b03ba1a4436e901683d3407c6018055034a18bc13481e905ae07fa0f4d01f18063bc479481e917ca10f6159874283d310cc01d82990a0608fc6018b6d048e305411a808303be1a2434d86ad044213a427340af8a0e143428581e916f2407c05780f4885f407c27240af8a1a142c0f48b79015e0a342838c03085e1d0c3fc442f85320a7c090842f16e107a6057828d0a0e018c3848471087a142410987f901ea049c0f48ebb076a23120f4c00d03d11426057828d0a1614342838509024216fc6018ebb001a03d414c81e90ff116fe38484dd09b63c74238806301ea049c1da885a8a13)) (q (ReplayFast.packedGroup 6 0x3b5c1fd4009801240b248ac04114311bde09b8e8b06d519ce02a903a8963189c316846f0332128a216c4b116890026622852f051a031c0388073075a318412a81bf061a0c1c81d81e50196164430582a9056a286c7f28c5307ce0fec2408c69089605ec77389cd001210b451b90170ce60cf454c81ed14a119ce49381ed122910b66b683b4801300246c38dab1a56369c6bc8cd7038a020c06a803d203500261da803f16da1b5436f86f70ce619b4710842d1ca600246894e219a7e08d4665442d81aa10b42bc8e21001233fa0bdc6350c6611640bd849b03553b9e7738f131ea635b46514f539dd62db436f8693080208d470284491a7d3c4e8078ee68923189c7a984911e25415e22786d4a01f141401f900ea0ab0fa466d5017999e08dc6ba4d6d847208cc672820719f5318662280710c5a164c18a901718c240ea07bc2071ad900260ae80f70012027a07ec9d501fa2712630c59118c21202829c30111cd31162b98c44a07f0a9416d4c93992640fc10982051be13e6e7cd8314a0a32a8417688baa02f0aa480b42eb934a26fc1758990a09f26944df830310b5413613d8f10a09711d44e850358852273280bc315120212020eec503009a07727cdc2a905b531f6656820b192d31c663e820b18e1269e17f82e71141264e42e89a705d2264a78fc24b04bd31466618c9f040e3242622cc51208a18b47cd85930c4e3bec622851304be092c196903513763a6c77accb31bae083471a4c518b263c7c622c1bb1f2e3bec0678eb7173e05cc05c8c511dea311278fd04b04aa06fc1838f1f1f3618b47cb80cf1d6e02dc378846d1da2041e08389ba9f4b3e9480b504b9f36189c3168f971df6144c12f824b065a0c5416d82a513763a6c81850359f2e40d2823c9ab036623ea78fcf9b2059380e159903097ab021c5ea4ce5847208cc6724cc59a2a36b411a8e0298e708cc6394ca19e3e29a2649cca11926081c6624f9b8a5e16442c99023208e09547cd504999c6081467750478a263e5c316825f1da607240e7878f05b60c5464a5045837e3b92819d03318de410e11b8c8aa067410c11a9032a08731c41038c7ca083338c1068ccea07f37241068d80a0470dec1d945138a26408c12781bf04bd40de1068d349e0303542218f009947100479d8b6c992b40fc6518c951912082c6464ca3a06e08441018ca2a06f40dc65d503fa07e0854104820f1b0540fe81f8d77041a369281fc213040a378281eced304bd40ee2898ea8a073144c1278ea8a06f081c64d42b18a1a081c158503585b21c9a819ccad040e325a818d0311982323c1038c9ca06340c46d8820d1af140c610282131bd10f1637483c4a05f2c4423a88c8a05b164c2435013866a404a815cae505fe2302813c025039e3c440aa50259bba390c1068cb89cd339a458441079192295c5558b17162a07b43208106a047093c12f81fb060e3b9280fd01f041a084c6ba501f9b2208146e94fb19f622d2274ecd2f024a36820eec0311d3a0772037ceb1006601ba7a9c1cf1ea53cf62c58f3c83b3020c11a81d8a03b141409c501b809e002c74f501987fe37b26dec3ff1b79405e80c893c9d37405c49b8a07067a2b0a425c84b1d354066564833d141d405e80b8349066a27f280bc909066624aa809c13d0439311607c8c44a01b1b043558b90a0130cd41a489fea00f0cf45624e699cd22c527fdc1b70ed105ee31a863302f5352e15e8d4a9feb140c09c4f339e6623227f9c64506e53ec67d888dc8ddf14143774ff188da3b427f6c4810cfe1322120c21704810a066298281039e10ca140c28118a50b0616086b904813f9615a81749f4b3e944978333121d3f2e32285709f67049c6a64fa586920cd45014f9b87660ee45ef84809e1f3ec478788dc827308d409c4c539e22314c7744f97832206840674f8d87e60fa472643b186f60ec2425c1b70366212a56fcadf066e0d344974adf95be0cd44af4f898bb604f40b2c1650bf53c4e789828a9eff3dfc19b834d12653dfe4b2833515c52f7e2888bde9e8f013c0fa4c6b98d63d1a35cc6ab0d710dbe255836e9efb105c59d4f7b8a5e15227b1cd4d1c2e0a646cc4f539e2600a279ec0e9086d352613d8d4906553cce58b8479161d19fe313862d0cfd3c4e31a863301c22f6277ac4f309f215b275dc37b1d753bbe49e8ac906822c0a4aec95d16b93b5668a83ef1c953b1e28883aa9d7f16041434ebb86fa3144751c0bb08192bfe3218afe960b1c247684acb803e0a2249fcb05127e0d045654aa9821a042c5544e9b917606bc49e4c5189e2314202dc05b074d3a6629c822c9cfb02340d54e7789fa10da6a4c19905ad30f608c8c3d05b50606181818098b30c0c62c4c5f98be19d2635ce771f8d316623c8c5898d314e41154181869203bc2578180988311e46204c65835e3cca630c62d0232318421a837b1da6072c0e782da98c315942b4862d06fe30f476981cb05b50d5e1ab83ae98bf04fc32c470189de13d42b6436f89ae123c2ee8700830306bc0c0836e98b303bc0db834d096e1c8c0c0c6cb0d9e19dc33e818098ab0bd454a411585ae0b5408a8ea897070ca45c1832a98a7053c1164c35947e30d451b4c5189ee15b2627c52f0a9531360a3827b06551c460e581cf05a906060c081328e031c043884c458c6a18cc0b480fb1f7606aa50dc52f0a99) (ReplayFast.packedGroup 6 0x2d8c208417b96aa061c233817b090d3dee0c38b5508ce115422d8f7b0806182c24f4f7b8bc6134431b860b033a128a0bdc729072a10343a384111ef613f44038599083605ec3ad4f7b9ef62d942bf86f49ef7178c0cc84590c16128a75ac81b083627525aac3e7030e2d541ea854e96c70f541be83e70abe1f9c75a4b558d32298e2af8f7a82cb12dc0b2418788ce11c430b84d302fe06243088fb108f60e540c38b5711c63cf41d9806316c61cba394c567073e10420c3c47108f60e544718b571f461d1c21a8a6316aa2aec17885c30e521a9435a818713a5119e2698fc520be416c2bf905d08cd416e3168c3f20b610ca82fcfc509a6104482ec3951625416e26988028deb0df437a4fc589a23f1434c841106fa0f541ca839f207a068e710857f0af6068c2354fc59f8a15fc3168c3f0ac6159c82d84fe9f8b18b47e28466a0b73d9c3f34c198c3e187460c44f389de13cc1cf8e52829b0534014505986aa28ca729c433081610441ea81a11ca613fa7e2c62708063f14235503d8fce13fa202c19b080a129a233c46908ce06843168410a04f14cc1f1501b881610343168f87834211ba796c5e3094d1286205840d0c4e3e1a24fc49f0942189c7964f3582a63cd2804c4d5168519fe205869908aa0e7c0cd85e7094d17ae33f840a8bcf179c2f584fea003157c34c4fe9860a272a7f2c0bb08213ec62698b1296cb18b4201846e96c70b741788e9115752b665b18b6515b20c6c5b34fa18026009407f4f9b89a613545a64f69848e19820b2c0ef02c91bd629984fe883f107c374c6f50dc90f0e01c83c30dd20e127adc5730c6d3d4e0218fe88dd71bcc3754f4d803203fa7a5c00f00e90f0e26b84d307853cfe2698b449e3f08fc1304f13818e01f21e1c08507851b665b686d9083d3bbe2bc8274805b00b4035406d8a1a012c36a806d0d5e3e62502c55f140a3e7a773c41915153aee5c58b0898d331a47a686989d4316342194e8b86ca16b431b4e5f80c214641d34e538b6611b22c1c5870b0618da722c5af0c6e161c237442388461b6637a86d89c4315f42bd86369bbf03e407d80c0987706e4199837094fb02cc53e4c39987630e40d54da38b52169c27f4d818c9e0c340574c678b1a3c82622c5ab18330e543a281a108212f462d0864306e61b2c39585c288a7043423b84528963151c05d8b7101d6015c258855f0d3215047368edf173d2b1e0dd80ce89632dc41cb83951ed20dec2af80bb0d32137432481bb0a8e150412d84b1158e13fc2f08bd10c6e0d942c683150e4e2edc5f5c3f5172d2ea61b283150e4e19bc5ee44b18c92157c0dd85410a8e2dc41cb83951ed20dec05d869909ba2b1c27f85e10962033c0dd80c71e2a0eb45e886371fd62fac8008c191752309e1fa813897a339b431885830b6206ac5b7811b003e0f8a258cb7106f60e5c56385e10a8213fc324855f0376151c05d86991cda0e547b484dd09622dbc1f1800f003e033c0f283ad17a206ac31b85b102352f464828beb040e319a258cb710a82157c2a3839501761a642588f3f07c52b1e2af8b710a8e02ec34c8541072a00841f18b6f09fa009477144b1898612c2541c5ab08d929e629983e494e7145431b4a0b8396094a500cf4b05b527ae533854a8d7f15fc21843318d7e282c4f583311401282e1a1833314e51afe5058ac714f10c7618e8a7706962a0a18ec34306a22baa121c4ed0a9501e603c805100ae10420c1c5310a9505f608c87091d1e19845e841798666085c322855502f2090c0be81831f4105e635386a50d7e1b1c18e81791d4100d601a80b098070cdc479499d91ea26bc1a0899c92c70cdc4b14adf95be3bba5ebcb1915ce0d344a243918a020e420f4c2ad03d12bfe3208afe979b0bc460141238062048a5bcc5e3184d2a6e2db8bd68cc314643304a518bd62de248ac3671eb5144e02b8bcc85d715ac2af825e83b30bac52882ef06022a6a004c915001205ec6229045018e15cc78f85130b263c5431681d90e4e2f5c76888df1375076678a85930a5e0a342a683e71e660762528caaf05ce2ba250cc51f162924560bd902c91bf237c108820b1afd237e6e382031bdd1be617f830111bd19ae3358874889f1b546fb844f1b95124669183ef1cbd0f061e0838482f715cc6228f150a5e002403890450b22182c2a6817b0a26032c066825f0ad215ac50c856b188a01cc0388009075e0fec1bd84911da60ae401089150df212c60a48fc282f7311400485930b2241141d684810196033412f83fb0ad60df40bd8ed30962008437c4a198c5a294450c41d99b4237746848e431bf600dc10381d8987b082c1088d809827377c72282071b452dde008801900f500262b98008941310543f9490b941240244854a51987a3a3a39bc013003601ea319c60b07f5041e54c900f1b590026004863304aa0c1c2c98f33020d18ce0048c450c5a164c18a859105522f0403d8013002a40f2140c0570de100260048c4500e2294412a81bf060e3aec0658e210c16159c29786350c4e18cc3168fe50b22153414084ff0e6e00840128b77023606ac81383c918012dde1ca8745182606645bb4e218a5e15b428883ae9bcb10a47d84dab872a1c22689cdb118c3346411a8e06953339646f282071b5929462898c4500e200243168593062a3e6c08c825f0ad6286676383ae924f)))) (q (q (ReplayFast.packedGroup 6 0x6245b08195167e14bc75e4195a0b205920c4c8d91666254403f8593056a2cfc2ea81650c9e0d34579417989ae04040c3812f12a2065446c84d716662cf426a8b370c2e05fc0c4861101de0f0c23c82dd02f22f2c55982231d2105360a8814c834f040426b81a716190f0e07784791849065626a84d7166e185c0bf81890c2206520d3c10109ae04bc4a884d5166e185c0bf81890c220ebc0cac47108f62ccc59e88d901de3fa4612417985da272a097c12f09ae04042698b3902f21304261854e825f040426b8195161a0ee403184d70202134c59c8179098613d42ca859b1b022bcc59f8b330952184c0bf81890c2217dc39d867711b2272c17f8137088e04ba0cac4d702022c3423884d70202134c59c817909862cfc25484d5166e185c309861108f62cf421788d90bee1cec39585c305ba0bc47488ab282f3040426b84d3167210a40a487f50fe6135459b84d102f22c7c0d385b302e639bc0ca81bb10622e2c20d8f05167611ec4c78405149616520bcc10109ae134c59c87f50fe6135459b84d102f22b5c0ba85ef06c610a452884ff0b66052419582af0b36181431b8ed30d0505e626a84d702022cdc3f984d3167210a43fa8a5109fe16cc0a4861309a205cc0ca81bd15e60f0c59f86050bc6151c31b8b3b14663b4c0bc8a5c8787184c0bf8611066e119a0d3c5e70dea12920c3c10109ae2c32080c3d7020218740c38c3f1832069c1e1861f09e6101c20487e709fe0f5434c80bb08d9102608083c30809101e1eb8101030e30640d383c30c363e445ba86070b2a193c5878b1907ae04040c38c19128a23241eb8101030e3064309818502fe18445eb8164830f069c1e181010c36184c0c2817f0c2213542038f9116ea181c4ac859516a62d0c3278afb030e2382203c4d50ffe20040d383c30202187c5948405169e106c41a8b1101763caa202c64d080d0f5e0d381010c3e186c2e684050792102c1eb84550901101608085cd07861014203c6490b29101608085cd078610143038594880b069c0808f8b0c0a2fea0d3c4050c2e134c0bf81890c2213545a68b13072a069a202c1011f36187c2698b570b9a311458943c3880a15fc080861f0c3a134c26a8b4d20ba0f0a202c1010c36187c2bf83d7079213d430285750a910f5e20584050d310f0e7c38410820304041e184090afe0f5c80d8395161d0f5e08084d3168a0f241eb84090afe13f427d83c302022c9c22b855f080e2d945a38191022e106c4198b0f00e6033a22bc57b0b0213447108ea51fd62b62204c3c30202115c24f851d0ff610cc33f83d509fe16cc20487288a3b0f0c0808f67161d127e1bf837d06f617aa22bc1011e7d0f0e080900882f70c2c0574171872e1bd2080c4570b7605ec26984d5169a04040b883c312b21654214c57d0afe1bfa1e1c4d516a6134425b8b6b0786157c7108594878713542698b4d1ffe0f241fd417182f613540808b5309a62d3422b85bb0c2e184c0bf861109523fe42fb857d0afe1cec395817112b2133c1f383c9094e3cd40cd8adb1cf20d040b38f89169e111c22185c118ae14741e141718afa13d426984d5169a2dd42a7410182f6115c2dd860b09a613545a685e30ffe2004268849f07920f54594817112b212d4623872f02023ef40c78adb06760cd45478afb06f223842148481056a03bc5e5472f89aa3d745e780ef11c105c62f1814916de15fc7ae84ff086605c40c9819514e6104224fcc010afe127a274c1530bde0caa22bc17b09aa115c47044678bf21cf4368837088af05ec27484d309aa2d3422b89590e5e2a3c078874516a62dbc7ae8b6108cd1d1626a817b09d21cbc547874506a228e23a2c5f309aa05ec274872f08ae25642698b4d0b3615f43a28b7514c51d162688b671c411cbe26a845712b2184c0bf86110b2636045a98afb0e5e17e439e86d10e460bfc4e8472f89aa2d4c1a58a3888af1354309818502fe184422b8a8f0b262d4c0b283551471115e26a845715f60d8407781570c2606140bf8611051a01fc2338b5309430d4c0b2446789aa1ffc40084d3169a13442f18ea11d1618dc55c85c905c62efa22bc0ef02ae13543ff880109a62d3430984d1030a05fc308836908ae2d4c2f18ea10b262a3c03f82f516c22efc2e4863688af05941a683551419061e1a6816482f705ec0d0818708ae134c5ab8b130b5611ec3a24457830e134c22b847911c5115e269817b030e2c4c1ca80bb106e185c269817f03121844471846715760bc422b4467886a3cf474882dd08af1cbc03389d2834f0ebc1d9847100c6238c397830513a5061e0bd81a709a2061c710840908ce102c1be84a108ae278c3f38e5293c705ec0c384090942115c23383ae8943061c0bd84090b5618940d384d11c42066c7fc84a288db2c24414841b1629119e3128461080910260d381a109a218dc204837b073e0e543f385e6881311bc24c840a830f05ec0d0862d0ace158c204846d08de0dfc2bf818708f640f20c3c62d02f60684204846f0afe101c7fc84a082f7185c0bf81890c22119c238818702f6278c23d8395081a0f244698b2f0766018c39783051389278e0bd818713c62d5434c49e388ce121c0c3862708ce05ec5b184550806127c4f1855f06f63dec25f8c4e9ef71fbc75084ce96c710345aac3c9161105ee0c3872908ce05ec23d8f7b081a) (q (ReplayFast.packedGroup 6 0x19ec1f3813b06fa0dfc10e87d51e6a13247ac8413004613dc12c822c843b05fc33d8b0d082e1ff409d8027002a1f5410e835b04463e7407f44178ffa12a42558b0d1009087640283bd0fe905fe1f3848e827713ec09d859482c70fb4688413b901605fc5aa8b3702762c342548163082e0874247c4f70a99087627d84f709e2096c3f08643066a08743f8809d0f45105e0bf837f16de1df20b1c17f06fe2dbc3be817f16aa058c3f84413882e1d720b1c37f02fe2dbc58684a9166e066c5aa831906f60df477e83b11fda104c3ae809902c50dbe0db8ff286b70df41bf8e5d088635a20bfc17f10090afe672901682ff0afc0bf87f106b6202c32187fd095613ec27b84f10cf61fd4247836f0e0a156436887af0f4630ec5c4435b8fe21f845e68bbe857f151c0bfc809057e201459d835b10160dec1bf84d30bba2cfc3fe8baf0e1e186436286ab0cb21a1c3e684351002109c0bf468789a62cec5d7880b167e1a1c33a87fd17161ad43b582f1021631920bfc17f0d6b2d843be465989f613dc2788ae1169e1ebc3ae8ec1042e1e8a15fc2bf0fe2202420d875c857f1fc45a787f516760afc402836f86b6202c59f836f0ff90afe2a9880884d31d7405684d306b21ad432c8bd3057e05041348f9d0fa92f4e3be83590eba04fc05686588f530d6c1af87a88e9306bc0da8748979f0be41828a94979b19ec20b4bad8ca202ba59fc37b06fe16842d18b3e815b02b40558bac97970c9c194818f0c360de25dfc25b0eb9203e31f880e81af15e406b435986b20d7c2fb87ae975f154c2aa8bad8fea2b843d74b8b88e22dd43f44b8984b21d725c0c19f0c6d2dfe2828bd28d3b16b416a42778d5e143a06bc0d7063609dc34e8ec896d7051c193449196d612425bac37b075d2dae1f683f71a35185e13d82d505a6189430b4b6787fe1f921d8c3b10fd1143e2878f4696cb079c0ba4b63845a3d625b0cb5500462d5e262840696ab12fc5864b4f86f60df47514b3786fa0dfc796418b867e062a33dc37b06fa2b5a2fbcb3704aa1f8226bc2cb03fd06c62fb904082c706c43fa87d50ed61ff426b80ad06b604f45a6867b02c52d361bd837f0216043459fc7cd086a200259ec18f06f12cde59b87e09677202c3208808967306f47724b3784ae2b841bd8efd07663f22597cc7718e631ba586c37d06fe2eb220bc4170fe92bce1a08fc695c315ac1bd837d018a104a56dce63088635ca56cc37b06fa157c2094ad78abe102a3fbc37b06fe042c08687f695ab031474243bf84f60efa3fbc7c7086a1fda55dcd5d1ac6122c6af4ab992ca0c144284ab38612308a2c1c6370932160a54fc6090c0618da547c3f90d312a2e1a08c6a94c709ec18b4a5d811e0f92528c5150b562ffa525c3f707de316a140c55f050128c629785310c6d283617e898494170b345f14963856a0c5a49fc6470ba924c649f896312620d345704963866a258a2d2c5a5021a305479749ff8dfe03a474749e39b7e110c69741138226238a4e9c57f086d2746316861f0ba90f6605f83d89393163427f44dd8c9e13724c4c5ab0b6e0c4a4acc22d045214f419549518a2a16ac1d5490187ea00e41c248e38b5611aa470c417139520d62a78533085120561fa8d0c8fff00e43f3c5010a1a2e523a2c3e90e891d5611f86608e8b0fd468d43d987b21a6239dc3f917f513862828a9e844300e404180a10cce19b434d86df044213841c24387807a0fdc22483870709152630585488e5f02ec800471992de2074033886e8dff16dc48046b18b76148229fc0910a7e08b22c1c583086d1a06085868117991a9e11480bf18d11a8627a859a8d0700d4710467f89b63d5a32ac585051511961268ea886bb11941d5418d86ba042c0c6461783320caa309c5b105b20b6c13f83168c231a843534607841208342e245f7842641222fac64f0bd706fc1bc4115845208ac00f81148b8713bc2cd45c183f607e42768b888a3b193c057417b8c9e05ea27ec149098605ca279c229011239f226ec30b0b5a175208ac4ed09ea0a2408a44d189a22a54182898889a30be417e89c88943035c777449f8d621c62246c3e919d5115e316867305b1070e0e18b86885f2f940d5442987ea0fa4683440987ea00e41c28f81013d101e53c83fa880b1014518833713fd10161a5833315a9039e0738e771ec10f5e0e68a0a87ab0d940888bd9077f16b416b41db84fa0b4a0dccf6102d9062606c8f6c830f06dc0dc8810812b06245f780951e2a2dfa04acbaf0192065c03181a9019e067c5c2816f01ea00bc1df81870162136c26e83d50a022d445d886d50dbe08343368c0b03b63c741d98755102a025432a43d587ea2eba0e2c1c5010619520cac419146506260c481948713005c7a541db81423fbc0428c1b17ee31720cacbaf006e065428281db0d221b741ea8b81071231721ead02918c6110c13c43898bea0e221e2c0c902710f0e7c18eb0877f136c26e804b009a0efa0d3c3e9078a2db20cacc4904722eba0c3c0d501a6061a0c4c0b1040e00d20c3cc2b1d66318a0c2c60b1a2d05fe257848c82f3317c099412f86ce15a431b410189ae04040bc812f12a2184c0c2817f0c222ccc0c3858d0b1e2cfc54584a111b1061e26b81011666061c26a8b3702f211ec2d581a7073604bc4a887f50fe6184c268818502fe184427f88d901de) (ReplayFast.packedGroup 6 0x85c2fb46598f4207240e581cd0ca335e46e6823519d118663768bd48c1b08fc12e43b18762335a2ffcfe5080d0dc67fd837084df06cc11f825e800715e4001826e8bfb07240e581cd1b9a17de1bf8d86899313e4264825b0a9514960e781cb039a0ca41938625180913ee0e481cb039a32241198c9689ab07240e581cd0466407a0a9c1cf039a054a264c80d09921e840e781cd06aa0cfc3e98b6b0ef513263d0878f0eb6072426488070ca213543bd80970826335a26ac1b3039e07240e581cd16d61f4c10b8dcd1b0e07b40e987cb06b21eea264c1b3047e3a4a1ebcd8107ad105e37f848087af073c0e4830d1f420ae21dec3bd07ae1e641a7877687af0ce419d876e877b1e543d9833d0ee10db63ee83bd0fb106ce3c787ad036609643ad81cb039a0db43d081c90ed2019c819903086db06cc3d68259099106ce0d987ef100e1eb420b8a08836706cc403875b0f5a105c20c87f2836713e42a581b30f5a02e41eb8255001213543ef87ad01720f5c31681cf0396201c1b682dd05e60b9c16a87b086db1eb412a84fb06da1b2c35985250f421eec0e982a28a4b1dec3dd80ed0ed1135625f87ad01720f5c00484d48a3b3f2c392836c89ab06ec0a4852483671eb412a87df0f5a02e41eb862704aa06cc28e8021082e135425484068bbb37741038e428a4b0094009868a8a3b073c0e68b6889ab1eb412a81b309aa200c3e985dd0a3a20347fd8f428a3b1eb420b802116ad13563d684d50f420ccc3e941b38f5a13ec3ef851d0ef6201c0d987ad01720f5c75c86cf0cfa200c7a0880d00121eec76187fa8a3b200c3bd84af0ff513ee26a84f70f361de419e87d089ef13dc3b783350f3113de19983490eed13c63cd87e3067e1f4226ac1cf039a0c9c194819b0c4e0f5a264c01b002601d2247c2351c1d105e062856b07ad104e0e5839319d20ec61038d188727072c0e682351b9a0dfe1038e0686fb0b54169861d00ed054e656831b196102b60a980ac86f71594129435b8bfe18342fe4359860e02ba197c2170aaa1af42b842698c4a187459e832a843b08341098d7e8403091c12f41f58b8e173431b41819d2a0e120bfcb19128a12cc58941798a1a1a1209ac5a90a3504c625784b716b102b60e781cd0bde0cba032c4870e11009e12d8314803b3bec0b64015815a007400a87bd0ade13dc011c5930a9500563f48b75004600742b7876b002a1fd457082608047008c00a876a80470dec1be8ea30fe900561468023015a009c00a837b02061ff4078806507fe17446a74065804602b41be85d11aa100760328791003a04c440487e9026a2efc3f0413586f605e45b882590f9a1ebc0f68023015a2e2c1bd837f0fea29f435486770d6e043c40085ab08de1dac08481b7026d01960638efd20461fa200ec063204604d400e813109e207fc1bd87eb0f1a1d9c3e2825900ca1eac0f6817f1bd6084c78c8d7a82ff04c43e287eb04b21eac0f6837b16e21f941be90190a0207b401180ad0b76142c290871314fa195c3548bb5072504d609a8766826304c43f441358eae019c3c64131815a04c418587e106120dec1bf84350ed60dec1d981b700462e2c031817f0d9619dc09a8137021a1fdc07887b682ff008c27d84f709e20dac3d183430f7904c64048131015a06040278f1715c23bf40bf41819dfa068456c817f82f21e343b3817f00ce1d5a0bfc02306f60df465a8b67196d04c60988023015a2e2c1be817f04b2408c78b8063009e0424214876b0fe206dc09b85470cee203c7b8417f802a007403d8f1904b23c5c64a878c826302b409887e082f30dec77e83b28277182c2a740238ed605e409d802307620dec1bf843508fd05e63e682ed0f2104ee81180238046033409d825b02f104ee27b82dd015a152c323837902f1008e77e83b105ba008c09d817982f21f8209dc0ad06d204c632785f7027501de0c8837880470b7405680770bee1f8428e802280ef0ba417f87868047008c3d48077015a11ec5c587490f220bb43e087c90ea61f1c3d3877509aa043403380ab027a03bc09840778f1a05fc78c8f17003a005403b82dd192905fe2fb82ff0f19008e011817985fe1e4209fc1bb1db104ee1bc81911e2e013a011c79105ba17dc3f080ad0c9e02bc011837903220bb478b87c7009f16b416c402385ba008c05687e10c9e17dc1bf837d1e6a16ec013801d09e200541bd80ff02760a341bc835b099606443be80ef1ace2b6c280850b077e080469d804f0416149439c87131a621abc1568d4b03e904ee16e802309f6166a011c0ad0fc2193c2fb802309ee17941bc818f045a0cb2056c76b043a05fc09d880b17161ff43f887d506b22d345aa8805027e1d740da80ad03021f84325826902f20b7417882fd06f21f343de818f181109a60c085f702761f5410e802309ee2d8c3be4181827e1d74056876b036a08740bf87f116aa201409d87d50bca2d344058b3f06b21ff45c58643060631043de81790efa31343e682691f2505e62698178827f08740bf87f116aa20143b5813b0faa1ff44058b8b09f613dc2788edd0efa04fc32181810f4504fe10e817f0fe22d54402813b0faa3b743be813f0ed61ff407781af169e1fd42698b4d06b22e2c2fb87e10f5e192c0df80b306f20b745ed435b8efa12bc402417981de05e20bfc17f043b13ec2ca417f82fe))) (q (q (ReplayFast.packedGroup 6 0x1d5e646812918fd1a0e74e8c90806b00d43414753806a3dca306c0350c191c1601a870483eb00d40fa4751806a28c22c1c0350b051d3601a8a9e8e9700d4505442f806a10ba3a4c0351eed13ce01a84f28cab00d432a412f806a04ba0c4c03503110f5601a83d48e7300d472245bf806a16fa398c0351c411c3e01a8e8a8d1300d434446db806a2dea31bc035148d161601a85848c5f00d47d440e3806a038a278c03509e118a601a89148c4300d47aa45ed806a226226dc0351dd9136601a8628896700d4259448b806a17b21c7c0351d11036601a80d8870f00d431b41ab806a06aa13cc861209627320cfc40f1edd065e01a81cb0c0218142a28eed082502565fa86da806b2e1401a8095032e067c0b684d90c16132a0d4c01f045d01b60368730834b0b8c550412182420be417988b68243216c17a89a480070c6c001411d82ba0e1a07ac2a705860c4a068c44d20ad02c606483c2806b00d413c87390e1e136c240874d0b262a3403f838f01da255201ac4db01a2379407a8035034a02c40d48197033e30e4105874a81eb03d406880350e9602c426d820d1bca2df207ac0d1006a02c426d843d0e96081c6f28bec81a31d2c310862f0baa1d2421e82790e72164c546858d006a02c4814870f0952136410380f5023a0484068848b12a51d2639c8593006a02c43a581e30e911d3e5bf85051e762fca3a6c27911b91d2e13c89cc8da31b44599474983d62c8c1068b728e7f01b45a84279a0521cfc22482788e7f110407a47398e1e1cfc39c8b4a8e7f1364098873f095a257a39fc4d90262256a39cc70f12aa13645144725801e007c081427984f22e9a387c4a91741122e5f3848b17d119be27a854c8a3b0c0428f851c872719bc1c94651920a312c1038be0857f0afc3284077860e09a46a482d70c3601da382c5751eb51bde2a184128ddb15142fb46d188322d1a35ec58f08251ad643089d708f22732354c25b0e4d1a3e06e82af02051a2e7ee828a8d0f085c8068f488d0b28dc43a847514711a0e02f868e8d0317f40b7467d837a05245b784c31ebd19ee06180288cb319842078e5e8a53106440d45278a52137c293460d8a2229ca00ac0151391039e00a80e68bcf00542f3414d802a05320dcc015037117f600a8f608bf7005463345f7802a368a2f0c0151bbd168e00a8f368b0f00547504433802a10ca292c015151113fe00a8fba89f700547db44f7802a3b4a278c0151ee9135600a8f2089a700544c744c9802a1cfa259c0151d7905de00a8176892700542f0442d802a39fa08bc015022d00a600a80288827005427f43e18b0e124c21c43d9879202aa1ebc1cf03960c2434e43bf9ab2081c69443bd836e1bda1dbc03907050e4e4828bf104162f721bfc5ab08f63f6a1b6c20319de08d46e9435f846a372c1038dfc86bb339c1038d0c86b306745c042c189020eda137c0bb151d0776482868280db082403641a389b6068a0edc47b188905ee18483be82a714541ae41418222076a060c56307b102b600a823f03660302012c4b50859008610981dc80370ba45d940138366004c26487a1042e0dfa009c01b09f2004c010825b0a9900863d0878f00260b04056801b039e0734788802109f2072c13784b107c22de43e98d6d09f200841f081b30392073410b83331b160db43ed4013858202b426281cb0f4207340e482bf036608fc2a3825f167200940f68013058202b426281750f42073c0e68f110f7e0ce415a87b0804b0b0405684c502ea1e840e781cd1e221e2419c82b50f09004e056864b058205d4012801306b2040a055c0bb0d31006e0d9860d099202b41c98649058206cc00d81c90396073400980ab0e961d3410b83390e9e0d6403a875103da35d426a84fa81571e3c16080ad072619240de84fd167213240d981c9039607340bd815303da0afc3d2879f09a605040d980ab06be006c009807509661d820a9c1b301560b741af81cf0396054c3d2879f0f2e134c0a086ff0f3a104c3b04153867206cc10b801b0392072c0e6801300ea0ef41ac876500ce325c645820702a50ef60d980ab05ba0d7c0e781cb06261ee454a87630dfe134c0a081b500ce1ed423b810d1f1d05ee16084c90036004c1eb817b00ea0ef43cb83390f610ef60d981cf039607b41de87950ec209ac0338c98877b06cc10b8339077a1d8a264c1cf039a02b478887d2896706d4340831b0779104e23b810d036a019c7c743bd8366072c0e681ed00ce325a160c2c10f410e4e78f81b285830b040e781cd015a3c440d982170fa50b063d081cf039a02b478887d305820cf41bfc5fd0f1d0b061c981cf039a02b478881b306fe1dfc2aa841306660ef43bc83d7208a0c1c3af878105ba1db43b981ed0216168c16044138bfa1db21bfc1cf039a02b478881c90396096c3bc84f71b9a361c1bf876c87271dec05681b3047e073419e8cf3012e02743ac854704c102b627887a1036607240e680ad042e361c67983930f1d0dc66d782351a2d02b63e984130bee073c0e683270652175c0a380ad09e218fc1b886c90e361dec2fd84b31005104e26485250f8613c43d084c9036607240e5878b03da104c6bc44f18bee1e8426481cf039a0d2c1aa84f116d61de22fbc7a10992073c0e687e30bee0ccc1a487d716d61e0a2fbc7a1036607240e687930cb207b43e785250fae) (ReplayFast.packedGroup 6 0x15cc5bb8405169a0d942d6870f0ea216fc0a38f6d02d916fe1b285bf0be22f040a48edf02d92d362028259200a3ca43158bc31f3e0afc5bb8fd304b6004c18782870dea153c06d87bc880b40142ba801316d60a3412c90051e5218ac5e18f9f057e3f4c2b9825b00261bd435e872f0a622e647d384050fb21ef64cd89431dc21ef23c8c6631f1a250a202cb7114d209647cf825b06c610145a68ba30f222e1a315cfd301960334009807100e614940dc85fd0b3640142ba80130c562dae1b28b698b5a2d5a315c4c701f23f4c8028013056a0dfc771842f0c561bd425344058ca235b420283f5170d2a964d782ed15492d9e7cb817a96c70e5c5b849218a0224842904b619d4a132a1dec10b07792d6637e8f3096af1d4435e4b5590c226ac174899696a30fcc649480f9df63aac75b880e891f0fac2474b4f81b203fa5a6c90516570fd44a147a18bda1e82257cb2b164e12bc4a74b3f836231e259ec643202528165028f9f002e0eaa52ac7310b29292e1cd8480897312e447d49439362250c52a41ef83de0e4c52589c496771e643e2803f19a92cde6fe8d0d046a36922ecc5010bb20e0245ecbcf16460bcc17d88bc9647222c54a4b13811e1f4c61c81ab175240d2585c5b30a352b962d987e891170c14180888a954f0fd482a48c187e60fd4685435d86ba33523e8c7d10e65006e12d8259062a1aa42148a55154e2c2c46089b100362b92578c72f0755009e81f802685032bc46eb417d8aba156c12c866104b6033402b82811d8e01cc1d680130c6a1af40be8804949313b452481e4806b3bec7558035019d006e0f6801a806b00d479184ed0755298e16c8a6305b52be601f8af8961b1b7448046698cd2027a211c90107ea108a582c03f0a1a2be6103879880cb01942424af180661e52575c2c90629198e3cd8147133500c601886628f2b08343ca4ae987d61082570c5ed00f50ec61d88ce895b724d44cd807103712b6627785948cc7084c3314acf851a403a375c505040a1a52210c3ff08421bac5ea4ac5860a0bfc4a04ac39afe36cc38a8db8953f36a438a8da6951f383470486e91ba12a266c58d890dd326541ff86e894e70c1417f8ae893930fa438ac52d010e0ffc38a8994928707b45534935939224d4494833f1285291e2db84809463414c45d492586c60c7c4924a2984521f4c2794a0b97e208d460e4a098b6e046416c82a50dfd216676887fb1cbe1bfa17bc85510b20bdc43149ff992a0e4c26d81fa926b0ccc1a58934880b1014562833f15e127261a48355067a2b3a4cdc99b15d60cfc561499b86960ccc569498f86860d3c1a8894292af150424988068fc31f6c16b47df8fc21f7a4a9c7db05b51fbe4d085db13b1171632085c482633ed40988b4489170d8c1c3848b0fdd0ea632483a9070d24ee1f48d1c926f1d442a54925835603843c345ef8bde2f1a48ac7510be1117e22f83ae91333fdc2a5482b8a8a1f6a412c7310b2d13e627c854a8fa7005c3e9480f806a0eaa1d4c60d075216bc26a480d879a1a62405c45b0901202602e81f8900f1f6c1c3480593a21af418748038c8e1c3a400c561047e06cc1b3864d0bee0e1a3fec2e913351fee2388b048fef136c0ff47f5870e136c3ed81fe8fe70b2c1c341a594f6069445d47f18a621fbe2f484128fd719fc2d984128fcb1f9457a47e98736146a3f2c8bb08ea2bea3f1c3670c1a3aba3f0ce7518da04a463d47df9cea31d23eec60d074d1f6e2da85b1082512962f3814d094914ee29d83868fb317242e783868faf1af429881f48fab14d420947d3803e046a3e8c45f070d174e2e585d3070d1f3e22d85b88f9b0d5445f47cb8d121e6a3dac12d0f691f260048c4e8f8f183426a47c580721e623d3cd190f4e332a3e1cd6b1cae11246b04117822e0e923e0c3551249177e2a785df08251efe07c84fe8f7b0fa471647b98f7237323ddc7510e9a153a3dccd3f1c0e14343d345e18026066c0c9816d0bc23d3a26bc51709ad1ede1f58e008f3f1e7c2a547b5824a35823d9ccb31f6638c2167c1eb120a161416787b18ea2104a3d7cca7024a34fa3d6c1ff0bfa10b40d5479b8f561e6c49b47ab86960d244a547a98f520d2c1a489568f532be41aa893a8f4f00f43cc47a5971a0d241a588fe8f4720ac1a588248dd31ba421047a1823606aa3cfc5f709651e7630287308f370d5457547998a022e523cbc5011f5e24023cac04b0a1a40523c9cd1107fe343a0c0c18113291e461f4900e8f1f17dc7ed478d8bfa06aa373c0510dcd1e2e2f383e489470534251478981c2046a3c3c585050d1e1624e83e58a760f923c1c49d07c908c6192823082ab178c0aa478189de01540298019061e0d947dc870f0bda0c8c144477f829a0f44049477d85320a7c70d477b829e1de60a580288eef023c1f140e78292039a3bac4ff019d09062aa82408ee73f9403c407784f601da3b8c39b075d1dbe25b835a8edb13b41e8854d200a178c38240ad815a094a3b5c2470a7d017602e805903550f7e0cd83df1cda158c2084769892a274a058c03307ea02c23b3c0cd03551d9618f81aa8ec71054519476180820e3a3a3c0c50e8d1d7e04681aa8ebb06f4792475b835617f41c747598b361a842bd857d0e0a152a3abc5ab08f617520bec5b7023205f44ff802909fe053c0d546838d061d5c09681271a51)) (q (ReplayFast.packedGroup 6 0x26dc4df885b036e0c0c23b8bd08973006c7cb8efb00ca011c802845d06ca096412d8c950cc23aa45b880170d123e7c534879b0bf640ac553820f0f6e2cba246c27b064d019603280471375019600d8f971df6011c802845d06ca096412d8065091a1f2c754448d808e006c12c891b0a7e1234584406580363bec023900508ba15d412c90310cc23aa41618b71002e29a47cf832700ca0d94802801316d22c2455382a783a629fa023c45d00360ee402383b304b2198454d8f9704fb013c240404784b2006c1d986610772401422e825b1f2e011c48d8f45140a11ec2db8a62808f006c77d825b0026165c18b80470f4a06ec0b680fb01f21dd2023c25b0026006c22e8259076619842cb83171f2e3bec1dc8365148e0b6c382827d054e175c0238b9f09fe033c0d689c513b212e47a189aa923740c40d8d033203e08dc0d8445d9656246c22e801b0aea096412d80131d563bec2d786a9166e27fc3128942966f26944d884290a7e3b6c2fd8333133d2cae12d83151236150400985f71287006c12c891b0ae61b6c7a2845d0aea096c7558efb1f2e1eec4dd894303f239ec00b868916e229a474d8a4b9f1a2c224a1c2bf16a2250a48dc01b04b240140fd891b192a117412d856f138226944d88ee1069610a429f849c9237006c755891a924b27041a589a49237096c18a80130aea40143b6830e8f2306dc7a1476d8b922d5a22ec45d00363aaa3a2c3330692246a2fdcd031b3208d46fa45af8a8217dc5ba445d88ba006c00983b9076616bc52587908b5f15d42fd86010c19117600d83b3077216bc2ba874508b611723a2c01b04b240140fd825b0ade281464a880f03761e945aa849c86e30dc470245af84b60c5400d85978ba20ee2261c72708522b0a0f7c5351789006e0f783650026006c2a08b7a891f12041d7401b891e3f4c00d8596893b2b0c1fa8d02891f07bc2ba85730e1e18040f7857506ca16b422ec7510a9d05460a8814f0be110161b2842d005206ac07282da83df006c12c825b061e3f3c2618bc31f3e0afc20281ef0d522dcc24787450aea29a4813845d16e2178c306448f84b23f3c7cf82bf200a1d1422ec0cb019a29a48138b7117fe117422d81ab093a1c120f7c4050986096c00d830f019615cc009848f0a8217ec2fb847f0e5207ba247c2591f9e130c5e18f9f057e096c00d830f002640147e986f51dc21d12202c25909862f0c7cf8fcf04b6006c187840516562f0c7cf8fcf00261e3c2a08533091d130e12c8fcf04b6006c18780cb019a15d42b980130ade01c403985af075a2dc43b686a916e62d34261842915863e7c7a2808d124a3ba2561c2bf166e143457c8cd51b0a1f4611b8d98898729a47f084c30bc61f423b6c5af075a09647e7801b0ae6004c09a85fb1fa6166a261c533098516be00d80cb019a15d42b98259158616bc7cf8f45011a24943108ee90b2d16be00d8ac316e62dac5a685750ae6004c3b6849309aa0e1c2d78de49587096c00d830f00263f6c3c785a70a82166a00dc013003615045618b7d86ca2dee3ed8b758c021c12210caa719a233642108cda96d733145b58cf70466337a5b5c237047236323dbc2350f6d2b0e5618b6b16e73f8c12d86a9062a2e5c6178237181d2dae2c9801a958709647e7801b15862f0c7cf859316571aa412d831504b226ec15f8b2b06b92c4e7188d09046e37ea561c01b0f2215cc12c807103f2164c3b683ad16161202261ca6909861f5e3e981aa8edb096c18a86a916c6096403881f90a0e032c066856f0eda1dc42148bb71bba390c2148bb715f236823b6c31514d23f8458985b30ed91e462ba857300261a2e24984d50af60e1a00dc4050196033412d8a8f003603647d545bf8ff63312246c5bf091913361038c60891f0afc3cd8943154e123c4dd401b802615d4802825b080a2a3c56187d71fa64014202825b09ca13343cd801a899b40143eb8fd317862ddc12c8f9f09ca3ca415f825b080a004c5b582b90d7a0a2c3458531099a1e441964b6b84b6101454790050ae6004c35e85310fb12b0e5b4857314a9123e103848f1a311f5e12d8405151e15d42b98a5500e2096c2028a8f200a15d42b980130c061cbc3eb8776951f0d8c7f189350f032f845cd823518211dde1d7895116ad180e7e9900509cb004c37a44c3829a1dda202c7810962150420280cb019a15d42b9825904b6004c2b784c3062e180c020860b02e6149476c8e6f09ca39b42158f450fc20afc35487458852250a301c6030f01130e06384c317863e7c5348603008210ac03d8f33090e015c66289bb0e8a35b45618a8e8c07182c0ba44c3802601c40398525037217f4261860301f23f8401480931fc63d143a681ab18121fac08d47818f0210145a6cfd30b2d1ef600f8a688f0309648028f29080a032c066878117863e7c15f8b4d008201ec02b805316e218bc534806504b2096c18a87bc969b09643c08bc31f3e2ddc7e99005080a033412d8b9f1e4a05245a690270e5e2e64032c06504b61fec4cd8cc4969b0c5414582b88f03004c7e984051ff21492246caa7047212322dfcaa7040e08e41f48d1e880b03342ba857304b6004c2028541096217dc2df862b03de0c3c1b289570f761e0476f817483df2f0c5348b77127e182c30081f51eda07ba315c0130c1614922dfc593080b18ac7e980cd0aea) (ReplayFast.packedGroup 6 0x31c03d802b0e8a1e621c8c01302e605d402085fc822f096433080570196033435880350036151c2ba857304de2e6474087dd022e046437f81ab0646125c76241178036151c2a18035019a032c1fc857304de015c35885750fba09645e283e10cc20f9c12d856f022e125c26541179a262e6428380130356024c08b802b07221e621f0cb9909de004c26085f1028e18bc0498b9f0082045a1e8cd0f046a37fa139cc77046a329a0ebcd8719ae369c5748da882e3338411b8d8e829708e41198cf8813f38c46d082391a1100d600d85430a8e0f9c2ba857304b2096c009856f013e3aac7cb83b30cc200d43ed82db0e0a161437b850703aa246c0b885250f4a052a0b8c25903aa246c009801b1d5615cc2ba85850dee3bec2a3825b02e21e943f68b9e83ab0c847a241718a0e175c1f3856f2062075c76283210297344c3cc87c500662cba01ac259013e0ecc330801b0a8e096c2b7803507f614fc0a580130a4a246c3d283b91d560f9c2e882bf123612743ac828d201e323c39f8db0806b096404f83b30cc23bec755801b0a8e15d42b9825b04de05c428a87e90c1a07541e887a5037613045cf803504e63b121e8c26f0cc2246c7a280351d4a2e720eac575013e0ecc75581710c1a175c2b9851504b219843f4801b0a8e096c81881d71d8a096c2b985470bae075c13784a91df6075426581ad173e00d4139c7ed064d075e25484c1208e07564d58f4313b105c612c809f076619841dc8efb1d56006c2a185470aea15cc00984130c423d140a585a708f61c1440785e71739052e00d83e704b615bc35483151585027e00d85430a8e0f9c2ba857304b2004c2b780cd019601c403981711fa23ca40fc866109b6145c5b182bb075e05441fd814b03aa06ac08c8111059a10b40e183e101023d1418c8ea50902141c27780c70b76132c2cd8157051a075c807809f19c63374669850104e6148a0ebc09f03ae338c66e8cd30a021484139c49f0941075e0eb8b6d0daa1b5c356865b0a42108a04fc2390072027c333866d0d5a1b7c1c284e30a0209cc6cb415189de004c29f842102a20f440d58ec5059a0c9a210c42d0f0606aa0eac25902e23ca42838fd10036151c1f3856f03aa1d64146900f1b621e5c66b41d58aea15cc0b882591e52145c00980cb00e601c40fc801b07f23f4406685470a86136c0a581ab03863d14752842d0102046433083af0a0e0f9c2b78481018e16ec265815703aa36c466b85010a4200e433441d583aa075c5b686df0dae19b432d809f0a4234620a5c4ef02a2125c014814b1d89070e0cc8093085905c60398071019a006c2a185470aea15cc12c825b0026070c1b287db0e0a05c429f8f450bd23a9419082d50af20fec21084ca884734042508d208843004c4b181b887cb08e4692820719d905c60e183650196033400d85470a86004c3ed870500e201cc2028589035605c41f385750ae6096c2b7809307f2149449a898f0f4a122c193851b058a09ec1d68ac30f1e2c8a0e1c17100e601c406580cd0036151c1f3825b002615bc1f2819d06c624147f18a8f15b614941fc8093005203e4187839303861ffc50543e582e201cc03880cb019a006c2a1854707ce15d42b9825904b6004c2b784230e0a11dc1f283f904de108425c87a5098606e42fe847b085d0f962a1854704b6004c1fd8525126a17a47ee848b16c61fa41f2801f02a21e82210c01304b215cc2ba801b019a032c2b7825b07ce150c211847702e235b415f807300e2151c06383f9097211741d68a89046e108222ec25b00261e3c18782b5055206e456d85ef0995108e06580cd002618943f585f70e4e0c545618f9f011a1f5a0b8c07300e2032c066801b0a86151c1f385750ae6096412d80130ade1174358870502e2101400f8589035604643ba853f1e8a0fec2f4832109160f8416a851b075a108c2bc8317206a0a3408345798a8e1e02211c2d51e8a0c6415d80c70f020c5c146842316da1b543568579040e39542508e228af337546f1857904e51e06184859a8eeb1ac40b880cb019a006c2a385430ade096c1f3845d0e0a004c0388073080a16240d58573018e1dd428d87778afa104a3bac119075a2dac3a282788b1306640a8858905b51ac67f1878082e315bc12d801b07ce150c22e80cb019a15d42b9825900261c1423b86b107f61dd40b88b71075e04d43c5847b003e023c3d0417184b6004c12c85730aea006c06680cb0ade0f9c2a1845d08ee1dd435883fb018e1d140b847758e4e0c542fd4171875a15d42b9801309861cc40b84745857e1334211cdb119ae140421146b1802609642b9857500360334065856f04b60f9c2a1845d08ee1c1403980710a8e0fe413783910972130c23d83ad026a179c26581b90b2f17f421744c3802609642b9857500360334065847700e2150c12d8b6b0f1e0c3c3bb87e904f112e618a84c288ef3e7c7a2801f029e122c3f487a087230afc2668db11b52335c286850104160e446cc86d7062a196c358445d802617dc3ed8727062a375c6cc8e350a1a081c59d406580ca0d0c19c834f1251019653a8745067a2472023c333069224b200dc01b0a8211740098b7c8037011c12d84b9124a12e400d8f971df60194023900508ba0d9412c825b134a26c423b86611d522dc400b8689136629a447b809d0f2511de7cb8a9b009e))))) (q (q (q (ReplayFast.packedGroup 6 0x96c00d856f018e281c0a8886f05fe125a107c0310c9a009c00d801304b6096478a839301ce07ac33086731f9e2dc438785af0bae281c4ef8a17144629f431f8f948063009c12c856f018e00c425c815083df07bc1408db1041e3302140c211042a323a0f7ce351b32084c659415182a207660ec8cc1041237a20ecc215041632720a8ce35196614041404031804e193400d801304b6096406680cb00e63c541c980e70cc23ca47e78b7109da16a426d85af0942175c0a883fb095200c2073c0e71b3235e41058db081cf0f8410882031bd1009e0ec825b062e009c07382dd092e380a013c0e70766096407381d90cc240c40138f9704b60c5c15282590cc20c545048fb920060eaa013c2590cc20e5c7cb872f04b60c541b283170026009c309862503de1bdc30140e78a2e039c0ec848681cf3c5428b807300e2076412d8317051a0c541b284c30196033400d801304b215bc06380e71e522bac27781ab029a1204271843481cf0d942918505080200fc34884810dba16dc08c8435070a240453181ab01ce0fcc18e45239af236c466b8da70a020fd448080390dd21b7c6d4866d0a7e3fbc6c34517803628741d784c383b2130c1d6848689c7038c21b44c39e2a076412c8661003630d454c41d98ba2076224bc25b04b2006c0f5866116e2285c4378a07092e277a25cc661076507660ec801b0981127600d8a1c83b312e424e82dd04b6006c03181d9141d127600d8471093a13061dc8a1c893b127425cc3650b5a0c2425c864d0ae6151c398859a89731934250c705093f1d44300854e893b11c4326801b0026096c1878f150ca21db434287711439126600d8974892f06dc53e8ead06d5122e7cb82d888ef368472182131971025601b809488bb117450882ff10ed1176180830510d910be4b6885305d225a2211c6b914f910862ad855d0d790f4640783b2877b07ac0fd83a9920a136a18eca0f121e28fc59e8a0283df19243e38b7083d31bfc330843483b321d41de89f6822f290443a8a3f146e31644874035803619aa018ca41141e1e4443a401b80360794022800f1e2a096412d8f9f1df6045c5cf8edb1f4a045c2a385410062006c78a8eab03ca003c12c8f9f0aea096c0068573039207a431287db07522dc453480350bee1fdc0ec8e2b1c5a375c4e48df483d3006c78a81e5001e045c2a380311d5615d42b987050f76178c8138a4a822f00c400d8f151f2e3bec12d81ef00363c547cb825903c6079400681c9022e3aa40fc84ed006a0ab43f0411780363c547cb8035022e00c412d81e905a61c9c77a89ba838b29cc45b83011199045e00d8f1500623e5c12d81e5005615bc0638035009e3b846eb8e35196614043ca40358436006a018c01b03ca003c12c8f9f00623c5477d80351db601145cf825b1f4900d600d81e5008a3c5477d8031173e09640078f9f04b6078c49a82ad064d00c612c801b1e2a0ecc3308eab1df615d40f280450056003c2b9856f173e00c42a380350a0e2d8c28a860d14d21eec2f18f8d095e379c65f81171cb500d6018801b1e2a3aac2ba857303921a2a018c01b03ca011478a8259076619841dc800f1f3e00ac2b780c700620f9c01a8507063a0f443dc87a70f3233046b28de9009600b432f81c501a607a471143d18ade006c78a81e5005601140f183b904b20ecc330803107ce00d4283831d0a2a3e5c1e88cc11bd208240138e3487a315bc00d8f1503ca00ac022825b077209641d9866100620f9c01a8507063a14547cb80c70a020f4416c8727050232ca1e8c01b03ca00ac78a82590766198401883e70ade01140f183b9006a141c18e85151f2e009a18ec5bb0ba20c743d388610f8a33046b281251c690c764908cc11bd2082471a4117841a1e6201ac0310a86006c78a8eab0aea15cc0e48731082500c612c801b1e2a0ecc33081e303ca0034802854f006214cc5048af08063006c78a83b307723aac2ba81e5001a40147e9854f0a661d4439789510f9d006e01a801b0a8e096c01881171df63e5c0f7c0130f36266c18e81bb173e18bc07d87be83af336411b8d88822f096c00d8547006a00c406686630f36266c18e8b9f06c603ec570403184b2045c00d803107f614fc2a380351df63f0c4dd891b0cc2344c7cb86b10a860f9c2ba857304b6004c2b781d70fb61c140f7847f0e7210d437b84991e7a0c9c76241ef8036150c009856f04b609642b9857507ce00d435881171df63e5c01883fb1f8614fc68985471376246c0eb87db0cc216fc2ea87310f01075e330853f03f207ec770800d0032141c28b85fb01fe160c18a846f0b7611fc3e185d88063045c01a801b0a86151c2ba857304b2004c2b780c707f210840f780311f3e3d146188017019e07e40dd87db16c100c668981d70a0209cc01883d0884319840f7d0311375045e35880350036150c2a383e70aea096412d856f018e0334065811716e207bc1fd853f1a2614042108f291f9e141c26d8151001e00ac0208783070a1e640d586d705920b3432d85fb05721484090888a8843344c15f850d15f2335c3a287c487c3375c1038e3483df006c1fc81170d6200d42a383e70aea15cc12c856f018e07bc68981d707c214045b68f290dae141c32d85210b7629521f0cd13057e2c140eb4117822e0964330801b07f614fc15f8d130a1a015c01a83e70ade) (q (ReplayFast.packedGroup 6 0x17661f385730c9a15bc2dd878d0f2a1e4c0d6878b0ee217646e383e50e9d1e5642587a90f151e4e059816c8f1b0f9c08387e5030e108c5a5478b8d0a27d443985a514691dc63f2834b16951db632687710ed9127e3268309093e1c3c2a3857d0b351e067bf89408e8b181430086428c431d1413380cb0f021e2c12f8267062e0c543c6823f036620ac0048621180e249c129478d84be1c5c62782528f171e043a2831700ae135c329c6530b22065a329c653126d1e0e1758ec68f031d1412f826701960c5c2a880090f022e4c1294781862a1d1402b8612847b027411e47458e8a006c12e85610a8e1d2a3bacca313c51d2e2ba8a5487970e5c1e584128e8b006c18a825d0ac21ce62ba8731094229542da85248e5f16b4202440185421002334ca950cd22a544c082f110a9125e48682ed13f1118e01480e181c2125a22cc46308b20eba391ce8f075a10d2249cae50925188e31886230ba91c46268885c8cd30c1433446fd92de288428f8a1e8df71d44300854a8def07dc09a46e98a6e0f7236ec9e710ce0bfc4b346c7952a261c28f8a808d730b8445246b1979e0b8c4cc42f385f20bcc43646a98d5228fc17e82fb10a51aa654a898b060a224a013c64b004d14ee38087308a6f14dc29d46a58ce63f9226cc9c3138e106440c44c395263b9c41043039776214a090c4c30242136453b42f7917a0bdc352830318a91a9650689ac8d171c3c3fb467f8b1a13dc0a3467592e20be443846718a7a14e43ec466985de221a333c60b1131198e1b285ad0ea119462d185508c07180c29f464386ca201a173c2ff05ce229a317cd2302b635ba310c0090e99184e2a8836509ae168a307c30505da2ada228c45108a510be18f900b051500c6018842e8c0f1f944d382788c073e8c7434031806227c4176886c8be320bc58f8419165900062818000869b0d344c945e9994636b20a3c647028d179e2c982428b97173c3b645bf8dea0fea294c9d50a52272a2d3c43308210f0601c83c0838b071482745a38c0a1d442a645a19d8a0ea224ec7db093916260088ef68b0b28b44b8851f145d160e2c183ed07de33822c1ccdb07ee36ea24fc64d06ca16b424f870e8373004c0dc4151931e05422bcc5151d0505f630e817c8ab3006c3e440b5816a033a0a9c0130ded017e02f81528a4b15040098412875307ac1d44523803609721e1c0330785145e1b2874a83e708340f944fb8e2213ea27fc40f0cc112e6269851a896300f4338838288bb10ec2238d52869b2a7422e4347896212e41a3834d1245136617f888c89ab136426a43e187e60f82273c30311e9138e27680171d51136e4e789a90606217a26cca3105fe0c1458044d59356275c1818860898704844c344b994f60d4c49e44b192be2c0c1a28a96893b1c442d1449988e23fc20d2c1a50932224c16f88a089330ba417a8a6e892f03940d5445d91720b9c44e4425802613fa19ac3350849114e55288be88a31ff44324427884e114453d833b15911146273834514e9109e49e84e7125d0cd64ce834d066a268a212c8ff180623d214bc2971ac236b414c8e1e804339646d68cbd0042391a211c63f1d9e1c8a1f0c3f512750cde2d5893e863b0d1c4bc4281985a21dc62a8a1084b7192426a84930cfd096643a8a3f0606283a122c7eb070d05460a88907142504360868a0e841f400c0fc417d839618943ed84d8828f17dc300838680bb01747544117850221b2059c149028d00d64fb81ed13c100c617f82e710d1006e00d8498804f178c1c3401b893a096c00d8a0f004e00c400d825b08ba096451f89e110ea00d432181b71ef20dcc51986c70ab202cc352824503d607b454d89f6804f006c12d8a0f004e006c0be8117021a164c4f68345121d05f617f8874822f00c41bf801b0026096408b84b102fa0d942d7417d93c228e44fb8a3303da108c087411782fa00c41bf80270036045c43a8a391482083c1a3833713da2d9c501411780620dfc12c801b13c221d451c8a4113ee06dc31f81ed17720dca018c25b0036283c018849c821b30a452040318062043418e825b062a16dc18b8027022e002436d8fa4822f00c4086831d0036045a18ec25b062a04641b28317002606ec18e81bb019601c4039878c863b3e5c77d80cf02da1a2405a821d81f203ec014410d80620b7401ac03504b2006c51f89e110ea28e40868643036e16841b986cb0d8e1bf439586a508a6181c1c58a7d16e228ca102cc51043a37bc1028dc6821b28fc43a8a390c8606dc0868f38850321e41a68840828f06741ac8147122905461a38345122500c624e801b04b205f44f08151050211ec1dc847b00610a0600d887505ba28e410783b305ba0a042e5801b10ea28e412d8a0f036e009c1c5831d1482009c009825b0ae61b6c3a685251f490c7616e83470c7e27b41b983090d962d644fb4281803621d451c83b9041f043412d801b141e06dc013801304b2018c0388073026e28dc33a86770df61b2c1b9860f0c7e11445208425084e28ec0a685e3094e2dbc29f8edb1f49068e009852482fb006c12c847113c205441dc8471003600c4342415186ca24140f689f6806316ac32680130ee20ebc1ca817d03461ec2013c499004e006c12d803108ba340c12c80c71c6a0fd401c850112021b7c33680a11fde02146fa853f1c5900c6018820f004e) (ReplayFast.packedGroup 6 0x188e6ac90371905136e26d86f911ba0c1457b426b84d619a2307d02f161d114e470881a88a321e44bc82ed13f50b9e22982e708a10e8e72f83a28c0f038414345d58df60e1a113c22704a5036e06d84c0874b328c6d2412b81b604ac1d2864d13a23b3438785d50c0e00c22eac01b0ba9181e1d28fdb0b5219344e88ecd0e1e04ac06d825703f6138c4ba45d599720ee438c43a58256006c06d83b90e3232e44ba886f060a2882095c0db074a04ac7ed45b99e3a1f8c1bd4497945e0c1443843a581b630d2093c497024e21da08fc7db05b1036e08f85d50252036c5b5878103ca011458983a5042a16e41dc885a8b732c4c2dc8780874b349472c82371c290e8e54d83a3074a145416c45ef9f3e2daa2eac0db09c60ee44dd45c19726286c12945b98fbe1ed409282371a85026e04e809b1025138e81285b909c6327a062c56b018916e610582091985138e10a82091bdd0d6e1ad885a894f0bb41828aae88bb32e46ee8e431a1208343ff43cf840a26ea062c0c504a50d6e4c882f1137d0b8e1ad826998e208541048cee827f183c46e40db81b604fa094c2470b3e097403b822b09c608a2093c305024d036e06d8013023e193422e859305c607940f382ad00223f6c76685ab0b5a17dc80886071b020de41348257031e244409488dd1ad6133c26583cf094d117606d82e303ca079c0088fdb0b5640441dc845d161d0b8e06d811f1fb616ac2d6827905c6325412e8e7b1fb616a42c7801b02a60ebc7d18eba8b3f091c2e0452791360bbc46644ff870e18342dc44eb801a3d3226ec5f504b912c600384b0889b097413380b904a504b67d18260825304b4094844d0fbd01a6019806884e708e4139403d806600f464144779bfa32941068dca86b7343463a820d19cd036e06d813f87723cca093c2ef1141036e06d83b91191036e1ad813f023e0ee42c9871701b6079c3ef8127025a04a4226cc81046e3212093c44d14e1036e2c987170a96036c34184770d06164c38b812681b70abc0f780db067e2b4223bc12d02520844643435b823e164c1dc8b1883b713fc78e413f8d6a04fc08f8861025a04a42c9827913b216ac2ea864f16aa26ac5598e910696155c642413f823e27442c982790b56175432789d504f221844e689d9135606dc7f9834b13761b24211871b0fde0d6c25484b703b623ec09f8528889b08dc3d9443990ea019c40f436b84ae198217ec2fd13150b865e789d6854f19bc2cc426d84ba06ec05c80ce84d709ac43182e510ad09ae17e86b083e7105c2cd41c184a60982099c24b1d3104ae2d58684815710cc055412794e208cc0f7411f8772047a090c6dd0f4a0b8417c889a823f047c3c9811f1e661e9c4dd411f943a04842dd81e313a23b34093856f003619347ed80130e1e047c65c8da108ee390c2fb81c1130e216c4c885030a4e14ac60f8713026607cc286823f09d609741368e1b1ce235540578bc8823f3f6c2cf8ecd13a21934387801b137629fc64a82e303a607ac5738c8d0256061c1a1836b00ce047c3658bf91045049e09081e3024e11dc4dd41339bba261c3118ecd13a2175438785ab132226dc554810f0d161aec00c86791d7e1df4099412793760a9c09388c8825722343118ecd13a21754398870f0d160ea42d5889b03f639ec00c88c7048e366c75f844d1b26367c13584390bde22aa093c1e302423234033812b024e2c5453f88290f522b9c1a18645177a0dca264c5ab1fb50ef61b084c885c7193464a8ecd09ba095c1de412185c6048426e86dd09ba1e6a3d4cc951d9a193c26e825507790b8e4c5886105c61ea426e89968f530bd44d547a783c611da181c64f06051e9642d82e313211e6e17c82e111411e4e53f89bb179e0bec466478d81ca0cb236eca6b111a0bb44c343038c9a099a144c0e105110bce36e82f306051e0663d8cbd046e32aa35ccbcf05f61ae23bcc43308151ce678a80f68ca70ca419582250ef1146e19a89310ca6147c28d45d99fe60dcc57f8b5a8a371e045668341160d03de07b84c986ce0976264825c893f16b428d449b9dae103a07bc0f7093e0c5418b89630936121c03e8f330e6e2c3c00d86130c162dac37e8f0c893701f400d89ea886f046421a81ab086e125624a849b07f5146e27b85d8893f03dc03e85cf0b92006c39b849e882f13d42a5425f919203b44a240f781ee097c00d825d0f1a0c542b085750e621ce42b080130a86054c3ed81f70a35097e07b83af0f260c5418b82a904be080420b4653866a24c428f8f7e8c2714d438b85590e89097e3c98317062a099c03880cb04be156412982cb0ca6184a3cacd87153e35e23c9c0f70f19127e3a8849e8f1b17441d7441b88363df23c5c54704cd1dd6020816b02d21d4a012c02512a91dc623d8a828edb13b43a7cef106f519fe69f8d371ab61c546ae4621840e396a2ecc6f709650f961f28b268993006c12f447580e6032c3a440f78c42004c07b801b08ea0c3c2d685cf0cc6127e12f867f126d11d631080f7003617242e78593126d111e07084c887cb2ca423a88d2820f3b5408340f780ae3c242c480130c420eb41c582dd00c6099c3268573093e39ec187828d0e62164c3b68ee30b921f6425085cb0bae0f9c28385d90e9e03dc342877481ef03dc4f183e5201d03de13c8447087634e407b8d2c8e9f041c223843b1abd))) (q (q (ReplayFast.packedGroup 6 0x4c609883708c43379c3108dae8ebf190431e89648e8308441714719934e414237cc1f70d391bde1cb85a68117022c2d343c59aca34ac69f8c851996140c1e2445186ca11421ebc3d70d79000e1198002885f023421744af8ad21bda113c567095d009e1b08026817b02f411342518a72094236ec08f0f091b460e687d488cf072c3d644518c92255a167c1cf059d000e14a80028833119c57a437188a225520cac195083220ea099c13303510656368883281af2dac06b4171947a065440f414b829605c41b846db8e3220fa35dc65502c2057c66446b9a086323a358ce9f0cf73a544804679867625aa2fec5fd02e50e661cc83fa820b003c08243999dae024429f8fbd14f200a41cc8fa2850b0a1c3c682848cab3534719815d1a0519367488480808f011c485463f8efa0b5a1f6c23904660fb467a46318a6a314c7a24099813225c2266cd6d099906a60d483868c4723bc4b3833d130517c629a8f451862181c62940e5850e0a140728eda84a30944618443988722a320a5c14b06e10d0e30e83428bd30ebc1dc80571e1117861278c948ba71fc419645af81c20a0a0a2c1450125030e207866101850d8e1b187f10ba516960de839088f30d8c14140bf805202fc406442188420c4a20cc479083116860de81b88b2f20cc41e84ad106d0fbe1f78e4c8adb03ec2cb4493892609122aec745062913ae25584ea88bb14ec2cc402588ba0092061c40d0816030c81d445588aa3c7220ac4150be10b6e3928103085a037416d441b852a38a220cc81111b210644724415883620c420a88388ab73ad44e244a189420e1a05fc0bf0cf5138e20880bf204d02960528da681af17a465180d6896f056c69944b599423f82257c39f161510c62188ee30f7a3002235c34308d512ae0b581690355108624086ff084210d2250c3a90ad90fa61fa83e9167d07f673d81fd0c85124e313849288ef1684754443988722a1a012c025095d119e57e8aee88bb12bc25584b512b511464af84ad12b510e62558a9088433cf47ee874081af36fc6c68db901ae36521bfcda917aa361a052cdb519b202946c440f7861a03da1a1c6250c5a18c412240c59f4639ec0624321860e1ce218ec0c51cf62b52173c60d08250b8e6d78d2b02ba335a16ace7b075d0556180884e803307ec1d485e503d624140fd81f910120ea400b801902a90ac619e835515a506a629e832103521952023c047200e24e20eac4b711f505b604d8970825708dc7f7408981121d7a036c06d0562211a036c3490f99013e22d84fe80230044095806d0d3a013c2d68111056e16040ea859a80db05b4008812b002601b40d241d583aa1b6a0b6c12b002605b416a8beb0b5d0b560b683e7106905b60b6801103c505b6095801302da09261de85ae83ab004c2ad855d002905b6008816d0ade325435d834312ce0c744b6416d8256004c036c3610b5e00c61b087588023004409585bb051a1a7432682ad055e164c027819106f209ec64a8013084206640d0816d066a0754387825d0c52218429e86b10d7a0f9c8024011877a04ac2c9806d002200c45aa42098c7e119a018c1d905ce00c41a59050802301b4095801b0b26193433c856f0022082422e85c709420f9c35d86b90f462072104c011025619341dc85c709420f9c16a411b8a7e0fea008c12b00da164c77a8011021b2b9c50e834b16310046095801b0026108433c84e303ea14c435e8135071632540f28011001e0034156806d04ba0b8c77a859306fe046c10484390492094c23b85e1046e0432124ca2704920c940d581ad107a2d4c3118abe887332540f28011001a046c007825d05c63bd421c825308ee066c2f08237064e1144487443984ba289c1248325035606b436e834b087227dc2d28a388dbb2a844138afb0c4703242d24209841222ea158c34b10a1082643a834b11d1075671a8dd71b3200f4158406d8256360406d82570026164c210864d03ea171c29884a10d7a188c1048975137604ac00d80130842036c0fa85310d7a141c32685c709420f9c6c082570b2615bc1bf8861103607540f282ad03ce29240088bcb20221b743d7806d0df2025c77541d5851a075415f900f0dba1d920eacf9f03aa2c7415c4209992a0ab45248bcb0411188e1f38013025614c435e8d8104ae0b5464a8ef503ce29241718477046e243c0ad862288a30d04501409b813623e404b88188413076410484510f020bb4481834113dd1e06420834110d509a6484834113f9082613481d9046e082222ecd0907ea1172388c48701b504ae388848702550b5600d856f0d72206a0e1c2d505a61f6c0d0853303851df60d081c28e3323f417888f080db01b43e28718841331f410a82091ba51d96689873f191d1c666608de91aca04947e046b98e321ae406487ff19351ae663a80330d72339a38cccbb0192343235cc50d0d711c4e47c834f12e11c461de83b30aea15cc29283bd0ae61d2a35cc7991a1914963ce86010c1a14921a1c6b9135e0d0c4c646f991da085c47946dd91f60d544ec44d189a21c4444782fb11ad1b263c48764824f049c4ba46bb9c6a32cc6eb80330fcd1ae61a8834b13091ad619e8ae28cd30d5419f893284d709ac35c866888a7114c4e246b1a01e323c0928d2a892f125c4b846839b3636146bb87151b3919e623880da80db3464674806d18ed) (ReplayFast.packedGroup 6 0x1142c082ae808b0974038801b075a1e0c22680451e2a024415b8557051a09e429c8335020d0cce1998baa855f004c12e807300e203340658b550e5e12bc20984f70179070e2d6893f0b1a0eb424f402380260abc16e807307b6008c27181c287b70b74066801b0bea0f4e77289ea81ff004c01482af0b2618fc2c786f901fe104c1c883d307b6131a011c25d0196006c393876d0045138e03981cb00e203347e880cb01b200a400d812901fe0e440a2860b0e75100612e8f291dca090a14ec7d3011107ee312861d075207ea0a1cecd13a21a2a091c60b02763f4c802852f1ff201be03781f4815b138c7f0406f8a62177a022c01f001e0894056403b808a32a401d8f151b150116700803b1b16086c67a803b1b1637e40f38d4102b60a747078d41024a140410a8f01107e382c0dd8b9f02861da40ba403b9c1e00ec6548cf50a0a240436f869307ea031c1098123176201bc14680050812055c076807f1a8100ee67a850512021b7c34983f50cd2373c0e58c1700aa0334065803b1bf21ce47008255047210040fc86ef1a820b2419080450eb500ee67a850512021b7c3498e0f0196033460b821100761c2c6a0828d031119a6707820719ea38041fa82390ddd060e0c18c4f0fb2226231ac3f501921baa016c04d005918be822854a89630c2c12e4069896201a22f8c0cb0ecd05de1c381f51ed605da29cc1bb00e601c40dc44b3815a09821b3c22f045213b429c83670965168e31686350b4510d61d184348b6308cc4f2452386ea06aa260cb6b098106d66098c3d0369144611a8dfc858b17c4162863089e7261c48d89e8898b0d8407a838e898305d429e890e8227182c52a40f99c5a38bc4b98e3281bf158462740dd856a037407a810281bb095407c80df01ba07a418985d1022503f615a80fd08e711cc735807e88e70ad419243d193aa19044eb40fd856a03f408982550e4a09e41e8411381ea291474783130226040a1e8c1e10bde25d207ec0f5148a2c9412a80fd062607a424040fd837e0d8407a810301b202ec03f801b019626ec07e847b098a090c1e8432581ea06fc1b08748846313cc19282310a722e0a07ac0f5008a26ea20dc41b074d03d6317837700820954007800d037e0d8400d80f51d6e116e20d83ab08b6006c334441b86c214542888ffd04861d342d840f580820ee2022c04104aa011400780f50cc211cc12a80f506ee0d8400d841b0982116c29186698ea22f7c2ea452381ea0034291837706c21f7400d841b0982116c37d4523808206fc75b44c1a042106e02084c0814b1b5436f86570cda3a7c05240f5808206fc75b862f00820954022800f001a19a433c8523060e1c2420d80f508e73e7c48d40f584aa0114007800d01ea294c42c8b6a8837006c37e8473040a39646e380f5083627a2291c1f9040a40c42918c428cf318bc0208255008a003c006830b03f240c42918a1c8cd3028c317c0410765188e1858738876b2a6c14540d1876a36846cd8cd51aee367c06883b68c0f2e5c5ee901d181d174e71e8e3f087639020eac1d51399173e03e80da8b7304a40f14579898a05d2256c22704b507ee16581fa84e72cbc13986b8894327044da84ad13710e0616482cb03561b7425041a9870215e40d440fb837605cc07c80fb084914f629e8ccd0c5d14f66b08d1502ba395a29bc2430e2e14da18fcdbd1b6d00760dd801c858b0b1418f81aa895739cc2fd4425884a12aa267c4cb0efe133a291cf9f03610d662918986846302341ac853d046116de47b89490a3e251a24dc49b018913fe300860509fd0ce631183390cf223aa29bc0130ba5128629b84a08b63009c203457d849e1fca18fc08d063e3d9414440f781c203da291c96f069e23da034c0331f7e01a2158c6310e2d09a613482b112960cfc495426984d2288a07bc6070e0203da247c01b091d12d64dd8a19162d123e75b8e6888f31894218c61b0df506d60da8c12885f033c05c825c884328ac3b18a3c870306ac070842e836b37241018df0830f061c1c081b5104d0e5633486b512c900d601a89748703061c45d433386660d2c4d142e78f1234620d6c43109690656280838082df06b40b7884a81ef11e43c3404f877a24da018c04f002617442e785c9006218042c683af077a035e3a882e68063013c2e883b91e2a03dc2cd86a10afa105c40085231e2a03dc018404f891e09841de874b0c02181400980d7062616d402783af032a13d439885b10b0215fc0fe856b0ec906562da84f70dea104c3688387081e16dc2dc404f809e123c133826100260eb421086fe81af1d2c305848f04c20ef43008605009e3c54009828d0642164415484f7070e1e141d7860d09fe1bd43688461072a0f840ca80d68f0b1d2c3028013091e098402783ad0f0a1bfe7d18414809f1d2c3028601091e0ee400983b3077a099c130804f06261c1c2cc848109ea07f437f404f8c0218143068591060e104c27b804e8e9727ac247c5730aea0ef4009874b0a8218042928245091d1d2e1de874a8f330ef412244cd899a0afa3c6c49309011e2663b820d19d1013e298804f0ea116d62da812e86730d3c19c88f288430ddc3c28313113215143a2824b049e10823c2c9eb0c0215142c88413090216cc09741d583aa27623c0c0150bee04ba31fc5ad0c7d1d967478c3686e332146b282131a55)) (q (ReplayFast.packedGroup 6 0xe40638b6d0dbe19b4050813f8472039a094c10700362e4c1d7810700e6073c03880cb019a0ef407080290122006c1fd812908f60a742c086131fad04a61d780cd020e008c1de8073039e01c406580e10052022478a8045090227344ba844b08b204fc0948ce71aee08e46eb413f9b3638dc8078443051a1d246a7412980361a5c11f83d304b9041e022802300e201cc08a80cb019a3c5406380ff01c2073c01481070252020401c813f1b4a361428089010dbe19b405082370bf504fe01c8b6d0dbe19b41af80a08253073c0708029018e04a415d813f08961e843bd808f0b5e2b3c341413f827e36946cd8d770a021ac209fc50516da04e42274129825236946cd8d770a02143c32e8900825314145b681390daa372c13b8df6820f0d7466a8d0519e2339c38a8b6d1a0e1b540478106822b008c00d811187ce230421485330a91041e32b86af1d3e143c22582bb0f4103fe1c98606808f186c3138379089901167e880cd00e2006c0228201048e04a452980890b3e0de479482cd05a2186c2768b830229011607f8045004601c4039801b019a10040fb8255047e3c5481c8fd10396032c06380470aa20f9c08881070bfa119c1fc8144820f05441a381070ef61232083c9350a360e92023c1cb018e182c1c888c10222041c02385450e8904462fd8d03044237d2083c77b1db503fe03881ff09de3f4400d8243032e3ff205ecde50981011605e858f008902f678a8045003601c40668023207201cc2fa825d040202f47e881cb019603fc5a782b901c200a426781070b5a09ec314814d1e7a1c8c21881f509821a1456f85fa820f0384223828b0c360c8c3ab87a081ff01142fa801b0402097406680cb00e201cc0dc8fd101b2072c07f856d08f60b52022c01b00e240e402285f5040202f47e887430046033406580730e9214e41a385fb13d902f67e886470d16189437d404580e240e47e8801b008a02f432381430d16171c37d40bd851a166a022c01b00e240e47e881cb09de13d43cf402385ba01142fa8022813b0f2c2d34023808a0b740668ee5013a239c04e88e9013a21d409f82ef013a228409f802306aa0cfc02280cd05f6004c04e8361019601c403980bd0ef601dc0d58843085a1c943ae40bd813a22c2011c13f00260274022825505ba0334065807100e604440a080bd0372008c083837c82230de430d877b065a01dc19585170e86039a05ec2ef0026011412a836105ba0334065807100e6006c05e8885109a22cc45182171e921a1c08886c111b61a8c05f823d11a902f631d804504aa147c05e887d108a15542b8871f0e361dbc45740bd8202011412a80bd1105050617d801b0d5221ec44a813d111104fe04e8860827b040405ec6410aaa0cfc2ed80bd0b7a0cba04ec045013a0c14178813f027a268403b8996827f011416e9045013a0c144ec813f013a0c1431d801312ea011412a80cd00e201cc00d88fb13aa25f42fe84a9031504fe04e8305008a095416e801b02ae41141e881d512ea27544be818b13b104f604e830505f902761708141034a011416e801b208a02744ed897713ba0cf431e813d139d027616e8045208a2d7400d807300e2032c06682dd008a0d8412a81a50282411400982ed038628fc31e8341002606bc16e813d027e027418c8361022208ea04ec63d02ae25740c58167013a296a11dc319017e2cd43438a6083870c645218a6516be2b0419e8f49042e044436086a30d5608f45c88b31017e2d020a0c2e102820bb44eb41418386011205fc6a7017d044600f8141022209c427d861d08ed02fe01480bf079a1df422b41a5808a06944eb8bcf05da070e55e807715b90696022825505ba01c400d81a513b625fc4bb88fd1672277431e818b095216920d2c04505ba01c403981a50386049c4878a9b0b420df4342823a83870b7482282ed04aa006c0e185a1015e169431c84a916ba0cfc07382ab06fa293c0c58ac08477120415588de831715540c541c38632006c4b08917072a2ae43af82170bb60cbc108820b0476184412041a585ba011482282550036090c794402380e601140388129004616820b2c16505fe0c145664165916a0c04454413d8bb606bc09e8164820f0aac07340bd8bb619047e687350bf1011626a82dd00260ef412e81c300363c54121807300e2032c0668013008a041c0d283bd05ba02f401480d901c20ae205ec07300e203340098045020e0974144824b034a02f435e41a580260b743a181a50b5a0b6c0dc834701cd0a26083801304ba0ef4065801b089a0dec2b486bd0eb1041e038801b020e090c0ff41078026006c100825d077a0b7406680cb00e201cc1ea81f70052041c14482af0e450a26039801300e2033406582dd07aa00a414486bd018216b41d583bd075e17343a8428980e6004c06680cb05ba0ef400d841705121bd431f410780e6004c03880cd01960b741ea802904ba006c10090390665011600982dd019a032c038807316aa01141ea8028808b011412e8071077a033481c82b716aa006c10080cb020e0cce0a78629064d0ade00982dd0387070c2c981a4855f046439989d284f30ef43ac41078026007c00d8045040201cc03880cd13560ccc08384a903aa1a040118102820f26ac43089d90fde1e42022c01304ba0ef4039807105ba03340658b5507aa1a743978a9b0386) (ReplayFast.packedGroup 6 0x2361de8f23048e2e3c2cf825d011a0b2429140d780020eca060c501018103465ea8e8d008903065d88005078502f6018807c801701340058fd48167157c31b40af802612b204ec485012b3a441678a9a812712e40a9408f89ce23f2040cef900e7010403983890b123c2c03e80811cd6023c29a8e6b011e004c117868f09d23e747ef83990a9d023e04780af175a187c259408f84ce09742b0825280e7006c04081bb02e605240008bc30082023c2038073208a1542047c00100f6015c3b9861f0bd60baa039c0811cde0104000842b03763b642ab82d302e605240ce8bc3080e29e41f0834d00e50206009816902d60204047800116ee2f0c1de84f0811f09943ba408180360ef43ba40739cde01cc04080010bd1020673781e700822ddc03d807d0856015c34481491fbe040c2e98e6f08d20a34068860f013d01ce02087f90d1e01cc5bb807b00fa2464243847f02061a24237858f186501ce3fc81e7008200040408f0b0e5a1d4c1468073089612042e38d810b26163c2e6825d01be02ca040c0010eea01047858013075a06f446081e70d1e1cb41468073089612042e385930b1e17343a8825d01be04d42094073810214040398d9b1aee1ac466a4073a01e328c09f835c80e3102c128840c80bf082c1088d7a804b0b2c0fd8255062900060008739004a0c2c190801306ee09541b080cd019601c4039801b0046060c7ec82a71ed6166422e87450126030420188c4804b3c5400080130e7209541b080cd019601c4039801b004a025402f830d022227ac30584810179017e000873906c2004c1bb801b0626060c30085d10b1a172406b83ae804b0004009873906ee0d8400d80250626262423d8751075e0e6c00a8182804b000439c825500e207e401280010e720c34009837706c2006c4f585590a8a124a012c0010e720c3403980cb019a023c29c805f1e2a004c1bb825506c201c400d8ffd0cde1544004809d0c623fe4753814b094a009204ec01301c20a2c78d877b1db60e1c0d581a908bd023e1b080fe80bf0004009873906c20334065807100e6017c0478321169e0374088408f80021ce41b080cd08e9017e000873906ee0d84047830d0ab2295478a80010e720d8404783770ab21cc4186801b00e20954011805f0026182c04e8c35084213042a2878c811f006c03880010e720d8412a83770046004c06680cb00e6060c300860b011e00a407184a3018202742038420813b004c065801b0126027475340c18af6163420283128127004c00d83fb0cde02aa047c01b00021ce41b081830c16024c04783fb0a9a030421040938036000439c836103061804065805f04aa0ddc00980931d4e0f3429d86f50c1a0ebc2e8845c80bf000439c825506c20334065801b0562160402f41118ada2d3a083c73906c20334065818881ff03745a74095802628a414e877b0d92256202fc71705620aa4162402389ae3ca437d83a880033c5402f802300022054040cd0d1c3a369471a8239052a328a022c037046a3fba000cf1500be011401180cd019601cc00d800119fa0d7466a8111012a403a000c3f51e2a017c011807100e6031c00080390a020e1436f866d010236143e88fee8103006c0e68717172618c4305860107f6194c76b40018002017c011820701021bbc11c8e16810300041038f1500be008c06680cb00e201cc5b6900f0dae0a5432d83bd02f216ec146801b0cce0e441c78f628003000478a805f008a008c00d80c7120a339c6bb8dd9075a377406c81cd0a6a1c5c6eb82b1017e18043028239049609143354001808a008c78a80011aee339c482838b019a032c0388073018e03fc0408ddb07d60ffc36c40ff99ce031c06ccd771b9608d40418de10a06011e1fa8f8480030e2c78a8023019a032c038807300022e5c66a80470102341c4ca86570daa10a45b640478046017c78a8001008a0d7466a80cd0036011a04acb97051a0a643a48cc8808f33c467e8d03063608cc023400187163c5402f8023019a032c0388073000238746c98207012a3084063808101fe37ca04ac0c71c320fac0a8400187163c540228023019a032c038807300020ef40408094817f27440a34095871610a40488b6d006e1b5436f86570d26265471d8207097a08e4716409180720532040c535039a024429f8ed70c0600a47d183f901c63bfa000cf1500460334065807100e6031c00980bf1b0a303c6fe8df504720a5410383f5012a0004040815b0052036469e40bf9e2a011401180c7017e38d46cc80e701ff140c61340bf846e0c6c05f4047808e0ca44b540bf80be0114066801b008e0ca4501405f81fe041c0e78045019a032c038807300360ef4070802900be1dec049822504ba3b9429b405f839e032c06680e10052006c02f816704aa3b9420b8551031602fc145405f8a6a0224115840f0496017c0c5874d07f63ff4337818081ff045478a8107039e011401180cd019601c403980c7028203fc0708029011e04a473380e10036011c19681671dca062e121841703030ed41d5416781c2006c226878315361564141412980363a9a083c023019a032c0388073020e0504214812882a326541ff841e8283073c7f5809108c504a608381cf008a008c06680cb00e201cc78a83bd01c200a4040809102520d7401c8141029b36946cd8d771b3a14040c0414186ba)))) (q (q (q (ReplayFast.packedGroup 6 0xb46a6804d829a2c22016cd65000a321478a8d2b0422332c37782351a7e14d409d40079aca00146428f151a5608444d840059996018c6b28013009a34ac28080c912020fd436a86df0d5a1b8433281e50436078c0078d4d01b60a3410a873f176200b469b8005000e356c5c78661049e102473d85191a7e055c15d81510a66104c2bb827f04ea351a0a8c5191aba030c0ed83c708aa02542448abb0c12132a026cd650426140c0e88063019218d41fa8bb11a6e0f140268f691ab502960528260829b05040a6821b1a55053601880cd1a7e031c5b686df0cda0114665414187ea332a09bc001006104d66658cd7053e340a04dc3bd013502de2c1814b07da02dc0b141298a02240206cc0c706ba00e41fa813502521b7c33680cd01b2081c6c28fef046e039a09ac35d018e03346d2850507ea37f407f83c082532db41c285011b49045e1df8d34822b1984352410b80aa16740008f08820305744a240fd8086015c7a98075800201d205bc3f707dd02d61ba8eb700b102a6799820480b70b24404405980b202d44dd4059804602d40df80cf0036042c1218059016e0074066805b022e246c81884f314460d4c487405b81fa02d40df80cf0036042c121805b00b202a405b801d1df60f9c066825503c60a941868307064e152c13481150a66040417383fb0cfe12a458c8945143a2c5c31d815915a206bc5798a8b0e7a085c0c68a4c8217086c08580b7003a02d408b83710223097c53f410b816a28740668efb1db602dc00e80b5128a0cf456840fd803602d473440f787d22c2205bc1e101fa02d4066837704aa006c1b0811702220c9406580b701ee01640fd90390215045e18380b50046033412a81bf06c23bec40480f71375042e3a68242816b0ddc12a81bf00360d8400080b502160ecc06780b708b50456437887f1186233c42486871155044623985ea81db03b41a282a2821700041dc405980b21192084c001158d02d600080b4819b006c0664107839607f2081c6490a4901b603681168137022411640998136243c04c881681170f8c04583dc81ef40c40d88a1c81c71aec32a8d0b02b6355a070c3430bee121206ec00100f503360668535039a3c8c7f187170c02181406e86d10c1a169c01140dd9fc61e742c0824b0c61033629a81cd0e2e033406e80e1049609542ae40e181ba1c5c06687070561037606e8717019a18143008fe30a6a07343ce8387048a1b4428a80db0582120a06ec7170c0a17ac125825c819b164c0e686470a6a18043c082b1045a007c75f84b1014b411412e40498c021e0201ac03507ce008c05d83fd0002031c5e1807b1ede00ac020804901d214041c286d50dc202946c38cd706fe020c1fc82e30811029601180bb00022f0c7b78035009203a4063807b0a0201040668cd11a4e056c2048085014a00ea066c3e701d2008c1fe800100f600ac28083850daa1b84020823717aa331c66d80a587f2052c2248b0e8093012433084cd01ed012601180bb0002104433980a4806b0f9c01180bb07fa0004024801700ae01547b78035014b13344dd4035806a033411b8da7014a36c2066cd891b22029637185010cf500d60638ce319b2107c37140238002006c73483e7006a112c06e80cd077a1ce45e182551e2a28744dd8f9f0046015c02a85ed057e133407080a5046e338c66c8e9f1392195c66d86d507f229e40ca814b092a10fc66e40a587ce1e546d88cd707f2140401c80a5120103861f38cd11b2200e428080e30709008e06e873904aa00045e1801b1cd23c5450e8f9f006a112c1f3807b083600ac01180e11e52038c1c2850101d3338c6c882371a25038e15f83e70daa029432b83f91d3e075c3ca40e180460374000807b0082006c39c8bc304aa39a478a8a1d08360ddc1de80cb019a00d42d982430af225140708b0b001229fc12f80e281c319cc7e7874d07020fea011c0dd00021ce412a8bc300363c5450e8f9f13760ddc1de80230999037601a83bd0206042406580e901c2000400d88c900c617d4573825d036e041c770847101ba04da083c0010e6e006c19b8243082e104c368874e8207038401a801b000239a42f885ab0002006c5bb810308de144c1d386f10486191c2ea4103892a274a074c03501c216ac00d80011cd20d9408c82d7074610d42c580e9019a032c21b40e1806a000407083a30e12000424340e18002006c58b88c9018e018c5e180e104aa3c547e78a1d13760c141ae8f9f01b203fc28f8aad03da296207fc5111b49038600d8b1711922b9c3938aff036e0dcc36586771556042c7998136806b00d400080ff1192038457340ff8002232401a82dd01ee0c142fa8b1681ef00044dd40e185fe26ea01ac001003600d45738063119206dc588860f1e4e037633b86cb06de2c5201ac00104aa00d478a8bc30c1e11fc6848da1143a08d47cf8dfa806b006c00080dd14fe09541868307178612147688fcf006a3c542f740358dfa00d46f740dd8002232406e80f1161d037600080f717860a343a180cb04aa0374070875d1a5233241148d3d046a2872070c28d037e0d840c440dd851a041c00d800104aa2f0c14687430196037430780e081ef0a340df83610002251412f80cb0e861d844dd8a1d03a6038e1a78d2a81c3193c14681bf06c2006c2fa862301ee174414b40dd890a3b446b885ef0df9) (ReplayFast.packedGroup 6 0x1814045814d016e182c0ba81bb0ab203ac18b80730e2103ae2398378808b18040458167008a098205bc60b1cd61804302808b029a059c084826103ee1604022c6010c0a022c0a68167008a3e74305817503ce39ac737800303ee093c2b58591140202dc0de831306f102de1888897098612ac0b8408b811603ac30580b71cd618b47538699082903ae05b860b1cd605d4045857b0c5a004c415816b1ce23e743198ed7038102de30580f90af618b40098601037605cc05b854502d23f9452e83fa816f182c0dd8175019a03e47ef8e6f016e022c31680130c02000c753854d028a055c0d280eb034640b20d2c469073a015c24741579d4e079c305848116d612445154149889a078412e40f98af6004c3058b7916de1bd42d98f5d02e902de0018013016e15141a18de4816f022c2bd80130c16000c5c980f90a2a1bd4209817503ce051405b83a1073a013205bc66b016e2eda0a2ce6b028a05d4009821d1ed503e62388003075e3cca045c57b0c5a004c2a081030686004c2a085470c02182c00184810116004c5bc84fd035a064c2d3408b8036022c56b83af1d75000e3008013000615042fb81668007004c300860b0b1a164c32385f302ae05240c1814d02ee1c3c59c83370b5217dc37686d10dea14ac7ac828516f21afc07c8b65000503e607c83e5034a3d3c7c683310ba610ec7128e111b820a3c18d85b081f310e420c8e7301f20b7c2228ab48007000c21c8e731ca2392c0f88e1e8007395c6e28e651cc2389c7098501000506963f28d6b0662069407c41498026182c2c6859303ee161c13081bb14363f0c0fa8149080d07e600984d283ef08fc0d984f683eb003c60641e58b0e060a0f0c1b9062906de818834b15cd05a6302854502d2104a0dac1ab189e058c4f541818c16058c2ca410f8c161542076cc9503ce0072042c42f04aa3bec0c0403b8106021401d40eb84f218140bb4091939a28dc04881b3161e00040db81e114be23745a582ff06de0d2c36586cd0cee1acc35b872101d62ccc2a98fcb0a3a2d240768b4308f60ee2076c0b90212255446e82ff036a0da40f285690aca03b41eb8ab5100a043c238820d1e4d0796225800117fa02e40fa40eb8002103c2b583bb03ca03ac4aa41e591ba0bfc1b786cf0d8a2d2c00d8ef3168a0f642a841e183ca07840488a37036e23744aa82ff06de1b2c359859301d907d6066825281db237417f8a8d03a603b20f2c1bb01222c3c0008369085d0786048836909b6006c58781b7036a176436687210d961cac32280011692147c0f281e108e2036c18a8dab1666154c2b841e18122006c0db836909b606d42ec86cb0e561b343908b490a3e19140f041e58a3e0da426d86451e1e07862e286150ae106de00d8b46836b06dc46e41a5834a227c16f8890834b0bd41748a6c827f05342f181a481232bd412a8a5e810308d4386405f83ca017c0008b0880bf075c03e83ad00be020436a86570122378471c838d132a0ff471d838914d102060eb8f1500be07840f28013076e2db409181b508920204699409183ae3c5402f807d075a07840f280911f460e2409f8a69040637b46f583ff105a234451282ff060a0be404b8aed16422a146c0894c81233c5402f807d075a07941c48f9f027e0db433a8090827f360c6db838d07fa29a418f409186da328a02fc07d027e09842b7825d03ca3c540eb81e1007214041c286d70de6196c1d683891f3e017c04883fd0839017e02f82110416142c6ba85210b760c14177849709a2220444e821700ee22b209fc1e500fa3c540eb81e1007214041c286d50dc20eb47d1838914d2024402f8211041635f41ff8bd511a235d417682ff05f2289c5588aed00ee2a12048ca690122081c6ec8ddb07fe04fc51241e583ae3c541fa81e186ba0784101821119dd0786671820b199d076e67184b71b61075e05e80010145016e1de805a81670ef405940bf877a02fa057c3bd015d07561de823081130ef40444177877a05da089c3bd0225048e1de812280df0ef40374143877a050a07dc3bd01f507361de842483870ef427f41b9877a15f202ec3bd00b904ce1de813283630ef427541af877a124a081c3bd020506ae1de847883530ef433841a5877a1ba20cec3bd0d15065e1de8650832b0ef412d4147877a051a0c6c3bd0b95062e1de882483130ef43fb4183877a1f620c0c3bd101105e61de879c82db0ef43cf416b877a065a0b4c3bd0c19059e1de870482c70ef40fa415d877a1d320adc3bd0e6105661de850882a30ef431b414d877a0e1a0a0c24f0ce504ee1de87f480e312ec083404d9cd2006c75d404584960ac201bc3bd030500b67d1853f00e1001e03180da800b05041de8d65000a321478a8d2b0a06332c01b8007008a01340a6813b070a1bbc8078d4d0daa08d414886af1a7e11e46a387170b0218143688197005901360028c85008a3c546958d65042205346a64045800a321478a8d2b199600dc6b28503009a081c69b805500f6003c5c78d3f070a1b7c3368f13008901360268ccb000a321478a8d2b1aca031c0668ff51a7d04ee0028c851e2a34ac66580371aca15bc3cb86ef0fce142c11a8d371ab63da469f404d800a01f4642402d8a0e34dc30687031ab60b942874007809a35340038d65000a321478a8d2b009a3534108802d02ea332c000816c805b)) (q (ReplayFast.packedGroup 6 0x504000838900620f9c1f0853314d20f8c753854f02fa009c07840eb821600040188f150572160402a807500560e245c781cb07ce05ac1fd85330dea152c283856f1e2a05d414680eb00a2243c65181da81d70ae42c089210b761652039c1cb0c0a180403980eb01d30124133409d8c020154302818900e60ea403e801b04aa168c0f0809c808b03d4243801301ea180402286050c160eb400080311e2a017c04c803f020216440748ea70ef20f8426c40e9802615040fc80e88203004c7b5859902ee0a9c19c85810ac22e0a07ac0130b8e09240cb406f802640142a7806f14cd03ce0ad86f481e3192412e8747075a01c400840e9835e1202012c025032d037614f829b000902f60148738816b3f9401140898b8e1734027407b874e11ec1d5405988da2b5c75d402980520acc3a180b480532874014825500b214fc05d819f178602d2014c0b500b200a4009801b035603cc18981e5006d00a605a801b06160c1c02c80bb04aa2f0c5bb807b00521b1c028cd1301d208cc11c8cfa805300a468980e904660a846a24029822a06fc00d8029001a014433385a480a3006c028402996ee2f0c009801b085a00a40ac80570dce0224028c5b700a20d3c01a408982ea0fe41ef407b860e004c0df80f5098a11cc21681cc80a3261c1ac8bc9000900ee2508067119100e62cf824704ba042c0f782c905960b0c1bb8375011207544ac40359e2a039c028813715320ec401c83f5161202f402b807b0082001406e86d307f21b7c336807d006a033401d40dd800a0ec43108175020102f609b80bc806b086c03e80350e7102f605e8f1501ce26ea05ec0bd00fa006c06e80cb1d4e103201ac255006902f6078807d1f4610f401a80bc81e301f406ec0590e7102fe08580e680a3075c073403f802601442dd803f07ce0fcc0918d16807f335c01f8d191a0608448078703026a14340858ce880a334646818cd70422014466b8005026a13842248eeb030a3f9a028c041044633fc148900f07e6345c028807580ea01ea021c0431e06015406e40499dca064c3258013014209842b580490c0205e405f87450f32070c7d140bf8a6a14cc061837a80930984050864b009214d4299866306390126130864b00260122050c11702223b940c881090026064c13085c10a8a047c05f864b0c021e04050862d03ee15fc2c881e304d6001c240846f075a178429440a18c963b940c982610b82151430080130f02064408f860b031e2ce4129879901e23c541c48a271dd239c424080070a7a028208bc1091f9102de05b8486817f0424088864b1dca06440c9826108e2004c2e08545017e180408b87991bc9045e23881f71bca15fc235411182121054130824f0c96043e0ad816a8213016482240f98c0205ca079c3210566000439c825517863f3c06580591ede0afc4dd8aab03da295a05ec0bd014f000450e409f882e090c27c86f4810736c46c38da71b52026c647403d80fe044401e404780fe029c140803c800f342474b800719723c546d08b6d0dbe19b436a869b0106011c130823f013e04cc6fd803f046a087c3468ca3067638c204fce97000e32e478a8da10bba027c37740839a12011c0038cb900fa3a5c0038cb91e2a3684721856f160a37740998dfb046a328c146857500aa050c2b9801305aa0ebc28c84510315011e72180071972031c78a8da11a12140c0668dfb046a020c02340c188a62b5c2ad4081835618140ad8168807b33246a68d590a02020464180f31d621b7c33680f9007a0324060820d1a6a16e40958d3c818314040608695046e34d42dc8d3c81f334a466480811906356410983f501f21bba058c0830a0a08d405840819e2a04240a081331a7a015478a8d29021e15d40408ea900e618048028171051a33241f38235194502060a081eb021e15d40ee81331a7a3c54694824d199208d4094808107ce045c0b841299e2a34a40998d3d199208d46ac80f3025228540a286df0d26055a08bc28d194502060e580810a661bd40be854f0dee04fa040cd5120020fac040410f826634f402a8f151a52045c66481ab1ab207ac0e58235033a07740c486430a6635440d28585021e0fc46ab41a582d627aa0cec60513d5045e0d58055033a1814181854b0a66030c0114081846a045c512869f07fe02043aa8d4e82af08d428280830162320c0098533007e077c146817d02ae093c0d1c1710356152c0b9c605029905c62a3827882af01543398fcf1d521d142e14145999208d401f850507f6182c08b869103be0a3413c41178a0a2c32084c117021104ce0668389171d042678a8d2901e635343778239199103e611c8d4c81e70fd4664409b8d860ffc30c86e480a7014c04d884881e3120406d40ef8e322d52001c00305ba2ce426a40eb8ac219242da845081cb401403740df8b1201f423d9010816f15942b4823f0366005406f40a191be1b6a04dc0ef01e62232029c0ef01e2247a028c05100a606c201dc0c700760282045c58d09ee200a00fc01f06ea095404582c70c9616040e7860100b210cc0a6408b855216045d280e5062606a404d401f85520c5c15485810b92191c0e7801f058609740fb80b90e1e094c2f28acb06cd007e14380e5003e04ca039c3a91d51011630586050c02022c0a68167143605d402285810aae07dc7a88edd04c5011602280030c02) (ReplayFast.packedGroup 6 0x40142af84110326066c7d1805d001a00fa00fc011009a157c00d8059015a004c00f86490bc603840a640118076015c0168fd3001a00dc0189005075a0044030807b0b29015e00680311cbe015c0084031806e009c018855f001a15d402d85191e0e025473d405b801a0042018c575001a00441cb855f00260dac079803080af009c01b403f804e004201bc037005200b4006803b200a00fc1d5805701b500fe014802d0aea00ec006854f0a6640040c98379006100ee2b98102806f00a4009839b006e15cc0ca403780520034264802d1fa61652016c5750ae6056c2a1802d001a0044009809b075a1e3c2a38594805b026c2ba8543002614643bb81068053006c00685ce804309bc5cc40079da2121400340198a8e002400680490f15005e3928b8e801f005c0078074802b036c006c015143a003401b8019007e008403e802d07920fe42a3821b00523ccc5b5876b079d00a6010807d043609e41868309056a09740ba80c5026200a44dd402d8792157c010807d07f2151c10d80130166121c23f802d0076052c3b58ed7044e1fc201dc03b0b2d00b610d805b005a09ca02dc21b00260e7c1b1892704e500fe051800d0032151c01b8b19137628741fc82dd0ae600fc0c182790bae1b7418682b502de2b9c0ba87ab084500fe10d802100ca3ccc3b58b6a806f00642ba800d0a86151c01082dd143a2c6401b803f04ba2b9c0c3834b00b606e42eb842280b72c64573834b030e0c5440080478bae082201fc21b001a0f9c00c8547007e2c6401b805f008e196450e837504ae0c3402d81fb0932121c5b540478cb2287453f807306a2020a01bc021006e26ec10d848700c900de00680190a8e2c644dd8a1d007e086c01b830d036d00de00680190a8e2c644dd8a1d007e086c53f8351206100660108037001b01344dd800d1fa6401400c80130dea011a032c07d0151011e10d802100fa03da00cc0130dea030a006c02108da01342af80130a8200340a38f32801b0084236804d0abe19242a089bb0436003403c8019008e02bc23f8204808f030c03880ac8033150432480130bc6059c321879902a217dc04682050cfa0dd412b8018801b0084236804d0abe19242a089bb0436004c00680470bc6059c3cc813b0bee11f403e8204808f003c236804d0abe409c08180588053017c6494021804201fc00d80cd001200a4032844d04361ce4023815d0aa20f9c13783f91cbe2f5c50e805104e626ec1098082808f006c06680090052019430e862503060522010c0090052019400d80cd089a00840238e5e8043006c0668009005201942268091062a031c39c821b00fe022414680ab0ff63e94243802081570b0c066801b1fba0c9c826814f0bfe1542048c01b00ca06ac0c1408980360334004802900ca113418782cb01f207ca040c4270bca0d1a03fc0090052097405c8739158d019600480290e7209b410d800900520974127873900ca40c4573894506922872032c0091375011e12e80cd047e06cc207853305d6027406240378436005400989bb1f9228741308267081e3e8c38e856b06ea0fe42998081007e00dc0bf814b1ed2324a01bcf511f5a126c028830b096900c6207825c805f211c0aa883e803f13d42998778802b0024018400b8c3e17aa004c009003627ac004801f0002006c04480da80130024009800b0c8e00dc2a2801b0dda00540d5812f04b9002e00f85f4801318ac0008009037e3adc0844009803e000406d801f0c16120401b854500260d0c2258001019a006c0d5860501f2002403f8599008e15fc2c08ecb00ca3a4400288971c6638d46598e2f1c2e37d4017844101aa071c048823f04322f7c0058e2a806f006c00083b9076606ac0cb8a1b02c6202a012c1bf04aa017200fc001077200dc009801f0c0218142e880ab004a15140b580090afe0c5c189848104aa07a2012c01b004902ae2e88037002618043028001019a006c05b85a30cde3a9c0558109029102de2e88013003e1804302854500120c4c7cb8952801300243cc8480806f006c00980370486105c0c68594806f006c01b409d8e8a152a04dc3af004e0eca049c077027a267a046c727062a001a039c9bb14fe074c50e406f996638b46fa8e35013638aa02dc19900b5017e29a808c807f00fc39c404581f62e7a015c09900a9009e01581b5004e1ce409b803f805201f2013c02b004e029401f807d019a032c05b8252807f0004074402b8056006c013807d075a017c022854f0a660302015c01b0026009c2a3854300fa15d42b983ad02b6024c0a985f715b1009e0a0802b007e1814300810f004e058c04e4055882e154412185be807f00ac0a0803f0a66152c00d802700f900fe1fd806e8057015403a800f171e00ac0a0810b0086072c305812304f20f9c14680990ade006c2ba854302261af42dd80df0a0e00fc039805500ea00ac30581cb02460f9c13c8141013215bc2ba81130a8616ec35e8507124100fe490803e8133182c20b81ab030101ce0288d331b86110c51b403f80a2328a013c14100020e245c7810b1e2a00c402a8175004e03ac4a780e3007e234c18282ed00e6014404c874080e7072c4f98a2f00e6039204cc14b00a2057c0b08211198d00fe0ba8f15013203c401f40eb82820fec075853302fa068a078c175013225c44a787130296403c0af8cc6804f))) (q (q (ReplayFast.packedGroup 5 0x5c0068009192a26ea00bc00d002e008600080db0012121a00bc0011f2e008473d8efb0a320094022817b00123e9400b4021801a00047cb8efb008a035c50e894500420d541a48b19208a2b9a010c001002f07bc4dd400f801e00047cb801700420b742fa8023801200b2010c2dd05b218742f5401785ba000477d801b001e06fc12a805d09da18ba007c25d00023bec05c80cf0376003c7d2801b019a3b6c29b400f8012003400d800f019a078c2ac844d096a002e2ac80cd0392000400d85e7000e05b42a88ae70a660f9c32c89bb00de0bfc46440078b26078a000c001017a001c000800b14a21cdc00d802713a224fc0cb805504860082005c0b500021cdc00389d1028211fc78a8a9b0046158c2b386bd024203644dd40079e2a0004003801b002e029a003c007208a1352003c0010052001c005802304aa045454d801b005a03644b78017896a005a005c0fd001602d2016c35b094e149a003c0290046000400d80071da2121401689bd16360c14465402d80021e4c12a81151e2a237c4eb896f12f62704049835a8053000401484d5000d00a601180bb0e52097420780010e6e006c20b86f4802f343406680fe8007000c68c83f5005a36c400b800d1c6a0374651900f00a204cc01a4017805a005c00680031a320fd46d880290ddd000e016800d03de38d46608db11a3202c41fa8e07201e000c06e402d9e2a3304008800d1c6a079c0f180db000a3464146812507ea032403484491cb600763058c4f0131003e00780091a320fd4584400f805a36c40078f151981003e0168db1001e37a4025803300c60f9c063800d001238d40ec869500d6137c32f86650d5e1b7c0f38f990706001400e82bd00a60ab4711402d801e37a41f380c7005a1bac660402d8a0a074400783e7018e000405e8d1901ce04e40668e06801f0f9c063802d1c9e002401780311982010c0078d191b622e3c0688e06806300b47278009005e006c031800d019a381c2968087034e36c40f180db07f6156404c402f87fa0ffc72f8e48805b00241f3801b1a320034066853307f238d47038e5b005a33040588db103c6152c8228593038900b60068e351e2a042c6d88051000a03745514017801a005a014c1d1017d005e0288017000636c200bc03901cd000e68c83f5002e04cc8078041002214d471a8013051a0a4471187ed1ce2015424e80030209005e1fa8cc10c6a403c6f4828d002d007e0178ac5011d004600f80110135007e014801f0a8e009c01689451632006c50e8355137620a404b88c900ce31da016c00d175a006c009801f0a8603840c38547021a2b9c58c804702cd007e008804d003e) (ReplayFast.packedGroup 4 0x6ec000808500060004076400583760004067400380160014001887505da27da001c007000a002c000801704aa0bcc2c9800316ce2b7a00bc4dd000f0014003800b0002096409386a904aa411403b866100060ecc13440058016000400b8003800608540024017800e072c005801b002e17d4077801d068e020404580a4803b00042c98b671269005e003800b09aa095400e826b041e005a00ec00b000e135400082550cc200745e7801e803b002c003801d09aa000412a866100ee0e54182801f8766232200ec00101b6411417b8727003e0cf4326827b02c9001e005800709aa06fc1bc861d003a008a003c00b000232540ec80070bea0d1c0368adf05fe0bb430b8aa50f8227c2005c00100360084066800b192a001c2fa8c4f0899002e004803d0002008400480db0bea40b40008021001600245eb81ee8017002400381e30bea2f5c005401d8002122a007c00100f900160028025191e004c00680111966275406d81d9001e099c1308049049e00aa002c027195e15bc014800501a6000c0068cb30526140406d8c77023a007465f4029804a079c6474027804a323c15681e2804b009c0e88013001a0044012853503de32cc807829101ba32bc73887ed0b0202745c981f70235009e0e8800d03de009413986ee804b0fd463b40178002)) (q (ReplayFast.packedGroup 3 0x64003800509020022002c00b0035000e00d8011001a000c002800f0e3a0282007c00f00360fec008809e801f006c25f80110486008c00a800f00061c741ab4015802a008e00d84bf0025001e008801b0032001a010c00104f100260068008803f1db4001401d8c9e013a00dc0110aa20006008800d00020012009c0110369002e008858d0c02002c009401780220012000c0010091004e000812c8017004c0b440098002173a003c0011f910016000826680070984000c00d001226ec00080db000606ec0038005019e2a6c0d0827c800b000c0dd8001003600140cd80b900ba10bc59c8242800b001400140078006) (ReplayFast.packedGroup 2 0x80130002004400180050232068400687170a96007c06d400580060004008800511c627aa002c003000a118400080170022105c00e8594800b0004008800900061dc44f54003804200140088417000a00441218003002e006c2ca84e51b02132c1fd40058036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26181 : (runProg 6 (evenMask 217) (s26181,get4 s26181 0) p26181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h34 h36 h40 h48 h70 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116 h118 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s26181 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4680 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R (R Z5356 u86 86) u106 106),Z969,Z969⟩,⟨Z2003,(R Z6252 u94 94),Z2003,Z2003⟩,⟨(R u122 (R u118 Z3208 118) 122),(R Z7436 u94 94),(R u122 (R u118 Z3208 118) 122),(R u122 (R u118 Z3208 118) 122)⟩⟩,⟨⟨Z194,(R Z4957 u76 76),Z194,Z194⟩,⟨Z1268,(R Z5548 u36 36),Z1268,Z1268⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6733,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3460⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5074 u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1412,(R (R Z5748 u48 48) u112 112),Z1412,Z1412⟩,⟨(R u49 (R u34 Z2544 34) 49),(R (R Z6968 u70 70) u116 116),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3735⟩,⟨⟨(R u15 Z731 15),(R Z5222 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),(R Z6020 u116 116),(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7184,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4822 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R (R Z5380 u36 36) u86 86),Z1046,Z1046⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6402,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u127 Z3251 127),(R Z7584 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z270,(R (R (R Z4987 u48 48) u76 76) u112 112),Z270,Z270⟩,⟨Z1305,(R (R Z5604 u48 48) u112 112),Z1305,Z1305⟩,⟨Z2343,Z6775,Z2343,Z2343⟩,Z3528⟩,⟨⟨Z577,(R Z5108 u106 106),Z577,Z577⟩,⟨Z1491,Z5794,Z1491,Z1491⟩,⟨(R Z2668 u36 36),(R (R Z7024 u70 70) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3829⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,(R Z6068 u70 70),Z1809,Z1809⟩,⟨(R u63 Z3024 63),Z7233,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R (R Z4298 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4905 u76 76) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1151 u24 24),(R (R (R Z5414 u48 48) u86 86) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2143,(R Z6500 u94 94),Z2143,Z2143⟩,⟨(R u63 Z3269 63),Z7678,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5012 u36 36) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,Z5650,Z1366,Z1366⟩,⟨Z2383,(R (R Z6836 u94 94) u116 116),Z2383,Z2383⟩,Z3594⟩,⟨⟨(R u15 Z634 15),Z5146,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z5835,Z1510,Z1510⟩,⟨(R u118 Z2781 118),Z7074,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5276 u36 36) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,Z6124,Z1886,Z1886⟩,⟨(R Z3092 u58 58),Z7279,(R Z3092 u58 58),(R Z3092 u58 58)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5492 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2229,Z6656,Z2229,Z2229⟩,⟨Z3352,Z7833,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,Z5706,Z1396,Z1396⟩,⟨(R u49 Z2510 49),(R Z6913 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3642⟩,⟨⟨Z691,Z5190,Z691,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5883,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2841 127),(R Z7123 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R (R Z5323 u48 48) u86 86) u112 112),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1920,(R Z6190 u94 94),Z1920,Z1920⟩,⟨(R u127 Z3152 127),(R Z7340 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4540 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4712 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,(R Z5364 u86 86),Z978,Z978⟩,⟨Z2022,Z6276,Z2022,Z2022⟩,⟨(R u118 Z3217 118),Z7456,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4967 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,(R Z5559 u106 106),Z1286,Z1286⟩,⟨Z2295,Z6748,Z2295,Z2295⟩,Z3488⟩,⟨⟨Z512,(R (R Z5078 u36 36) u86 86),Z512,Z512⟩,⟨Z1424,(R (R (R Z5757 u36 36) u48 48) u112 112),Z1424,Z1424⟩,⟨(R u49 Z2596 49),(R Z6977 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3746⟩,⟨⟨(R u15 Z737 15),(R Z5226 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z6036 u70 70),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2956 113),Z7193,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4864 u36 36) u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R Z5385 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2095,Z6428,Z2095,Z2095⟩,⟨(R u127 Z3255 127),(R Z7624 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z300,(R Z4991 u76 76),Z300,Z300⟩,⟨(R u122 Z1318 122),(R Z5611 u36 36),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2348,Z6785,Z2348,Z2348⟩,Z3539⟩,⟨⟨Z581,Z5127,Z581,Z581⟩,⟨(R Z1495 u94 94),(R (R Z5803 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2673 u36 36),Z7041,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3858⟩,⟨⟨(R u79 Z755 79),(R (R Z5261 u84 84) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1815,(R Z6082 u70 70),Z1815,Z1815⟩,⟨(R u127 Z3049 127),(R Z7240 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4324⟩⟩,⟨⟨⟨Z88,(R (R Z4911 u36 36) u76 76),Z88,Z88⟩,⟨(R u88 Z1158 88),Z5420,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u34 Z2154 34),(R Z6520 u94 94),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3292 127),(R (R Z7702 u94 94) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R (R Z5017 u36 36) u48 48) u76 76) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1375,(R (R Z5659 u48 48) u112 112),Z1375,Z1375⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6889 u70 70),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3615⟩,⟨⟨(R u79 Z648 79),(R Z5155 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1514,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1514,Z1514⟩,⟨(R u118 (R Z2800 u114 114) 118),Z7102,(R u118 (R Z2800 u114 114) 118),(R u118 (R Z2800 u114 114) 118)⟩,Z3980⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5283 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1899,Z6148,Z1899,Z1899⟩,⟨(R u122 Z3101 122),(R Z7287 u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩,Z4448⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4939 u76 76) u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1235,Z5510,Z1235,Z1235⟩,⟨Z2237,(R Z6680 u116 116),Z2237,Z2237⟩,Z3373⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R Z5715 u36 36),Z1400,Z1400⟩,⟨(R u49 Z2518 49),(R (R Z6921 u70 70) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3661⟩,⟨⟨Z704,(R (R Z5195 u84 84) u86 86),Z704,Z704⟩,⟨Z1606,Z5918,Z1606,Z1606⟩,⟨(R u127 Z2850 127),Z7148,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R (R Z5330 u36 36) u86 86),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u40 (R u34 Z1925 34) 40),Z6212,(R u40 (R u34 Z1925 34) 40),(R u40 (R u34 Z1925 34) 40)⟩,⟨(R u127 Z3163 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R (R Z4576 u36 36) u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z5371 u86 86),Z985,Z985⟩,⟨(R Z2028 u104 104),(R Z6306 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3235 63),Z7475,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4972 u76 76) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1290,(R (R Z5577 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2326,Z6759,Z2326,Z2326⟩,Z3495⟩,⟨⟨(R u79 Z550 79),(R Z5086 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1443 u76 76),(R (R (R Z5775 u36 36) u48 48) u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2632 113),(R (R Z6984 u70 70) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3774⟩,⟨⟨(R u79 Z743 79),(R (R Z5237 u36 36) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6044 u70 70),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u122 Z2998 122),(R Z7199 u116 116),(R u122 Z2998 122),(R u122 Z2998 122)⟩,(R (R (R Z4240 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4879 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,(R Z5389 u86 86),Z1075,Z1075⟩,⟨(R Z2130 u106 106),(R Z6452 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3259 127),(R Z7638 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1328,Z5617,Z1328,Z1328⟩,⟨Z2357,(R Z6815 u116 116),Z2357,Z2357⟩,Z3561⟩,⟨⟨Z587,Z5135,Z587,Z587⟩,⟨Z1501,Z5814,Z1501,Z1501⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7049,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3866⟩,⟨⟨(R u15 Z760 15),(R (R Z5268 u36 36) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z6090 u70 70) u116 116),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u127 Z3057 127),(R (R Z7245 u94 94) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4370⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4920 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1171,(R Z5447 u106 106),Z1171,Z1171⟩,⟨Z2212,Z6584,Z2212,Z2212⟩,⟨(R u127 Z3299 127),(R Z7718 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z406,(R Z5021 u76 76),Z406,Z406⟩,⟨Z1387,(R (R (R Z5668 u36 36) u48 48) u112 112),Z1387,Z1387⟩,⟨Z2401,(R Z6902 u70 70),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u79 Z659 79),(R (R Z5168 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1518,(R (R Z5858 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u118 (R (R Z2805 u86 86) u114 114) 118),Z7110,(R u118 (R (R Z2805 u86 86) u114 114) 118),(R u118 (R (R Z2805 u86 86) u114 114) 118)⟩,Z3998⟩,⟨⟨Z864,(R (R (R Z5299 u48 48) u84 84) u112 112),Z864,Z864⟩,⟨Z1906,Z6156,Z1906,Z1906⟩,⟨(R u122 Z3113 122),Z7302,(R u122 Z3113 122),(R u122 Z3113 122)⟩,Z4470⟩⟩,⟨⟨⟨Z174,(R (R Z4943 u76 76) u86 86),Z174,Z174⟩,⟨Z1256,Z5519,Z1256,Z1256⟩,⟨Z2242,(R Z6715 u70 70),Z2242,Z2242⟩,Z3418⟩,⟨⟨Z475,(R Z5060 u84 84),Z475,Z475⟩,⟨Z1404,Z5724,Z1404,Z1404⟩,⟨(R u113 Z2532 113),(R Z6934 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3688⟩,⟨⟨(R Z720 u94 94),(R (R Z5199 u84 84) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1630 u24 24),Z5960,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7164 u116 116),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z4134⟩,⟨⟨Z935,(R Z5341 u86 86),Z935,Z935⟩,⟨Z1933,(R Z6222 u116 116),Z1933,Z1933⟩,⟨Z3175,(R Z7392 u116 116),Z3175,Z3175⟩,(R (R Z4608 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4775 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1026,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1026,Z1026⟩,⟨(R u40 Z2040 40),Z6330,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3247 63),Z7570,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z262,(R Z4980 u76 76),Z262,Z262⟩,⟨Z1296,(R Z5591 u106 106),Z1296,Z1296⟩,⟨Z2338,Z6766,Z2338,Z2338⟩,Z3506⟩,⟨⟨(R u79 Z557 79),Z5102,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R (R (R Z5785 u36 36) u48 48) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2636 113),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3800⟩,⟨⟨(R u79 Z747 79),(R Z5245 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1798,(R Z6056 u70 70),Z1798,Z1798⟩,⟨(R u122 (R (R Z3015 u106 106) u114 114) 122),(R Z7227 u94 94),(R u122 (R (R Z3015 u106 106) u114 114) 122),(R u122 (R (R Z3015 u106 106) u114 114) 122)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4898 u48 48) u112 112),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1093,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1093,Z1093⟩,⟨Z2135,Z6474,Z2135,Z2135⟩,⟨Z3264,(R Z7657 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z334 79),(R Z5003 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1335 u94 94),(R (R Z5639 u48 48) u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2368,Z6824,Z2368,Z2368⟩,Z3577⟩,⟨⟨Z591,Z5139,Z591,Z591⟩,⟨Z1505,(R (R Z5828 u48 48) u112 112),Z1505,Z1505⟩,⟨(R u113 Z2739 113),Z7062,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3875⟩,⟨⟨(R u15 Z766 15),(R (R Z5272 u36 36) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z6108,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z3068,Z7267,Z3068,Z3068⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4926 u76 76) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1218 88),(R Z5470 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2219,Z6608,Z2219,Z2219⟩,⟨Z3319,(R (R Z7724 u94 94) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6908 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3635⟩,⟨⟨Z676,(R (R Z5179 u48 48) u112 112),Z676,Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5865 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7115 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4014⟩,⟨⟨Z885,(R (R (R Z5309 u48 48) u84 84) u112 112),Z885,Z885⟩,⟨Z1913,Z6176,Z1913,Z1913⟩,⟨(R u63 Z3127 63),Z7334,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4518⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4951 u76 76) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1261,(R Z5535 u106 106),Z1261,Z1261⟩,⟨Z2258,(R Z6723 u70 70),Z2258,Z2258⟩,Z3437⟩,⟨⟨Z491,(R Z5064 u84 84),Z491,Z491⟩,⟨Z1408,(R Z5737 u106 106),Z1408,Z1408⟩,⟨(R u113 Z2536 113),(R Z6942 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3701⟩,⟨⟨(R u15 Z726 15),(R (R Z5207 u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),Z5996,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2932 49),(R Z7177 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4146⟩,⟨⟨(R Z964 u84 84),(R Z5350 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u118 Z1958 118),Z6244,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z3199 u54 54) u58 58),Z7426,(R (R Z3199 u54 54) u58 58),(R (R Z3199 u54 54) u58 58)⟩,(R (R (R Z4657 u48 48) u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4694 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z972,(R (R (R Z5359 u48 48) u86 86) u112 112),Z972,Z972⟩,⟨Z2015,Z6260,Z2015,Z2015⟩,⟨(R u118 Z3211 118),(R Z7439 u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1282,(R Z5550 u36 36),Z1282,Z1282⟩,⟨(R (R Z2292 u76 76) u106 106),Z6736,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3462⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5075 u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,(R (R Z5749 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2545 49),(R (R Z6971 u70 70) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3739⟩,⟨⟨(R u15 Z732 15),(R Z5223 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),(R Z6030 u70 70),(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨(R u113 Z2952 113),(R Z7185 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4828 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1048,(R (R Z5381 u36 36) u86 86),Z1048,Z1048⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R Z6408 u94 94),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨(R u127 Z3252 127),(R (R Z7585 u94 94) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z271,(R Z4988 u76 76),Z271,Z271⟩,⟨(R Z1314 u58 58),Z5606,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2344,(R Z6776 u116 116),Z2344,Z2344⟩,Z3531⟩,⟨⟨Z578,(R (R Z5111 u48 48) u112 112),Z578,Z578⟩,⟨Z1492,(R Z5796 u106 106),Z1492,Z1492⟩,⟨(R Z2670 u36 36),(R Z7027 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3830⟩,⟨⟨(R u79 Z752 79),(R Z5257 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1812,(R Z6070 u70 70),Z1812,Z1812⟩,⟨(R u63 Z3025 63),Z7234,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R (R Z4300 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4907 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1153 u24 24),(R Z5415 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u34 Z2145 34),(R Z6504 u94 94),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u63 Z3271 63),(R Z7679 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5013 u36 36) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z5653 u36 36),Z1369,Z1369⟩,⟨Z2384,(R Z6875 u116 116),Z2384,Z2384⟩,Z3602⟩,⟨⟨(R u79 Z645 79),Z5147,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1511,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1511,Z1511⟩,⟨(R u118 Z2782 118),Z7077,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3882⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5277 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u33 33),(R Z6128 u94 94),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R Z3094 u58 58),(R Z7280 u116 116),(R Z3094 u58 58),(R Z3094 u58 58)⟩,Z4426⟩⟩,⟨⟨⟨Z141,(R (R Z4935 u76 76) u84 84),Z141,Z141⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5499 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2230,Z6660,Z2230,Z2230⟩,⟨Z3357,(R Z7837 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1397,Z5707,Z1397,Z1397⟩,⟨(R u49 Z2511 49),(R (R Z6914 u70 70) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3644⟩,⟨⟨Z693,Z5191,Z693,Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5895,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2846 127),(R Z7124 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4066 u76 76)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u114 114),(R Z5327 u86 86),(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z1922,(R Z6192 u94 94),Z1922,Z1922⟩,⟨(R u127 Z3153 127),(R Z7347 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4550⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4716 u48 48) u112 112),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z979,(R (R Z5366 u86 86) u106 106),Z979,Z979⟩,⟨(R Z2024 u104 104),Z6280,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 (R u118 Z3220 118) 122),Z7462,(R u122 (R u118 Z3220 118) 122),(R u122 (R u118 Z3220 118) 122)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4968 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R (R Z5562 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2300,Z6749,Z2300,Z2300⟩,Z3489⟩,⟨⟨(R u15 Z518 15),(R Z5079 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,(R Z5759 u36 36),Z1427,Z1427⟩,⟨(R u49 Z2597 49),(R Z6978 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3756⟩,⟨⟨(R u15 Z738 15),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1765,(R Z6038 u70 70),Z1765,Z1765⟩,⟨(R u113 Z2958 113),Z7194,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4210 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4867 u36 36),Z35,Z35⟩,⟨(R Z1071 u86 86),(R (R (R Z5386 u48 48) u86 86) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2096,Z6436,Z2096,Z2096⟩,⟨(R u127 Z3256 127),(R Z7634 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4992 u36 36) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1322,(R (R (R Z5613 u36 36) u48 48) u112 112),Z1322,Z1322⟩,⟨Z2353,Z6788,Z2353,Z2353⟩,Z3540⟩,⟨⟨Z583,(R Z5128 u36 36),Z583,Z583⟩,⟨(R Z1496 u94 94),(R (R Z5807 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2700,(R Z7042 u94 94),Z2700,Z2700⟩,Z3860⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R Z6084 u70 70),Z1817,Z1817⟩,⟨(R u127 Z3050 127),(R Z7242 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),(R Z5424 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2189,(R (R Z6522 u94 94) u116 116),Z2189,Z2189⟩,⟨(R u127 Z3294 127),(R Z7707 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z5018 u36 36) u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1376,Z5660,Z1376,Z1376⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6890 u70 70) u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3616⟩,⟨⟨(R u79 Z656 79),(R Z5156 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1515,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1515,Z1515⟩,⟨(R u118 (R (R Z2801 u86 86) u114 114) 118),Z7103,(R u118 (R (R Z2801 u86 86) u114 114) 118),(R u118 (R (R Z2801 u86 86) u114 114) 118)⟩,(R Z3982 u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1900,Z6151,Z1900,Z1900⟩,⟨Z3107,Z7295,Z3107,Z3107⟩,(R (R Z4454 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4940 u76 76) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1236,(R Z5511 u36 36),Z1236,Z1236⟩,⟨Z2238,(R Z6692 u116 116),Z2238,Z2238⟩,Z3375⟩,⟨⟨Z459,(R (R Z5057 u84 84) u86 86),Z459,Z459⟩,⟨Z1401,(R Z5716 u36 36),Z1401,Z1401⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6924 u70 70),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3663⟩,⟨⟨Z710,(R (R Z5196 u84 84) u86 86),Z710,Z710⟩,⟨(R Z1627 u24 24),Z5939,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2852 127),Z7159,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R (R Z4108 u48 48) u76 76) u112 112)⟩,⟨⟨Z917,(R (R Z5333 u86 86) u106 106),Z917,Z917⟩,⟨(R u40 Z1928 40),Z6214,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z3164 127),(R Z7367 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4580 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4751 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R Z5372 u86 86),Z986,Z986⟩,⟨Z2029,(R Z6308 u94 94),Z2029,Z2029⟩,⟨(R u63 Z3239 63),Z7479,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z4975 u48 48) u76 76) u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1291,(R (R Z5581 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2327,Z6760,Z2327,Z2327⟩,Z3496⟩,⟨⟨(R u79 Z551 79),(R Z5087 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5779 u36 36) u48 48) u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2633 113),(R (R Z6986 u70 70) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3793⟩,⟨⟨(R u79 Z744 79),(R Z5238 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6050 u70 70),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u122 Z3004 122),Z7215,(R u122 Z3004 122),(R u122 Z3004 122)⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1081,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1081,Z1081⟩,⟨(R Z2131 u106 106),Z6460,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3260 127),(R Z7639 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4999 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u122 Z1329 122),(R (R Z5628 u48 48) u112 112),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2358,(R Z6818 u94 94),Z2358,Z2358⟩,Z3566⟩,⟨⟨Z588,Z5136,Z588,Z588⟩,⟨Z1502,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1502,Z1502⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7050 u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3868⟩,⟨⟨(R u15 Z761 15),(R (R Z5269 u36 36) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z6092 u70 70) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z3061 127),Z7260,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,Z5463,Z1181,Z1181⟩,⟨Z2214,Z6588,Z2214,Z2214⟩,⟨(R Z3316 u112 112),(R Z7719 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5025 u48 48) u76 76) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,(R Z5671 u36 36),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6904 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3620⟩,⟨⟨(R u79 Z660 79),(R Z5173 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,(R (R Z5859 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u63 Z2814 63),Z7112,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4000⟩,⟨⟨Z875,(R (R (R Z5303 u48 48) u84 84) u112 112),Z875,Z875⟩,⟨Z1907,(R Z6160 u116 116),Z1907,Z1907⟩,⟨Z3116,(R Z7304 u116 116),Z3116,Z3116⟩,(R (R Z4498 u48 48) u112 112)⟩⟩,⟨⟨⟨Z180,(R (R (R Z4945 u76 76) u86 86) u106 106),Z180,Z180⟩,⟨Z1257,(R Z5525 u106 106),Z1257,Z1257⟩,⟨Z2245,(R Z6716 u70 70),Z2245,Z2245⟩,Z3420⟩,⟨⟨Z478,(R Z5061 u84 84),Z478,Z478⟩,⟨Z1405,(R (R Z5728 u48 48) u112 112),Z1405,Z1405⟩,⟨(R u113 Z2533 113),(R (R Z6935 u70 70) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3690⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5200 u84 84) u86 86),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1631 u24 24),Z5964,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7167 u116 116),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z4138⟩,⟨⟨Z940,(R Z5343 u86 86),Z940,Z940⟩,⟨(R u40 (R u34 Z1935 34) 40),(R Z6224 u116 116),(R u40 (R u34 Z1935 34) 40),(R u40 (R u34 Z1935 34) 40)⟩,⟨Z3177,Z7411,Z3177,Z3177⟩,(R (R Z4634 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1027,(R (R Z5376 u36 36) u86 86),Z1027,Z1027⟩,⟨(R u40 Z2046 40),Z6336,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3248 127),Z7573,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z263,(R (R Z4981 u36 36) u76 76),Z263,Z263⟩,⟨Z1299,(R Z5598 u36 36),Z1299,Z1299⟩,⟨Z2339,Z6767,Z2339,Z2339⟩,Z3517⟩,⟨⟨(R Z562 u76 76),Z5103,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,(R Z5786 u36 36),Z1452,Z1452⟩,⟨(R Z2645 u116 116),(R Z7011 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3823⟩,⟨⟨(R u79 Z748 79),(R Z5246 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1799,(R (R Z6058 u70 70) u94 94),Z1799,Z1799⟩,⟨(R u122 (R (R Z3016 u106 106) u114 114) 122),Z7229,(R u122 (R (R Z3016 u106 106) u114 114) 122),(R u122 (R (R Z3016 u106 106) u114 114) 122)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4899 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R (R Z5408 u48 48) u86 86) u112 112),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u34 Z2138 34),Z6476,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u63 Z3265 63),(R Z7664 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R (R Z5643 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2373,(R Z6826 u116 116),Z2373,Z2373⟩,Z3578⟩,⟨⟨Z618,(R Z5141 u106 106),Z618,Z618⟩,⟨Z1506,(R (R Z5832 u48 48) u112 112),Z1506,Z1506⟩,⟨(R u113 Z2743 113),Z7064,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3876⟩,⟨⟨(R u79 Z786 79),(R (R (R (R Z5273 u36 36) u48 48) u84 84) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z6112,Z1871,Z1871⟩,⟨Z3071,Z7268,Z3071,Z3071⟩,(R (R Z4406 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1228 88),Z5479,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2223,Z6614,Z2223,Z2223⟩,⟨Z3320,(R (R Z7727 u94 94) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z437 65),(R Z5033 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,(R (R Z5694 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6909 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3637⟩,⟨⟨Z688,(R (R Z5183 u48 48) u112 112),Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5869 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2834 127),(R Z7119 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z4034 u48 48) u112 112)⟩,⟨⟨Z887,(R Z5310 u84 84),Z887,Z887⟩,⟨Z1917,Z6184,Z1917,Z1917⟩,⟨(R u63 Z3128 63),Z7335,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4522⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4952 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1262,(R (R Z5538 u48 48) u112 112),Z1262,Z1262⟩,⟨Z2276,(R Z6726 u70 70),Z2276,Z2276⟩,Z3452⟩,⟨⟨Z502,(R (R (R Z5069 u48 48) u84 84) u112 112),Z502,Z502⟩,⟨Z1409,(R (R Z5739 u48 48) u112 112),Z1409,Z1409⟩,⟨(R u113 Z2537 113),(R (R Z6943 u70 70) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3716⟩,⟨⟨(R u15 Z727 15),(R (R Z5212 u36 36) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6008,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7179,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R (R Z4174 u48 48) u112 112)⟩,⟨⟨(R Z965 u84 84),(R Z5351 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z6246,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R Z3201 u54 54),Z7429,(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R (R (R Z4658 u48 48) u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4696 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z973,(R Z5361 u86 86),Z973,Z973⟩,⟨Z2016,Z6264,Z2016,Z2016⟩,⟨(R u122 (R u118 Z3214 118) 122),(R Z7440 u94 94),(R u122 (R u118 Z3214 118) 122),(R u122 (R u118 Z3214 118) 122)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4963 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1283,Z5551,Z1283,Z1283⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6737 u94 94),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3463⟩,⟨⟨(R Z510 u106 106),(R Z5076 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1414,Z5751,Z1414,Z1414⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6973 u70 70),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3741⟩,⟨⟨(R u15 Z734 15),(R Z5224 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),(R Z6032 u70 70),(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨(R u113 Z2953 113),Z7190,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4198 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4849 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,(R Z5382 u86 86),Z1063,Z1063⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R u127 Z3253 127),Z7619,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z272,(R Z4989 u76 76),Z272,Z272⟩,⟨Z1316,Z5607,Z1316,Z1316⟩,⟨Z2345,Z6781,Z2345,Z2345⟩,Z3536⟩,⟨⟨Z579,Z5116,Z579,Z579⟩,⟨Z1493,(R Z5797 u106 106),Z1493,Z1493⟩,⟨(R Z2671 u36 36),(R (R Z7028 u70 70) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3832⟩,⟨⟨(R u79 Z753 79),(R (R Z5258 u36 36) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1813,(R Z6078 u70 70),Z1813,Z1813⟩,⟨(R u63 Z3037 63),(R Z7235 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4909 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1154 u24 24),Z5418,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u34 Z2147 34),(R Z6512 u94 94),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u63 Z3273 63),(R Z7682 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,Z5654,Z1370,Z1370⟩,⟨Z2394,(R Z6878 u116 116),Z2394,Z2394⟩,Z3613⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5153 u36 36) u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1512,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1512,Z1512⟩,⟨(R u118 Z2787 118),(R Z7079 u116 116),(R u118 Z2787 118),(R u118 Z2787 118)⟩,Z3884⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u33 33),Z6136,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z3096,Z7283,Z3096,Z3096⟩,(R Z4432 u36 36)⟩⟩,⟨⟨⟨Z149,(R (R Z4936 u76 76) u84 84),Z149,Z149⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5506,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2235,(R Z6664 u116 116),Z2235,Z2235⟩,⟨Z3359,(R Z7843 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,(R Z5708 u36 36),Z1398,Z1398⟩,⟨(R u49 Z2515 49),(R Z6917 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3645⟩,⟨⟨Z694,Z5192,Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5903,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2847 127),(R (R Z7125 u94 94) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4070 u76 76)⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z5328 u86 86),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1923,Z6200,Z1923,Z1923⟩,⟨(R u127 Z3154 127),(R Z7348 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4718 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z5367 u86 86),Z980,Z980⟩,⟨(R Z2025 u104 104),(R Z6284 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3232 63),Z7463,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4969 u36 36) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1288,Z1288⟩,⟨Z2318,Z6752,Z2318,Z2318⟩,Z3491⟩,⟨⟨(R u15 Z519 15),(R (R Z5081 u86 86) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1433,(R (R (R Z5764 u36 36) u48 48) u112 112),Z1433,Z1433⟩,⟨(R u49 Z2598 49),(R (R Z6979 u70 70) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3763⟩,⟨⟨(R u15 Z741 15),(R Z5234 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,(R Z6040 u70 70),Z1782,Z1782⟩,⟨(R u122 Z2992 122),Z7197,(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R (R Z4216 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),(R Z5387 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2107 u33 33),(R Z6440 u116 116),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z3257 127),(R Z7635 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4993 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u122 Z1323 122),(R Z5614 u36 36),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2354,(R Z6790 u116 116),Z2354,Z2354⟩,Z3553⟩,⟨⟨Z585,Z5129,Z585,Z585⟩,⟨(R Z1497 u94 94),(R (R Z5811 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2719 49),Z7047,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3861⟩,⟨⟨Z758,(R Z5266 u84 84),Z758,Z758⟩,⟨Z1853,(R Z6086 u70 70),Z1853,Z1853⟩,⟨(R u127 Z3051 127),(R Z7243 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4354 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4918 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1161 88),(R Z5433 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2191,(R (R Z6524 u94 94) u116 116),Z2191,Z2191⟩,⟨(R u127 Z3295 127),(R Z7708 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z5019 u36 36) u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1381,Z5661,Z1381,Z1381⟩,⟨(R Z2399 u106 106),(R Z6896 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3617⟩,⟨⟨(R u79 Z657 79),Z5157,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R (R Z5853 u48 48) u112 112),Z1516,Z1516⟩,⟨(R u118 (R (R Z2802 u86 86) u114 114) 118),(R Z7107 u94 94),(R u118 (R (R Z2802 u86 86) u114 114) 118),(R u118 (R (R Z2802 u86 86) u114 114) 118)⟩,(R Z3986 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1901,Z6152,Z1901,Z1901⟩,⟨(R u122 Z3109 122),(R Z7296 u94 94),(R u122 Z3109 122),(R u122 Z3109 122)⟩,(R (R Z4456 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4941 u76 76) u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1239,(R Z5514 u106 106),Z1239,Z1239⟩,⟨Z2240,(R Z6713 u70 70),Z2240,Z2240⟩,Z3380⟩,⟨⟨Z471,(R Z5058 u84 84),Z471,Z471⟩,⟨Z1402,Z5717,Z1402,Z1402⟩,⟨(R u113 Z2530 113),(R Z6927 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3665⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5197 u84 84) u86 86),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1628 u24 24),(R Z5942 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2855,(R Z7160 u116 116),Z2855,Z2855⟩,(R Z4122 u84 84)⟩,⟨⟨Z922,(R (R (R Z5336 u48 48) u86 86) u112 112),Z922,Z922⟩,⟨(R u34 Z1929 34),Z6216,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u127 Z3165 127),(R Z7374 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4593 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4758 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,(R (R Z5373 u36 36) u86 86),Z990,Z990⟩,⟨(R u40 Z2033 40),Z6316,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3241 63),(R Z7480 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z255,(R Z4976 u76 76),Z255,Z255⟩,⟨Z1293,(R (R Z5582 u48 48) u112 112),Z1293,Z1293⟩,⟨Z2328,(R Z6761 u116 116),Z2328,Z2328⟩,Z3498⟩,⟨⟨(R u79 Z555 79),(R Z5095 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5783 u36 36) u48 48) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2634 113),(R (R Z6987 u70 70) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3794⟩,⟨⟨(R u79 Z745 79),(R (R Z5240 u84 84) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1796,(R Z6052 u70 70),Z1796,Z1796⟩,⟨(R u122 (R (R Z3012 u106 106) u114 114) 122),Z7222,(R u122 (R (R Z3012 u106 106) u114 114) 122),(R u122 (R (R Z3012 u106 106) u114 114) 122)⟩,(R Z4258 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4890 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5397 u86 86) u106 106),Z1082,Z1082⟩,⟨(R Z2133 u106 106),Z6464,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3261 127),(R (R Z7640 u94 94) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z5000 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u122 Z1330 122),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2366,Z6820,Z2366,Z2366⟩,Z3572⟩,⟨⟨Z589,Z5137,Z589,Z589⟩,⟨Z1503,(R Z5821 u106 106),Z1503,Z1503⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7056,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3873⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1868 u98 98) u116 116),Z6104,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u127 Z3062 127),Z7261,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4398⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4923 u76 76) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1216 88),(R Z5464 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2217,(R Z6592 u116 116),Z2217,Z2217⟩,⟨Z3317,(R (R Z7720 u94 94) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z415 1),(R Z5026 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z5679,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6905 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3632⟩,⟨⟨Z669,(R (R (R Z5174 u48 48) u106 106) u112 112),Z669,Z669⟩,⟨Z1520,(R (R Z5863 u48 48) u112 112),Z1520,Z1520⟩,⟨(R u63 Z2815 63),Z7113,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4009 u36 36)⟩,⟨⟨Z876,(R (R (R Z5307 u48 48) u84 84) u112 112),Z876,Z876⟩,⟨Z1911,Z6170,Z1911,Z1911⟩,⟨(R Z3122 u116 116),(R Z7321 u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R (R Z4500 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1259,(R (R Z5528 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2246,(R Z6719 u70 70),Z2246,Z2246⟩,Z3432⟩,⟨⟨Z483,(R Z5062 u84 84),Z483,Z483⟩,⟨Z1406,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1406,Z1406⟩,⟨(R u113 Z2534 113),(R Z6938 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3691⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u88 Z1649 88),Z5968,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7173,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z4140⟩,⟨⟨Z941,(R (R Z5345 u86 86) u106 106),Z941,Z941⟩,⟨(R u40 (R u34 Z1937 34) 40),Z6234,(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,⟨Z3193,(R Z7423 u94 94),Z3193,Z3193⟩,(R (R Z4636 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4789 u36 36) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,(R (R (R (R Z5378 u36 36) u48 48) u86 86) u112 112),Z1038,Z1038⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R Z6338 u116 116),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u127 Z3249 127),(R Z7575 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z267,(R Z4982 u76 76),Z267,Z267⟩,⟨Z1300,Z5599,Z1300,Z1300⟩,⟨Z2341,(R Z6768 u94 94),Z2341,Z2341⟩,Z3521⟩,⟨⟨Z568,Z5104,Z568,Z568⟩,⟨Z1471,(R Z5789 u106 106),Z1471,Z1471⟩,⟨Z2658,(R Z7012 u70 70),Z2658,Z2658⟩,Z3826⟩,⟨⟨(R u79 Z749 79),(R Z5247 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1800,(R (R Z6060 u70 70) u94 94),Z1800,Z1800⟩,⟨(R u122 (R (R Z3017 u106 106) u114 114) 122),Z7230,(R u122 (R (R Z3017 u106 106) u114 114) 122),(R u122 (R (R Z3017 u106 106) u114 114) 122)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4900 u48 48) u112 112),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R (R Z5412 u48 48) u86 86) u112 112),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2140,(R Z6482 u116 116),Z2140,Z2140⟩,⟨(R u63 Z3266 63),Z7673,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5010 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R (R Z5648 u48 48) u112 112),Z1343,Z1343⟩,⟨(R Z2374 u48 48),(R Z6834 u94 94),(R Z2374 u48 48),(R Z2374 u48 48)⟩,Z3589⟩,⟨⟨(R u15 Z621 15),(R (R Z5144 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,(R (R Z5833 u48 48) u112 112),Z1508,Z1508⟩,⟨(R u113 Z2744 113),Z7070,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3879⟩,⟨⟨(R u79 Z787 79),(R (R Z5274 u36 36) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1873,Z6120,Z1873,Z1873⟩,⟨Z3080,(R Z7269 u116 116),Z3080,Z3080⟩,(R (R Z4408 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4928 u76 76) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5484 u48 48) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2224,Z6616,Z2224,Z2224⟩,⟨Z3328,Z7804,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5703 u48 48) u112 112),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6911 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3639⟩,⟨⟨Z689,(R (R Z5188 u48 48) u112 112),Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5871 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2837 127),(R Z7120 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R Z4036 u48 48) u112 112)⟩,⟨⟨Z888,(R Z5312 u84 84),Z888,Z888⟩,⟨Z1918,Z6186,Z1918,Z1918⟩,⟨(R u63 Z3140 63),Z7338,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4534⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4954 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1264,Z5540,Z1264,Z1264⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6728 u70 70) u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3456⟩,⟨⟨(R Z506 u76 76),(R Z5071 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1410,(R (R Z5743 u48 48) u112 112),Z1410,Z1410⟩,⟨(R u113 Z2538 113),(R Z6959 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3719⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5218 u48 48) u84 84) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6012,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7180,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R (R Z4176 u48 48) u112 112)⟩,⟨⟨(R Z966 u84 84),(R (R Z5353 u36 36) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z6248,Z1977,Z1977⟩,⟨(R (R Z3202 u54 54) u58 58),(R Z7431 u116 116),(R (R Z3202 u54 54) u58 58),(R (R Z3202 u54 54) u58 58)⟩,(R (R (R Z4660 u48 48) u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4710 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z974,(R (R Z5363 u36 36) u86 86),Z974,Z974⟩,⟨Z2019,Z6272,Z2019,Z2019⟩,⟨(R u122 Z3215 122),(R (R Z7441 u94 94) u116 116),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4966 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1285,(R (R Z5555 u48 48) u112 112),Z1285,Z1285⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6745 u116 116),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3467⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5077 u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1421,Z5752,Z1421,Z1421⟩,⟨Z2594,(R Z6974 u70 70),Z2594,Z2594⟩,Z3745⟩,⟨⟨(R u15 Z735 15),(R (R Z5225 u36 36) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R Z6034 u70 70),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u113 Z2955 113),(R Z7191 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4204 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4855 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1065,(R Z5384 u86 86),Z1065,Z1065⟩,⟨Z2084,Z6420,Z2084,Z2084⟩,⟨(R u127 Z3254 127),Z7623,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z273,(R Z4990 u76 76),Z273,Z273⟩,⟨Z1317,(R Z5608 u36 36),Z1317,Z1317⟩,⟨Z2347,(R Z6782 u94 94),Z2347,Z2347⟩,Z3538⟩,⟨⟨Z580,(R Z5120 u106 106),Z580,Z580⟩,⟨(R Z1494 u94 94),(R (R (R Z5798 u48 48) u106 106) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2672 u36 36),Z7038,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3854⟩,⟨⟨(R u79 Z754 79),(R Z5259 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1814,(R Z6080 u70 70),Z1814,Z1814⟩,⟨(R u127 Z3045 127),(R Z7239 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4320⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R Z4910 u76 76),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R u88 Z1156 88),Z5419,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u34 Z2151 34),(R Z6519 u94 94),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z3291 127),(R Z7700 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z353,(R (R Z5015 u36 36) u76 76),Z353,Z353⟩,⟨Z1371,(R Z5656 u106 106),Z1371,Z1371⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6884 u70 70),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3614⟩,⟨⟨(R u79 Z647 79),(R Z5154 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1513,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1513,Z1513⟩,⟨(R u118 Z2793 118),(R Z7096 u94 94),(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5282 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u33 33),Z6140,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u122 Z3100 122),(R Z7284 u116 116),(R u122 Z3100 122),(R u122 Z3100 122)⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨Z158,(R (R Z4938 u76 76) u86 86),Z158,Z158⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5509,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2236,(R Z6678 u116 116),Z2236,Z2236⟩,Z3372⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1399,(R (R (R Z5713 u36 36) u48 48) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2517 49),(R Z6920 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3649⟩,⟨⟨Z695,(R (R Z5194 u84 84) u86 86),Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5911 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2849 127),Z7141,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4084 u36 36) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z5329 u86 86),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1924,Z6204,Z1924,Z1924⟩,⟨(R u127 Z3162 127),(R Z7349 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R (R Z4574 u36 36) u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4720 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,(R (R (R Z5369 u48 48) u86 86) u112 112),Z984,Z984⟩,⟨(R Z2027 u104 104),Z6302,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3233 63),(R Z7465 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4970 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1289,(R (R Z5573 u48 48) u112 112),Z1289,Z1289⟩,⟨Z2319,(R Z6753 u94 94),Z2319,Z2319⟩,Z3493⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R (R Z5770 u36 36) u48 48) u106 106) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2610 49),(R (R Z6983 u70 70) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3765⟩,⟨⟨(R u79 Z742 79),(R Z5236 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,(R Z6042 u70 70),Z1783,Z1783⟩,⟨(R u122 Z2995 122),Z7198,(R u122 Z2995 122),(R u122 Z2995 122)⟩,(R (R (R Z4238 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4872 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),(R Z5388 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2108 u33 33),(R Z6450 u94 94),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3258 127),(R Z7637 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4995 u76 76) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u122 Z1324 122),(R Z5615 u36 36),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2355,(R Z6807 u94 94),Z2355,Z2355⟩,Z3557⟩,⟨⟨Z586,(R (R Z5134 u48 48) u112 112),Z586,Z586⟩,⟨Z1499,(R (R Z5812 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7048,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3863⟩,⟨⟨(R u15 Z759 15),(R Z5267 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z6088 u70 70),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z3056 127),(R Z7244 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4356 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4919 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1162 88),Z5441,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2192,Z6580,Z2192,Z2192⟩,⟨(R u127 Z3297 127),(R (R Z7709 u94 94) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5020 u36 36) u76 76),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1382,Z5662,Z1382,Z1382⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6901 u70 70),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3618⟩,⟨⟨(R u79 Z658 79),(R (R Z5161 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1517,(R (R Z5857 u48 48) u112 112),Z1517,Z1517⟩,⟨(R u118 (R (R Z2804 u86 86) u114 114) 118),Z7109,(R u118 (R (R Z2804 u86 86) u114 114) 118),(R u118 (R (R Z2804 u86 86) u114 114) 118)⟩,Z3994⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5296 u84 84) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1905,Z6155,Z1905,Z1905⟩,⟨(R u122 Z3110 122),Z7299,(R u122 Z3110 122),(R u122 Z3110 122)⟩,Z4466⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z4942 u36 36) u76 76) u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1248,(R (R Z5517 u48 48) u112 112),Z1248,Z1248⟩,⟨Z2241,(R Z6714 u70 70),Z2241,Z2241⟩,Z3417⟩,⟨⟨Z472,(R Z5059 u84 84),Z472,Z472⟩,⟨Z1403,(R (R Z5721 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u113 Z2531 113),(R (R Z6929 u70 70) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3684⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1629,(R Z5956 u70 70),Z1629,Z1629⟩,⟨Z2859,Z7163,Z2859,Z2859⟩,(R Z4126 u86 86)⟩,⟨⟨Z934,(R Z5340 u86 86),Z934,Z934⟩,⟨(R u34 Z1931 34),Z6220,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u127 Z3166 127),(R Z7389 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4606 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4768 u84 84) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R (R Z5374 u36 36) u86 86),Z1025,Z1025⟩,⟨(R u40 Z2034 40),Z6318,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3242 63),(R Z7567 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z261,(R Z4977 u76 76),Z261,Z261⟩,⟨Z1294,(R (R Z5583 u48 48) u112 112),Z1294,Z1294⟩,⟨Z2331,Z6764,Z2331,Z2331⟩,Z3505⟩,⟨⟨(R u79 Z556 79),Z5100,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R (R Z5784 u36 36) u48 48) u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2635 113),(R (R Z6988 u70 70) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3799⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1797,(R Z6054 u70 70),Z1797,Z1797⟩,⟨(R u122 (R Z3013 u114 114) 122),(R Z7224 u116 116),(R u122 (R Z3013 u114 114) 122),(R u122 (R Z3013 u114 114) 122)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4894 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1084,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1084,Z1084⟩,⟨(R Z2134 u106 106),Z6472,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3263 127),Z7654,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5002 u36 36) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u122 Z1334 122),(R Z5636 u106 106),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2367,Z6821,Z2367,Z2367⟩,Z3575⟩,⟨⟨Z590,(R Z5138 u36 36),Z590,Z590⟩,⟨Z1504,(R (R Z5824 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2738 113),(R Z7057 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3874⟩,⟨⟨(R u15 Z764 15),(R (R Z5271 u36 36) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6106,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z3063 127),(R Z7262 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4924 u76 76) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1217 88),(R (R (R Z5469 u36 36) u48 48) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2218,Z6607,Z2218,Z2218⟩,⟨Z3318,(R Z7723 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z426 1),(R Z5027 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R (R Z5683 u48 48) u112 112),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6906 u70 70) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3633⟩,⟨⟨Z671,(R Z5177 u106 106),Z671,Z671⟩,⟨Z1525,(R (R Z5864 u48 48) u112 112),Z1525,Z1525⟩,⟨(R u63 Z2820 63),Z7114,(R u63 Z2820 63),(R u63 Z2820 63)⟩,(R Z4012 u36 36)⟩,⟨⟨Z877,(R (R (R Z5308 u48 48) u84 84) u112 112),Z877,Z877⟩,⟨Z1912,Z6172,Z1912,Z1912⟩,⟨Z3124,(R Z7332 u94 94),Z3124,Z3124⟩,Z4510⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4950 u76 76) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1260,(R Z5532 u36 36),Z1260,Z1260⟩,⟨Z2252,(R (R Z6720 u70 70) u94 94),Z2252,Z2252⟩,Z3434⟩,⟨⟨Z484,(R (R Z5063 u36 36) u84 84),Z484,Z484⟩,⟨Z1407,(R Z5736 u106 106),Z1407,Z1407⟩,⟨(R u113 Z2535 113),(R Z6941 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3697⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5206 u84 84) u86 86),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u88 Z1650 88),(R Z5988 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2912,Z7176,Z2912,Z2912⟩,Z4142⟩,⟨⟨Z961,(R (R (R Z5348 u48 48) u86 86) u112 112),Z961,Z961⟩,⟨(R u34 Z1942 34),Z6242,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R (R Z3198 u54 54) u58 58),Z7425,(R (R Z3198 u54 54) u58 58),(R (R Z3198 u54 54) u58 58)⟩,(R Z4652 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z5379 u36 36) u86 86),Z1044,Z1044⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R Z6340 u116 116),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨(R u127 Z3250 127),(R Z7583 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z269,(R (R Z4984 u76 76) u106 106),Z269,Z269⟩,⟨Z1302,(R Z5601 u106 106),Z1302,Z1302⟩,⟨Z2342,Z6774,Z2342,Z2342⟩,Z3524⟩,⟨⟨Z574,(R Z5105 u36 36),Z574,Z574⟩,⟨Z1490,(R (R Z5792 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2665,(R (R Z7013 u70 70) u116 116),Z2665,Z2665⟩,Z3827⟩,⟨⟨(R u79 Z750 79),(R (R Z5248 u36 36) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z6066 u70 70),Z1808,Z1808⟩,⟨Z3018,Z7232,Z3018,Z3018⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4904 u76 76) u84 84),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1129,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1129,Z1129⟩,⟨(R u34 Z2141 34),(R Z6484 u116 116),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u63 Z3268 63),Z7674,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5011 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R (R Z5649 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2382,(R Z6835 u94 94),Z2382,Z2382⟩,Z3591⟩,⟨⟨(R u15 Z622 15),Z5145,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,(R (R Z5834 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u113 Z2745 113),(R Z7071 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3880⟩,⟨⟨(R u79 Z792 79),(R (R Z5275 u36 36) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,Z6123,Z1885,Z1885⟩,⟨Z3091,Z7278,Z3091,Z3091⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2225,(R Z6620 u116 116),Z2225,Z2225⟩,⟨Z3351,Z7808,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5040 u76 76) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,(R (R Z5704 u48 48) u112 112),Z1395,Z1395⟩,⟨(R u49 Z2509 49),(R Z6912 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3641⟩,⟨⟨Z690,(R (R Z5189 u48 48) u112 112),Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5872,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2840 127),(R Z7122 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4050 u76 76)⟩,⟨⟨Z889,(R (R Z5317 u36 36) u86 86),Z889,Z889⟩,⟨Z1919,Z6188,Z1919,Z1919⟩,⟨(R u127 Z3151 127),Z7339,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4538 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4956 u36 36) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1265,(R (R (R Z5547 u36 36) u48 48) u112 112),Z1265,Z1265⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6731,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3458⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5072 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1411,(R (R Z5747 u48 48) u112 112),Z1411,Z1411⟩,⟨(R (R u113 Z2540 113) u114 114),(R (R Z6960 u70 70) u94 94),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3724⟩,⟨⟨(R u15 Z730 15),(R Z5220 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7183,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z4178⟩,⟨⟨(R Z967 u84 84),(R Z5354 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1978 40),(R Z6250 u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z3203 u54 54) u58 58),(R Z7435 u94 94),(R (R Z3203 u54 54) u58 58),(R (R Z3203 u54 54) u58 58)⟩,(R (R Z4678 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26181 ok26181)
