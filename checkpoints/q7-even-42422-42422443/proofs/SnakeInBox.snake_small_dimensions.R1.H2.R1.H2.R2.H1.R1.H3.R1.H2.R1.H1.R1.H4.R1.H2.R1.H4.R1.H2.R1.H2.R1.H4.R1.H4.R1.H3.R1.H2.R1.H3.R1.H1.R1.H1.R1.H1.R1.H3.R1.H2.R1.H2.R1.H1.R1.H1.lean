import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 108863999754296) (lf 57349)) (node (lf 3959808043) (lf 1135026965952036954) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 102259816349736) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 1099000914557960212) (lf 8389533805) (lf 8389533805))) (node (node (lf 109960357789828) (lf 3416479) (lf 7231952432688632627242) (lf 109960357789828)) (node (lf 11363716799950966136852) (lf 85764591550488) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1089990970752647314) (lf 864790092018352180) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982748852) (lf 81372987424776) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 83418980840616371454885892) (lf 1134996726765027356) (lf 7969885260326791331908) (lf 83418980840616371454885892)) (node (lf 67624059232299) (lf 963875879145439256) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564376776) (lf 9298077849736501100602) (lf 14564376776) (lf 14564376776)) (node (lf 68727329366109) (lf 13288128524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87971467575444) (lf 864793393975787578) (lf 87971467575444) (lf 87971467575444)) (node (lf 112713432342661) (lf 7527109337371195686940) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 112157702914124) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 7231952420594004721684) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3342675) (lf 16375513148) (lf 1204363)) (node (lf 11142328850567594852390) (lf 702640712344371216) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7315496973) (lf 109956800512040) (lf 7315496973) (lf 7315496973)) (node (lf 7449960527) (lf 15839518828) (lf 7449960527) (lf 7449960527))) (node (node (lf 1946263557) (lf 89619861979152) (lf 101162049568824) (lf 1946263557)) (node (lf 93696104730989123407757334) (lf 102258474024984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972254741) (lf 98963563331636) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 118756383326216) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 117660831105064) (lf 8707836088069808390212) (lf 12282159251)) (node (lf 4094124085) (lf 112157702848536) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 8043699256020504772672) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975724) (lf 1062950674377408524) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826977) (lf 105564055928896) (lf 1826977) (lf 1826977)) (node (lf 963880284776317062) (lf 7896107269240841109532) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 1135043453861691470) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 8707754996888236507156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 107762072748165) (lf 3473761) (lf 13556842570) (lf 107762072748165)) (node (lf 1425552) (lf 7084369458605781860368) (lf 1425552) (lf 1425552)) (node (lf 7449731143) (lf 7516880936) (lf 7449731143) (lf 7449731143)) (node (lf 16443662547) (lf 1004413780731969604) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 10939383832) (lf 9002920936257845018680) (lf 9346855575561)) (node (lf 1515577) (lf 819754091852234776) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 864791191529979958) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 882780298319200264) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107194376) (lf 107214061338670) (lf 8707836091368343273546) (lf 84628054252200188107194376)) (node (lf 532543) (lf 136347495825432) (lf 532543) (lf 532543)) (node (lf 6241869853) (lf 1135012667536048192) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 972892974139195404) (lf 2056431) (lf 2056431))) (node (node (lf 270361) (lf 981896882039767116) (lf 270361) (lf 270361)) (node (lf 7047028805) (lf 1116978477548601372) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 122609640030271) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 1098959680724336660) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 16375513192) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 7896125277042280857616) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12396716463577138528272) (lf 1116988373153251374) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 112434676557187077582258228) (lf 1099000918181838922) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 972886377069330492) (lf 14161191059)) (node (lf 66524279119897) (lf 100061195714584) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426882133) (lf 1116992771199991862) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615707) (lf 9002956938666584981512) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 98966986162228) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119008) (lf 7379481341585722294300) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 138553297944780) (lf 1117002666804412488) (lf 138553297944780) (lf 138553297944780)) (node (lf 8658034753) (lf 115458653700116) (lf 8658034753) (lf 8658034753))) (node (node (lf 88859811084653856798556166) (lf 117658683621460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118760746303624) (lf 918833285130780712) (lf 118760746303624) (lf 118760746303624)) (node (lf 7315742763) (lf 122609103093772) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 115460130095146) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 120958627840056) (lf 155655)) (node (lf 129204361715851) (lf 702640708586242064) (lf 129204361715851) (lf 129204361715851)) (node (lf 5167996941) (lf 1135009369000722472) (lf 5167996941) (lf 5167996941)) (node (lf 139104127639757) (lf 14966734898) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2885787659) (lf 3359103) (lf 9003001993354556440618) (lf 2885787659)) (node (lf 134702591025301) (lf 864776894657298456) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610195) (lf 900818886755680308) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 8117233999950018412552) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 98966985670696) (lf 7748542345840383574084) (lf 85771907383428)) (node (lf 138001260109995) (lf 1135012667535654936) (lf 138001260109995) (lf 138001260109995)) (node (lf 16644776136) (lf 1135009369000935482) (lf 16644776136) (lf 16644776136)) (node (lf 114852675792889672658419772) (lf 14764703756) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120956816408724) (lf 102265520767034) (lf 120956816408724) (lf 120956816408724)) (node (lf 918844288368394372) (lf 9150422815860589019164) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876131) (lf 9150548943038434689100) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 882786895388966932) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3424599) (lf 118760409858116) (lf 1597587)) (node (lf 11745452175) (lf 819734300642836496) (lf 11745452175) (lf 11745452175)) (node (lf 59929625468941) (lf 112155421147176) (lf 59929625468941) (lf 59929625468941)) (node (lf 131407344877742) (lf 860288695306485802) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3154255887) (lf 89620666875928) (lf 7748515317645549535288) (lf 3154255887)) (node (lf 101717107859607) (lf 5234819096) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045589) (lf 981883680853753908) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440295513) (lf 134149546344456) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429905047) (lf 13087146024) (lf 1098986069003403332) (lf 14429905047)) (node (lf 8389107771) (lf 7516831768) (lf 8389107771) (lf 8389107771)) (node (lf 120410684874907) (lf 105558754050112) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204256988) (lf 909834881834975244) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1826971) (lf 109962102161480) (lf 1826971) (lf 1826971)) (node (lf 1646665) (lf 918820091528314908) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1135024762163740756) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 9002920916466635718676) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 120960372670546) (lf 2617368583)) (node (lf 1466419) (lf 837748703044780048) (lf 1466419) (lf 1466419)) (node (lf 7583948877) (lf 1135024762163740712) (lf 7583948877) (lf 7583948877)) (node (lf 16846315731) (lf 1099000917779185732) (lf 16846315731) (lf 16846315731))) (node (node (lf 2214731789) (lf 117660831105048) (lf 8117540271112959230008) (lf 2214731789)) (node (lf 66524279136309) (lf 918833285130780696) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415255) (lf 900819986267308086) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775325369) (lf 74773770502152) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107389979) (lf 107214061568046) (lf 8117540285406610391122) (lf 6107389979)) (node (lf 1581247) (lf 810733698323644444) (lf 1581247) (lf 1581247)) (node (lf 6241820749) (lf 918844282663174216) (lf 6241820749) (lf 6241820749)) (node (lf 2023647) (lf 1062968266563715084) (lf 2023647) (lf 2023647))) (node (node (lf 12953329821) (lf 10939433038) (lf 12953329821) (lf 12953329821)) (node (lf 7047159881) (lf 9298140883638609985564) (lf 7047159881) (lf 7047159881)) (node (lf 1108016365720617126) (lf 14966390792) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309875) (lf 11140562982) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541666230281) (lf 3309941) (lf 7969822193439333613606) (lf 22541666230281)) (node (lf 1482805) (lf 981863889644404752) (lf 1482805) (lf 1482805)) (node (lf 63228026216531) (lf 7527091336166825705524) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 1099000918718709842) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 864780749122306076) (lf 972892974139195452) (lf 14161240211)) (node (lf 66524279021593) (lf 1135007169977434136) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973401625) (lf 7527136375461634375738) (lf 5973401625) (lf 5973401625)) (node (lf 8255135803) (lf 1098953083654569992) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129505521677) (lf 878304194132918326) (lf 51129505521677) (lf 51129505521677)) (node (lf 680003) (lf 7084360458003596869660) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 9150548940839411433544) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 129752305074196) (lf 17249050873) (lf 17249050873))) (node (node (lf 127005875364007) (lf 7516880931) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 98963563118632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960235) (lf 129757338238988) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 129753781469226) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 13153894460) (lf 1138821)) (node (lf 1053944578863022218) (lf 918813493921251344) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625469003) (lf 105558753935400) (lf 59929625469003) (lf 59929625469003)) (node (lf 130307833233612) (lf 14966882372) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11476787339) (lf 3506559) (lf 1098976173398392882) (lf 11476787339)) (node (lf 1098979476296319124) (lf 963856087935844376) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51132995624981) (lf 918833285265195060) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 93467615510536) (lf 16712130803) (lf 16712130803))) (node (node (lf 98966516703364) (lf 107214866432040) (lf 9002920942854914785348) (lf 98966516703364)) (node (lf 1126004372998078634) (lf 963880277192015896) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 51133398278171) (lf 7527172407557188288576) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245805) (lf 972868784883023884) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221207) (lf 981891933633462330) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 864776895597117468) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 117653516222542) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 7305793440084505690132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 134153572876356) (lf 1409359877)) (node (lf 16040452239) (lf 963849490866176016) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629957) (lf 1135019264605519912) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 1004413779524010034) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301985295) (lf 107214463729688) (lf 8707746009480191049784) (lf 5301985295)) (node (lf 135801968418983) (lf 7516520472) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 981883682330198068) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 828737102253850632) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48929945329673) (lf 138551552344104) (lf 8117540278809540624454) (lf 48929945329673)) (node (lf 68723839311925) (lf 119852807913496) (lf 68723839311925) (lf 68723839311925)) (node (lf 8191345281055680184474) (lf 1135012667535769664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 1062957271447273484) (lf 974959) (lf 974959))) (node (node (lf 1826959) (lf 963880284506996808) (lf 1826959) (lf 1826959)) (node (lf 40136939708425) (lf 85767544750108) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 136347495825492) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 8707809040083765051412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 120960775323736) (lf 9597689991)) (node (lf 102816619602099) (lf 7527172381168909221904) (lf 102816619602099) (lf 102816619602099)) (node (lf 647185) (lf 7527082325669036064814) (lf 647185) (lf 647185)) (node (lf 2007157) (lf 1004423676470984774) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 136352529055768) (lf 9003002001051137835064) (lf 1204243)) (node (lf 31339772715033) (lf 98963563118616) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116066455) (lf 918834385179476022) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956054201) (lf 7969876220142187741192) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698127515) (lf 819754099167117364) (lf 9003002015344788996178) (lf 14698127515)) (node (lf 1581121) (lf 900805692213231644) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 963880277192065096) (lf 6241755165) (lf 6241755165)) (node (lf 9445859000902036996286) (lf 91269397528596) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 352291) (lf 119857706909774) (lf 352291) (lf 352291)) (node (lf 119310502125765) (lf 900815587817930792) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 1099000913752653832) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 11140923430) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 91266444918822) (lf 79791760605869319544422404)) (node (lf 33538661834773) (lf 963849490866536464) (lf 33538661834773) (lf 33538661834773)) (node (lf 102158438020455122562727954) (lf 7084387492795500675124) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028021) (lf 1062972122370768988) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944596496403) (lf 89620667334684) (lf 118754235842620) (lf 15944596496403)) (node (lf 136902151184565) (lf 963872580610506776) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120901717) (lf 864793390553235514) (lf 8120901717) (lf 8120901717)) (node (lf 16980598971) (lf 972858889278226444) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 107214598209590) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 8043591149838238384156) (lf 1728707) (lf 1728707)) (node (lf 761889) (lf 1117002666804641864) (lf 761889) (lf 761889)) (node (lf 3162371) (lf 9002758786880050085908) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981061849222) (lf 136350381572180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 900819985864507432) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 1004400583371014164) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 107764085456946) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 14496235580) (lf 1138823)) (node (lf 7315218445) (lf 79172353589264) (lf 7315218445) (lf 7315218445)) (node (lf 7315497029) (lf 1116998268757737512) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 14967046232) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 878287698908119056) (lf 891813885987225656) (lf 13624500363)) (node (lf 31339772796967) (lf 1134992876326060056) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076869) (lf 918833287546896436) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 107761266884616) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 10939383848) (lf 8707809066472044118084) (lf 5838675991)) (node (lf 35738222026805) (lf 112155421147160) (lf 35738222026805) (lf 35738222026805)) (node (lf 50033349713947) (lf 9150485886046581620800) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224719069) (lf 909828284765110284) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319067) (lf 1135014320964337722) (lf 1319067) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 9298023790048298139676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 138546787287118) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 882786897804951572) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 129755660517446) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 810727102998806544) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 129757137707210) (lf 136347495546920) (lf 129757137707210) (lf 129757137707210)) (node (lf 8255332403) (lf 1004413779926663224) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222795) (lf 107215269134360) (lf 891813888269008952) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 819750793317302296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12617969311018801217558) (lf 7379562420672666271798) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 113643749955258445950943320) (lf 8117396129536604045320) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054144109948558278664) (lf 837765199141748782) (lf 8117513259410799607882) (lf 84628054144109948558278664)) (node (lf 4094074909) (lf 117655261069336) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 1116998268757901376) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 945866977925742604) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 1117002671837872200) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745223) (lf 1116978477548552220) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1135043453861691504) (lf 7047274567) (lf 7047274567)) (node (lf 3522857) (lf 9002983966861419020308) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 14764802140) (lf 11208351879)) (node (lf 133603213615283) (lf 900799097828081680) (lf 133603213615283) (lf 133603213615283)) (node (lf 630801) (lf 900815590502498350) (lf 630801) (lf 630801)) (node (lf 66528305913909) (lf 1004418179181199434) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570453523) (lf 783715955829489692) (lf 972885277557686332) (lf 5570453523)) (node (lf 35737953542169) (lf 864791188308672536) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 1135007169977630774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521802424) (lf 7969885227341442498568) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698111115) (lf 98966985883700) (lf 1062968266563846232) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 981870486713860124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139103053766861) (lf 1135017065582280776) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056893) (lf 9932603412) (lf 1056893) (lf 1056893))) (node (node (lf 1466531) (lf 136350381572174) (lf 1466531) (lf 1466531)) (node (lf 118760746303684) (lf 819754091852234792) (lf 118760746303684) (lf 118760746303684)) (node (lf 108807456308923179341512744) (lf 122607894986764) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 11408998442) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 9002956955159259398182) (lf 110510650499205)) (node (lf 64325524332597) (lf 1134986279256752144) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605361344659) (lf 7379562419573154644020) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513076) (lf 828737101985054728) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 46732801155093) (lf 981891931620196380) (lf 1098999263142838332) (lf 46732801155093)) (node (lf 136352328261814) (lf 900825483422728216) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973286937) (lf 900822185290563642) (lf 5973286937) (lf 5973286937)) (node (lf 16846250171) (lf 11945787404) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 107214598438966) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681079912863791333380) (lf 819740899725983772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 112157702864972) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 7231925398996240449556) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 117660831318102) (lf 57727112241161) (lf 57727112241161)) (node (lf 981896882577490058) (lf 100063074762792) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15772246187) (lf 1004413777510744084) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 129754318340146) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 111063023042616) (lf 155653)) (node (lf 3154468875) (lf 136352529055856) (lf 3154468875) (lf 3154468875)) (node (lf 5167996997) (lf 102260219002920) (lf 5167996997) (lf 5167996997)) (node (lf 7584194637) (lf 12819152934) (lf 7584194637) (lf 7584194637))) (node (node (lf 109960827576454) (lf 3441021) (lf 7748461266753439596586) (lf 109960827576454)) (node (lf 101716973740181) (lf 783712100156669976) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929206034056095482002) (lf 9150449850652492824628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 666607515668217864) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 1135014318951071772) (lf 8117459212916736180292) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 981890277923356696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16644776150) (lf 102260219166778) (lf 16644776150) (lf 16644776150)) (node (lf 68727329366077) (lf 13556596748) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990879889489084564) (lf 900827140340645946) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571875973) (lf 837755297832845340) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 1117004865827668044) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 7748461254658811691028) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3424597) (lf 108864805060676) (lf 1335435)) (node (lf 11142328850567594852366) (lf 8043483056850111528976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625468997) (lf 109958679560232) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 16376389748) (lf 7449731119) (lf 7449731119))) (node (node (lf 5167620109) (lf 107212048072720) (lf 1098979471933276216) (lf 5167620109)) (node (lf 101717107957927) (lf 105557411561496) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 1116991671688085556) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 120955406614536) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 119857706909736) (lf 9002983993249698086980) (lf 14429642899)) (node (lf 33539064504349) (lf 1117004865827602456) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733439131) (lf 918839884616663104) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 1098979471933243404) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269911) (lf 107215269527616) (lf 1269911) (lf 1269911)) (node (lf 1035937878814244998) (lf 900805694897848348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 981902372551442516) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 9002902902068126203924) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3490145) (lf 129755928952906) (lf 1105927)) (node (lf 12886327440) (lf 819734304535265296) (lf 12886327440) (lf 12886327440)) (node (lf 5302181903) (lf 136347495596072) (lf 5302181903) (lf 5302181903)) (node (lf 16443662515) (lf 1004418178778546244) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 13086867480) (lf 7969939296925250109496) (lf 1140973581)) (node (lf 35737953558581) (lf 837768490630152216) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 9150449851752004452406) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955257345633878072) (lf 891787497708158984) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 963877534318641198) (lf 9002983996548232970314) (lf 1269787)) (node (lf 516155) (lf 138546787516440) (lf 516155) (lf 516155)) (node (lf 68725718605909) (lf 9298276011418640646208) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 1098993765584617484) (lf 2056415) (lf 2056415))) (node (node (lf 270353) (lf 112161125695564) (lf 270353) (lf 270353)) (node (lf 4899512329) (lf 1134992876326518812) (lf 4899512329) (lf 4899512329)) (node (lf 16577781959) (lf 1004384089891045384) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 93469628776486) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 134156257230956) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 918813496337596432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 1116988373153480750) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 1004421478253002834) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 878301993364799516) (lf 108858631045180) (lf 12013723795)) (node (lf 35737953443865) (lf 963870381587218456) (lf 35737953443865) (lf 35737953443865)) (node (lf 48934106603545) (lf 1135007169977909302) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389615675) (lf 972852293282758664) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 1135006073083625524) (lf 51129237069845) (lf 51129237069845)) (node (lf 565315) (lf 783712102706954268) (lf 565315) (lf 565315)) (node (lf 121510666272924) (lf 1135017065582329928) (lf 121510666272924) (lf 121510666272924)) (node (lf 1056881) (lf 118757188632596) (lf 1056881) (lf 1056881))) (node (node (lf 88859811120682653817520134) (lf 117660831105108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118760746287240) (lf 98961281417256) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449960523) (lf 122609640030220) (lf 7449960523) (lf 7449960523)) (node (lf 3350935) (lf 118758665027626) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 12348883000) (lf 155659)) (node (lf 837765199679471754) (lf 810727101253746704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688581) (lf 900825483422728232) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127590605) (lf 12819300408) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033271307) (lf 3383707) (lf 828760191998033970) (lf 5033271307)) (node (lf 101167217918100) (lf 900805692213133336) (lf 101167217918100) (lf 101167217918100)) (node (lf 48933972369429) (lf 900818887158333492) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 8707529810309797806088) (lf 8121147447) (lf 8121147447))) (node (node (lf 98966516703378) (lf 107214463729704) (lf 7969903274725300846660) (lf 98966516703378)) (node (lf 138001260109979) (lf 918844280247222296) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 1116994970223247418) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 851980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120957017759892) (lf 107214866595898) (lf 120957017759892) (lf 120957017759892)) (node (lf 8412634141899923931268) (lf 9297996768450533867548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 9298140910026889052236) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 945837291111677972) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 120959433146436) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 918813493921382416) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849541) (lf 112155823800360) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194665) (lf 1004421475568648234) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301723147) (lf 107212852920344) (lf 7969876246530466807864) (lf 5301723147)) (node (lf 135802102669479) (lf 5637472280) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 98963563380788) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295481) (lf 747672308961034248) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 963870385950048390) (lf 136350381572136) (lf 7748542346939895201862) (lf 963870385950048390)) (node (lf 68723570860061) (lf 136347495546904) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855771) (lf 981890277923471424) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056887) (lf 945863679390810124) (lf 1056887) (lf 1056887))) (node (node (lf 1237135) (lf 109964249645128) (lf 1237135) (lf 1237135)) (node (lf 4899528773) (lf 8043699236229295472668) (lf 4899528773) (lf 4899528773)) (node (lf 7315693637) (lf 119854284357716) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 7969939277134040809492) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 14093713490) (lf 4764852231)) (node (lf 32439284441139) (lf 7379562399781945344016) (lf 32439284441139) (lf 32439284441139)) (node (lf 647241) (lf 136347495825448) (lf 647241) (lf 647241)) (node (lf 16846315699) (lf 1004413780866187334) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956873) (lf 119859854393368) (lf 972878681561825336) (lf 9731956873)) (node (lf 35737953558569) (lf 98961281417240) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164807) (lf 7896107283534492270646) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 1062924286098374664) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361555) (lf 1116988376039227438) (lf 972892975212986450) (lf 10537361555)) (node (lf 1564859) (lf 819740897712603164) (lf 1564859) (lf 1564859)) (node (lf 8389369941) (lf 9150503904843137646664) (lf 8389369941) (lf 8389369941)) (node (lf 2023615) (lf 1098997064119549964) (lf 2023615) (lf 2023615))) (node (node (lf 12953329809) (lf 5637783619) (lf 12953329809) (lf 12953329809)) (node (lf 5973286921) (lf 1116978477548830748) (lf 5973286921) (lf 5973286921)) (node (lf 62129454243881) (lf 1004413776705437704) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326259) (lf 107763280150566) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40133852274697) (lf 3342709) (lf 8707691956389057855526) (lf 40133852274697)) (node (lf 33538930286643) (lf 79172354031632) (lf 33538930286643) (lf 33538930286643)) (node (lf 50033618214931) (lf 819754093865517108) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641320629) (lf 1004423677678944344) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 900827138327379996) (lf 990907372917112892) (lf 14161436819)) (node (lf 106115288719541) (lf 864793387331960856) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 864793388271534138) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599027) (lf 9932275724) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 878307492667850806) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 7379508363183486566428) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 9298122893429356281928) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 134150351650836) (lf 17249050817) (lf 17249050817))) (node (node (lf 819750800901554310) (lf 10939662420) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 1135006070465789992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 134155384815628) (lf 16846266603) (lf 16846266603)) (node (lf 3473729) (lf 134151828045866) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 13288128572) (lf 1204357)) (node (lf 8633913991695749628042) (lf 79170071887888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688525) (lf 963875879145439272) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554371817676) (lf 14966898758) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 13624270987) (lf 3539327) (lf 9002956961756329164850) (lf 13624270987)) (node (lf 134152566751380) (lf 981870486713761816) (lf 134152566751380) (lf 134152566751380)) (node (lf 64327135158341) (lf 918833285667848244) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 97865662087176) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 105564055535656) (lf 7969939303522319876164) (lf 1237015)) (node (lf 1126004372998078618) (lf 109958679560216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 67626206978123) (lf 900825483825446976) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245789) (lf 945853783786012684) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 102265521045562) (lf 221199) (lf 221199)) (node (lf 98531217821735768226848834) (lf 864776895999770652) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990891) (lf 119852807913550) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 7748515297854340235284) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 118760544075846) (lf 4630585349)) (node (lf 96218744414351) (lf 79172353720336) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464516) (lf 5637783592) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852679251) (lf 1099000916571226162) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 107214597963800) (lf 9002893914660080746552) (lf 9731956875)) (node (lf 135801968418967) (lf 136347495235608) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003847) (lf 9298140896832749518900) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528305946681) (lf 7231952413996934955016) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48932092846101) (lf 810743601377476654) (lf 972886378143219782) (lf 48932092846101)) (node (lf 4362575901) (lf 7516880920) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956933029675162) (lf 963875879145603136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889000144529899582) (lf 1098986069003108364) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 8191210140627507527822) (lf 981894683016511560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973286983) (lf 963856087936253980) (lf 5973286983) (lf 5973286983)) (node (lf 16443547845) (lf 138546787516500) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 9002956945263654748180) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3260777) (lf 14496366680) (lf 10134560903)) (node (lf 100617462112403) (lf 900799095546380304) (lf 100617462112403) (lf 100617462112403)) (node (lf 7583948817) (lf 810743596075876398) (lf 7583948817) (lf 7583948817)) (node (lf 68727597867093) (lf 1062972120894373958) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 138551552344088) (lf 1062950674377801784) (lf 3422724115)) (node (lf 66524279136297) (lf 1116991671687872536) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571270) (lf 100061195911222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315284696) (lf 8117450172732132589576) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627475) (lf 878301994975412276) (lf 1098993765584797778) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 918820090991149084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389369885) (lf 981894675969982536) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 93468420816916) (lf 2105473) (lf 2105473))) (node (node (lf 417827) (lf 119859854393422) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 95662746484776) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 122605478772748) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473719) (lf 129753513033766) (lf 3473719) (lf 3473719)))) (node (node (node (lf 79791760605869320014209030) (lf 3449251) (lf 1062940778772791334) (lf 79791760605869320014209030)) (node (lf 64325524299827) (lf 981863889644453904) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361377491) (lf 837768492375031860) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205941) (lf 1099008066416705644) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15944596496389) (lf 107212853379100) (lf 1062968266563715132) (lf 15944596496389)) (node (lf 105565532897460) (lf 102262098051096) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973385241) (lf 9150449853951027707962) (lf 5973385241) (lf 5973385241)) (node (lf 16846315739) (lf 1098959680723648524) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 963877534855512118) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 810733702350274588) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 1135017065582559304) (lf 729121) (lf 729121)) (node (lf 3187075) (lf 6567806583544469602324) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707295297670) (lf 136352529055828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243915) (lf 918834384642424872) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943787) (lf 122605479100436) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 108863597101106) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 14764703804) (lf 1204359)) (node (lf 7315365901) (lf 1116971880478343184) (lf 7315365901) (lf 7315365901)) (node (lf 5167947789) (lf 1135012667535654952) (lf 5167947789) (lf 5167947789)) (node (lf 7584211047) (lf 14967079004) (lf 7584211047) (lf 7584211047))) (node (node (lf 909820593553129611) (lf 107212047712272) (lf 909828284765143096) (lf 909820593553129611)) (node (lf 65424633258023) (lf 95660598951960) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672078421) (lf 9298077846437966217268) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 108860778528776) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 13086867496) (lf 9002956971651933814852) (lf 3691175955)) (node (lf 4362575931) (lf 112155823800344) (lf 4362575931) (lf 4362575931)) (node (lf 12765696388745191374874) (lf 9298059838636526469184) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224653533) (lf 972878680487821324) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319063) (lf 105564055650368) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 7527172387765978988572) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 117655261069390) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 8707745989688981749780) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 134153707094086) (lf 10000343173)) (node (lf 12953444497) (lf 810727103401459728) (lf 12953444497) (lf 12953444497)) (node (lf 129757137707204) (lf 138546787237928) (lf 129757137707204) (lf 129757137707204)) (node (lf 7718199347) (lf 972882535221231672) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 109964249595928) (lf 9002902921859335503928) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 837765192095219736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788950) (lf 7527136373262611120182) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955258445950943288) (lf 828737105206640648) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107210772) (lf 878304193596047406) (lf 9002956974950468698186) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 1117010363385823256) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 1135012667535818816) (lf 6241869909) (lf 6241869909)) (node (lf 2105567) (lf 972888576092618764) (lf 2105567) (lf 2105567))) (node (node (lf 270365) (lf 112161125417036) (lf 270365) (lf 270365)) (node (lf 48933166964745) (lf 1134992876326469660) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 122605479125012) (lf 7047274535) (lf 7047274535)) (node (lf 3391789) (lf 8707854076080038838292) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 129757136912476) (lf 13355835527)) (node (lf 102816619585683) (lf 9150485859658302554128) (lf 102816619585683) (lf 102816619585683)) (node (lf 925769) (lf 95663149400110) (lf 925769) (lf 925769)) (node (lf 68727329169461) (lf 1004421477716131914) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 878297595318222876) (lf 990899676335603772) (lf 10134659219)) (node (lf 66524816023605) (lf 900819985864507416) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798001593970114710) (lf 981884780365381686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315055288) (lf 891787499989942280) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698373275) (lf 107214463942708) (lf 1098997064119681112) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 85769423487004) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 121510733389981) (lf 963880277192114248) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067521) (lf 107762072190996) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368103) (lf 136352529055822) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 837768490630152232) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 108807751456828358694338600) (lf 14965768204) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 107763548586026) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79174032212100) (lf 3219847) (lf 8117540261217354580006) (lf 79174032212100)) (node (lf 64325255864341) (lf 9298140877041540218896) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089990970954113218) (lf 7527136372163099492404) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863540) (lf 74770817318920) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46732801187861) (lf 89620667564060) (lf 129749620686908) (lf 46732801187861)) (node (lf 136352328261812) (lf 918839882200645656) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120901657) (lf 900822185693216826) (lf 8120901657) (lf 8120901657)) (node (lf 16846119099) (lf 12348489740) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 1116999922186387510) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681115941660810297348) (lf 819740901605031964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 1117004865827618892) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 7748434233061047418900) (lf 3260675) (lf 3260675))) (node (node (lf 57728185999369) (lf 1135024766928781398) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 1116992771199516712) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 1004418175557320724) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 134152364916786) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 115461069619256) (lf 286725)) (node (lf 102816082649227) (lf 138549404860528) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241755211) (lf 102262098051112) (lf 6241755211) (lf 6241755211)) (node (lf 8389501005) (lf 14966636582) (lf 8389501005) (lf 8389501005))) (node (node (lf 109960827576452) (lf 3506557) (lf 828755796904312874) (lf 109960827576452)) (node (lf 134702591025331) (lf 810733698323546136) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133264076883) (lf 9298023803242437673012) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147507) (lf 7231790284410349322248) (lf 8121147507) (lf 8121147507))) (node (node (lf 99516339626117) (lf 95668450738216) (lf 891820485338775620) (lf 99516339626117)) (node (lf 94905178124558541550600218) (lf 105560632983576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136354006221000) (lf 1116994970222968890) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329235005) (lf 14093533196) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990879889489084564) (lf 918836589504331834) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840311429) (lf 837755298235498524) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 1135019264605585484) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 8707691946493453205524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3359063) (lf 111063828348996) (lf 1597579)) (node (lf 11142328850567594819598) (lf 702640714223419408) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458639373) (lf 1117002666804314152) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 1004413778718703654) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000833945388945089052676) (lf 89619862257680) (lf 7305793459875714990136) (lf 81000833945388945089052676)) (node (lf 101717107957911) (lf 109955994943512) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045637) (lf 1135006070466002996) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 9127657480) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 119859854393384) (lf 8707854102468317904964) (lf 12282159239)) (node (lf 68723570860085) (lf 5637783576) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003542139083) (lf 9150503900445091135552) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606910172) (lf 118753161871372) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269903) (lf 1116999922857476160) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 9298059818845317169180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 117655261069396) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 7748542319452104507412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 134153975529546) (lf 2617319431)) (node (lf 12886327440) (lf 9150404794865009737744) (lf 12886327440) (lf 12886327440)) (node (lf 12322920480632667160590) (lf 138546787287080) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16577880275) (lf 1004421477313478724) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 13086916632) (lf 8117513249515194957880) (lf 18143082815497)) (node (lf 31339772813353) (lf 864790088797028376) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 9298023804341949300790) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 972852292208787464) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3959660571) (lf 981891932828155950) (lf 8707854105766852788298) (lf 3959660571)) (node (lf 516151) (lf 1135043453861691416) (lf 516151) (lf 516151)) (node (lf 51133398294557) (lf 918844280381472840) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 990910671452045324) (lf 2056383) (lf 2056383))) (node (node (lf 532513) (lf 112163273179212) (lf 532513) (lf 532513)) (node (lf 57730333745221) (lf 963856089681149980) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 9127321608) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 97867675353126) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3178869) (lf 765703200144965670) (lf 1122313)) (node (lf 8929061900174174208146) (lf 79170474983440) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 50033618231379) (lf 7084369478396991160372) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 1004423677276291154) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161207443) (lf 837759151358033948) (lf 972888576092618812) (lf 14161207443)) (node (lf 66524816023593) (lf 100063074762776) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973401673) (lf 9298276005921082507318) (lf 5973401673) (lf 5973401673)) (node (lf 8255332443) (lf 8707836055084459556872) (lf 8255332443) (lf 8255332443))) (node (node (lf 51131384569883) (lf 1135014320561684532) (lf 51131384569883) (lf 51131384569883)) (node (lf 581699) (lf 9150368772665060474908) (lf 581699) (lf 581699)) (node (lf 138553297944732) (lf 8043744296414825070664) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 120956211920916) (lf 8657969217) (lf 8657969217))) (node (node (lf 88859811120685952352403462) (lf 119857706909780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 98961684070440) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 122610042732556) (lf 8255266891) (lf 8255266891)) (node (lf 3375425) (lf 120957688315946) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 129754720993336) (lf 77978150488493595035746308)) (node (lf 1053944579064422562) (lf 819734300642705424) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551710789) (lf 918839882200645672) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598604) (lf 14966784056) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2885804043) (lf 3408255) (lf 972875381952970802) (lf 2885804043)) (node (lf 134152768102578) (lf 85767141687320) (lf 134152768102578) (lf 134152768102578)) (node (lf 51132995625029) (lf 900818889037381684) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896983) (lf 9002677715489687502856) (lf 7986896983) (lf 7986896983))) (node (node (lf 98966046916740) (lf 107214597963816) (lf 8117477227315245695044) (lf 98966046916740)) (node (lf 138001260044443) (lf 109956397858840) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398278219) (lf 1135009369001164858) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 15838576652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 107214866645050) (lf 270363) (lf 270363)) (node (lf 1026930679425286276) (lf 7379562406379015110684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990887) (lf 1117004865827897420) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 972858889278554132) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3277145) (lf 13154189380) (lf 1089541)) (node (lf 11745419407) (lf 79170072018960) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871749) (lf 112157702848552) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161132323242088) (lf 1004403883919212594) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239495) (lf 13086556184) (lf 8117450199120411656248) (lf 3154239495)) (node (lf 135802102669463) (lf 117653515862040) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 1135006070466052148) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926621122665) (lf 7231889363602151653384) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13745439023113) (lf 136352529055784) (lf 9002920943954426413126) (lf 13745439023113)) (node (lf 4362575925) (lf 138546787237912) (lf 4362575925) (lf 4362575925)) (node (lf 138003407790235) (lf 105560633098304) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 972885277557686284) (lf 1007735) (lf 1007735))) (node (node (lf 1826967) (lf 109964249694280) (lf 1826967) (lf 1826967)) (node (lf 48933166964805) (lf 918820093407363100) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 1117012562409111636) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 8117513229723985657876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3309923) (lf 129756465823826) (lf 4764917767)) (node (lf 92487031301390908245950482) (lf 864770300809052176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5302198289) (lf 138546787516456) (lf 5302198289) (lf 5302198289)) (node (lf 16309182643) (lf 1004418178912763974) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715081) (lf 10939662360) (lf 8707836081472738623544) (lf 10805715081)) (node (lf 35737953558553) (lf 98961684070424) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 900819988549009462) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 7305793433487435923464) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 1135002774548742190) (lf 8707836095766389784658) (lf 10537361547)) (node (lf 1564855) (lf 837755296490520604) (lf 1564855) (lf 1564855)) (node (lf 6241820701) (lf 9298077857433082495048) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 1062970465587003404) (lf 1958111) (lf 1958111))) (node (node (lf 1335331) (lf 13086916686) (lf 1335331) (lf 1335331)) (node (lf 7047028745) (lf 1134992876326748188) (lf 7047028745) (lf 7047028745)) (node (lf 62129454227497) (lf 1004418174752014344) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424565) (lf 118758396592166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 972868784883204134) (lf 79791760533807327459983364)) (node (lf 31339638579221) (lf 1116971880478785552) (lf 31339638579221) (lf 31339638579221)) (node (lf 102158438020456222141603906) (lf 7896026217641687826484) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664576181) (lf 1062972122102333528) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 89620667285532) (lf 1098993765584617532) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 900822184887795736) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882073) (lf 864793388674187322) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 882786895388639244) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 918841538581725238) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 7527082315773431414812) (lf 1630403) (lf 1630403)) (node (lf 761945) (lf 981894677446475848) (lf 761945) (lf 761945)) (node (lf 17249018049) (lf 7231871355800711905300) (lf 17249018049) (lf 17249018049))) (node (node (lf 1035927981531652258) (lf 7516880963) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233316286277107722) (lf 837769590141796392) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726091) (lf 14966489108) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 101167015591986) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 13556596796) (lf 1335429)) (node (lf 4093992973) (lf 79170474541072) (lf 4093992973) (lf 4093992973)) (node (lf 59928551710733) (lf 981890277923356712) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598604) (lf 14966931530) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476885643) (lf 10939383875) (lf 9003001997752602951730) (lf 11476885643)) (node (lf 134152768102548) (lf 85769423388696) (lf 134152768102548) (lf 134152768102548)) (node (lf 46734814781461) (lf 7896125296833490157620) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 101164197019656) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910023) (lf 107215269134376) (lf 8117513256112264724548) (lf 1677910023)) (node (lf 1126004372998013082) (lf 1117002666804314136) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 51133398212635) (lf 900825484228100160) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067180253) (lf 1098976173398310924) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 516111) (lf 1116994973108994106) (lf 516111) (lf 516111)) (node (lf 98530627489893313900199942) (lf 864776897878818844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925315) (lf 7516880974) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 7969876226739257507860) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 120959567364166) (lf 1409392645)) (node (lf 131403384971431) (lf 7379508356586416799760) (lf 131403384971431) (lf 131403384971431)) (node (lf 120960038027460) (lf 119852807864360) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679219) (lf 105015708975160) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 102265520603160) (lf 7969885253729721565240) (lf 9731956871)) (node (lf 135801968320663) (lf 138546786926616) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 1116991671688364084) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621024345) (lf 7748461248061741924360) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 48932092846089) (lf 819750800632234030) (lf 9003002008747719229510) (lf 48932092846089)) (node (lf 8389140541) (lf 136347495596056) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956933029609626) (lf 981890277923520576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 972886377069330444) (lf 2105595) (lf 2105595))) (node (node (lf 1318945) (lf 109962102440008) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 981870486714171420) (lf 7047028807) (lf 7047028807)) (node (lf 134156258156740) (lf 1135043453861691476) (lf 134156258156740) (lf 134156258156740)) (node (lf 3309863) (lf 8117540251321749930004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 129756868477016) (lf 11208302727)) (node (lf 133602945179827) (lf 900799095949033488) (lf 133602945179827) (lf 133602945179827)) (node (lf 630857) (lf 837765193840148526) (lf 630857) (lf 630857)) (node (lf 68727597867061) (lf 1098987168514752575) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 89620666974236) (lf 909834881834975292) (lf 5570207763)) (node (lf 66524279136281) (lf 1135006070465789976) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191327264458147414166) (lf 100063074959414) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284664) (lf 882780300735184904) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111123) (lf 837768497676632116) (lf 990910672257384536) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 85767141785628) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68725718556701) (lf 109958679609416) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 97866467393556) (lf 8658067577) (lf 8658067577))) (node (node (lf 1368227) (lf 10939662414) (lf 1368227) (lf 1368227)) (node (lf 119310502125705) (lf 95665028186152) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500509225) (lf 1826828) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506487) (lf 134151559610406) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605869320014209028) (lf 3506553) (lf 7748515307749944885286) (lf 79791760605869320014209028)) (node (lf 64324987412501) (lf 79172354080784) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953375891) (lf 837768494254080052) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664461493) (lf 666607512983797768) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 1098997064119550012) (lf 29139004497941)) (node (lf 1116998273120780468) (lf 1116994970222805016) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426865689) (lf 9298023806540972556346) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846315707) (lf 11140382732) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 981891933365026870) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115943860034904130) (lf 9297969746852769595420) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585337443753328672) (lf 112155823816780) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3195139) (lf 6789203541226405904404) (lf 3195139) (lf 3195139))) (node (node (lf 31338833174537) (lf 138551552344148) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314768011) (lf 100060793061416) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 1004410478975811604) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 118759201898546) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 852028) (lf 1335431)) (node (lf 164933992415244) (lf 6641530507245635469328) (lf 164933992415244) (lf 164933992415244)) (node (lf 7315628109) (lf 918844280247222312) (lf 7315628109) (lf 7315628109)) (node (lf 7584211023) (lf 1826920) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946296333) (lf 878301992559493136) (lf 945857082320977976) (lf 1946296333)) (node (lf 93694038668630720082395158) (lf 98959536488472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133264076821) (lf 98961684283444) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 111059801817096) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659603) (lf 10939433000) (lf 8117540277710028996676) (lf 5838659603)) (node (lf 35738222026781) (lf 963882476215304216) (lf 35738222026781) (lf 35738222026781)) (node (lf 12765696388745191309338) (lf 918839882334961728) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139104664527069) (lf 990893079265738764) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319055) (lf 107215269249088) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 900805692616146972) (lf 118210990497927) (lf 118210990497927)) (node (lf 1597603) (lf 136347495825486) (lf 1597603) (lf 1597603)) (node (lf 3490073) (lf 9002893894868871446548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 115462277578826) (lf 13221568645)) (node (lf 12886327440) (lf 7896017190651223769104) (lf 12886327440) (lf 12886327440)) (node (lf 5302214727) (lf 117653516222504) (lf 5302214727) (lf 5302214727)) (node (lf 16577896691) (lf 1004421476508172344) (lf 16577896691) (lf 16577896691))) (node (node (lf 783705509597364358) (lf 112161125400600) (lf 7969903268128231079992) (lf 783705509597364358)) (node (lf 9076653869361651826838) (lf 963865983540641816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713690646) (lf 864791189248278582) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 113643749955258445950812216) (lf 8707691939896383438856) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252196339615170568) (lf 107214061289518) (lf 8117540281008563880010) (lf 84628054252196339615170568)) (node (lf 68723570810909) (lf 1135024762163740696) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241869901) (lf 981890279399964736) (lf 6241869901) (lf 6241869901)) (node (lf 2105535) (lf 990902974870536204) (lf 2105535) (lf 2105535))) (node (node (lf 2214797329) (lf 112163272900684) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 981870486714220572) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1826879) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 9003001981259928535060) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 134155183489116) (lf 11208417415)) (node (lf 133603213631667) (lf 918813494055895056) (lf 133603213631667) (lf 133603213631667)) (node (lf 598033) (lf 981880382318870574) (lf 598033) (lf 598033)) (node (lf 112434676557187077582389332) (lf 1004423676739420234) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10403094675) (lf 810737553593761820) (lf 107759119401020) (lf 10403094675)) (node (lf 31339638497305) (lf 918834384642424856) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777753) (lf 100063075008566) (lf 1777753) (lf 1777753)) (node (lf 1153058410180837560) (lf 7748542312855034740744) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 8043618171440365453450) (lf 963877534721294388) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526433) (lf 1116978477548240924) (lf 12953526433) (lf 12953526433)) (node (lf 139103053766813) (lf 981894675970031688) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 108861583835156) (lf 8658034801) (lf 8658034801))) (node (node (lf 30239724216359) (lf 138549404860494) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514207752328) (lf 864790088797028392) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 122608700391436) (lf 1925227) (lf 1925227)) (node (lf 3473723) (lf 108863060230186) (lf 3473723) (lf 3473723)))) (node (node (node (lf 900799099506311300) (lf 3375485) (lf 8707836071577133973542) (lf 900799099506311300)) (node (lf 64325524299797) (lf 1116971880479064080) (lf 64325524299797) (lf 64325524299797)) (node (lf 981902380672499858) (lf 864790089736650804) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1117027414004498612) (lf 990866690986311688) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83418980732527781374738436) (lf 107212853608476) (lf 1099008059235991612) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 105558351282200) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 900822187572265018) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9298289549712696230074) (lf 491532) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230805) (lf 1135007172595253302) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 7084387479601361141788) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876579) (lf 963882476215369804) (lf 876579) (lf 876579)) (node (lf 3285391) (lf 9002812830075578630164) (lf 3285391) (lf 3285391))) (node (node (lf 1333122668064743462) (lf 119857707090010) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8634058123378647646346) (lf 1135007169977434152) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584194667) (lf 1004421474092253204) (lf 7584194667) (lf 7584194667)) (node (lf 3162439) (lf 12348522552) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 118759604551736) (lf 90119)) (node (lf 129205167055019) (lf 138551552344176) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315497035) (lf 1116994970222805032) (lf 7315497035) (lf 7315497035)) (node (lf 110016824881924623630630988) (lf 14966669354) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1138699) (lf 3539325) (lf 8117540263416377835562) (lf 1138699)) (node (lf 134702322573461) (lf 837755296490422296) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972369477) (lf 7527172400960118521908) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 7748299118475156291592) (lf 8121147495) (lf 8121147495))) (node (node (lf 810733704834072708) (lf 107214061027368) (lf 9002902928456405270596) (lf 810733704834072708)) (node (lf 102816351084699) (lf 1116998268757737496) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354006221000) (lf 102262098264122) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672658419804) (lf 14496235532) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120957017759898) (lf 918841538850160698) (lf 120957017759898) (lf 120957017759898)) (node (lf 1026932878649893058) (lf 837755300114546716) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876163) (lf 963882477960216652) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 9002839851673342902292) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3408215) (lf 115461874925636) (lf 1335443)) (node (lf 11745452199) (lf 810727101253877776) (lf 11745452199) (lf 11745452199)) (node (lf 59928551661581) (lf 1135017065582231592) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 1004423674323501094) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 1135014318145765392) (lf 7453367412465659838520) (lf 1171471)) (node (lf 135802102669491) (lf 112155286634520) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995510293) (lf 963869282075836468) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393833) (lf 129751499767816) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642887) (lf 10939662376) (lf 9003002007648207601732) (lf 14429642887)) (node (lf 4094124061) (lf 117653516173336) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 9298077853035035983936) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548161054703836) (lf 120952453562380) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1564827) (lf 1135012670153392192) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 918820091125661724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 1117010363385823316) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 7969903248337021779988) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 118761349382226) (lf 4764803079)) (node (lf 1573008) (lf 837748700763078672) (lf 1573008) (lf 1573008)) (node (lf 647245) (lf 1117010363385823272) (lf 647245) (lf 647245)) (node (lf 16577880243) (lf 1062972120760156228) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 117658683621400) (lf 9002956965054864048184) (lf 1140957193)) (node (lf 31339772813337) (lf 900818886352863256) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 7527172402059630149686) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 990866690986704904) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107144219) (lf 95668451278894) (lf 9003002010946742485066) (lf 6107144219)) (node (lf 516143) (lf 783712100156768284) (lf 516143) (lf 516143)) (node (lf 68725718605853) (lf 918844280784126024) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 118754235842572) (lf 2023663) (lf 2023663))) (node (node (lf 10805813393) (lf 1135019269370642508) (lf 10805813393) (lf 10805813393)) (node (lf 57729259970569) (lf 981870488190664732) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 12818907144) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 101166210285606) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541666164743) (lf 3277173) (lf 828753594928267302) (lf 22541666164743)) (node (lf 8929061901273685835922) (lf 963849490866487312) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 63227623530515) (lf 7379517383576880857140) (lf 63227623530515) (lf 63227623530515)) (node (lf 112434676557187076642734132) (lf 1062972121699680338) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013756563) (lf 878304192388087836) (lf 990902974870536252) (lf 12013756563)) (node (lf 66524816023577) (lf 1116992771199516696) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901719) (lf 7379562422871689527354) (lf 8120901719) (lf 8120901719)) (node (lf 8255266907) (lf 9003001974662858768392) (lf 8255266907) (lf 8255266907))) (node (node (lf 18143888187405) (lf 837769597188259894) (lf 18143888187405) (lf 18143888187405)) (node (lf 614467) (lf 6862999529118679597084) (lf 614467) (lf 614467)) (node (lf 138553297830044) (lf 963880278936961096) (lf 138553297830044) (lf 138553297830044)) (node (lf 1056833) (lf 9932963860) (lf 1056833) (lf 1056833))) (node (node (lf 100617059360903) (lf 119859854393428) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979639883) (lf 981883680853491752) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 122610311200780) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 11409358890) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 134152767569976) (lf 1106053)) (node (lf 1053937981793255562) (lf 864770297587499024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 42336231399437) (lf 105558351282216) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371817700) (lf 1826876) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5033517067) (lf 3441023) (lf 1062947375842558002) (lf 5033517067)) (node (lf 1098979476296319124) (lf 85767544340504) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327672045651) (lf 9298059832039456702516) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 91268592222216) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 102265520603176) (lf 8707773037675025088580) (lf 810733704834072708)) (node (lf 855786745484361882) (lf 109956800512024) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 67626206978131) (lf 9298276008120105762874) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792886373586534460) (lf 16375513100) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270359) (lf 963877535123947578) (lf 270359) (lf 270359)) (node (lf 1026932878448541828) (lf 7527136358968959959068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 9298276018015710412876) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 1098959680723976212) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3359067) (lf 129755526299716) (lf 872488965)) (node (lf 16040452263) (lf 79170474672144) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629963) (lf 1117004865827602472) (lf 130306960629963) (lf 130306960629963)) (node (lf 1990771) (lf 1004411580500721714) (lf 1990771) (lf 1990771))) (node (node (lf 5301723143) (lf 95668450738200) (lf 882806689014251576) (lf 5301723143)) (node (lf 100617327796375) (lf 119852807553048) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 963869283820683316) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 7305676339897124077576) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 31337759285257) (lf 138549404860456) (lf 9002956972751445442630) (lf 31337759285257)) (node (lf 35738221977629) (lf 117653516222488) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029675210) (lf 1116998268757852224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 990899676335603724) (lf 1007727) (lf 1007727))) (node (node (lf 1564815) (lf 963880277192015907) (lf 1564815) (lf 1564815)) (node (lf 57729259987013) (lf 9298077833243826683932) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1135026961187029076) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 945837292588253204) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 134154512400466) (lf 4765048839)) (node (lf 92487031319405306755432466) (lf 9150449830861283524624) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 925775) (lf 1135043453861691432) (lf 925775) (lf 925775)) (node (lf 9224480056519836713138) (lf 1004421477447696454) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87970662170760) (lf 13087146008) (lf 9002983986652628320312) (lf 87970662170760)) (node (lf 66524816023607) (lf 963869282075574296) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164759) (lf 9150485880549023481910) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641107641) (lf 7748515291257270468616) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550643867) (lf 1135014320159031342) (lf 9002984000946279481426) (lf 12550643867)) (node (lf 1564847) (lf 864776894657396764) (lf 1564847) (lf 1564847)) (node (lf 8389369933) (lf 109956800561224) (lf 8389369933) (lf 8389369933)) (node (lf 1958079) (lf 129749620686860) (lf 1958079) (lf 1958079))) (node (node (lf 319523) (lf 117660831105102) (lf 319523) (lf 319523)) (node (lf 57730333745161) (lf 9298275991627431346204) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 1004423672310235144) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 120957419880486) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 990883183661121574) (lf 79791760605864921497911300)) (node (lf 64325255864371) (lf 1134986279256702992) (lf 64325255864371) (lf 64325255864371)) (node (lf 102158438002440724053245970) (lf 9150404814656219037748) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 1099000919121363032) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 107212853329948) (lf 990910671452045372) (lf 1220629)) (node (lf 136902151184567) (lf 102260219002904) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973385289) (lf 8043645209526441345082) (lf 5973385289) (lf 5973385289)) (node (lf 16980599003) (lf 945837291111350284) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 107214598160438) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 810733700471226396) (lf 1663171) (lf 1663171)) (node (lf 1056861) (lf 9298140907827865796680) (lf 1056861) (lf 1056861)) (node (lf 141304157634752) (lf 7748380189865518874644) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1035923583015338118) (lf 13087146068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 864791188308672552) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726059) (lf 1004393986301149204) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 11945869362) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 14093533244) (lf 1597573)) (node (lf 7315365931) (lf 963849490866044944) (lf 7315365931) (lf 7315365931)) (node (lf 6241755205) (lf 105560632983592) (lf 6241755205) (lf 6241755205)) (node (lf 138554371768524) (lf 14966997074) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13624369291) (lf 107212047581200) (lf 882806686598266936) (lf 13624369291)) (node (lf 1499191) (lf 1116978477548142616) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 8043699249423435006004) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 9127297032) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 109964249595944) (lf 945863680867319876) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 1135017065582231576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072694859) (lf 900825486107148352) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719085) (lf 882806686598234124) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551816850932691550222) (lf 1135009371618508858) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 98531217785703672605851654) (lf 9150449837458353291292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 136347495596110) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 8117450179329202356244) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3244381) (lf 13288407110) (lf 4630618117)) (node (lf 131403384971407) (lf 7527082309176361648144) (lf 131403384971407) (lf 131403384971407)) (node (lf 129756131049668) (lf 7516831784) (lf 129756131049668) (lf 129756131049668)) (node (lf 7986896947) (lf 1004410481391730744) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745239183) (lf 107214866432024) (lf 8117459206319666413624) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 810743593928343576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713788998) (lf 837769591886659638) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66527500640313) (lf 7969822176946659196936) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84626873552489231146975240) (lf 878301994572759086) (lf 7969939306820854759498) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 138546787287064) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956382669815962) (lf 105560633147456) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 1062958370958917644) (lf 2105591) (lf 2105591))) (node (node (lf 2214830105) (lf 109964249923656) (lf 2214830105) (lf 2214830105)) (node (lf 4899528713) (lf 85769423798300) (lf 4899528713) (lf 4899528713)) (node (lf 7986815079) (lf 1117010363386036310) (lf 7986815079) (lf 7986815079)) (node (lf 3424553) (lf 8707836061681529323540) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 134154915053656) (lf 13355786375)) (node (lf 102816485367955) (lf 8043681215233716191248) (lf 102816485367955) (lf 102816485367955)) (node (lf 925773) (lf 7527172397661583638574) (lf 925773) (lf 925773)) (node (lf 66528306045013) (lf 1099000917913403462) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570256915) (lf 107212853018652) (lf 945863679390810172) (lf 5570256915)) (node (lf 35737953542185) (lf 837769590141796376) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571222) (lf 1116992771199713334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 9002893888271801679880) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550627467) (lf 900827139937992756) (lf 9003002018643323879512) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 85767544438812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 105181121517887267174711324) (lf 1117002666804363336) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8658067569) (lf 101165002326036) (lf 8658067569) (lf 8658067569))) (node (node (lf 1400995) (lf 13087146062) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 1116988373152940072) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 105015708942348) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522871) (lf 101166478721066) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110510650499207) (lf 3539321) (lf 9002893904764476096550) (lf 110510650499207)) (node (lf 33538930286613) (lf 1116971880478834704) (lf 33538930286613) (lf 33538930286613)) (node (lf 133605092909203) (lf 9297996781644673400884) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 9126903816) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46731190542357) (lf 981874339434151964) (lf 120953259130940) (lf 46731190542357)) (node (lf 136351858475188) (lf 1135009369000722456) (lf 136351858475188) (lf 136351858475188)) (node (lf 8120901705) (lf 7527172404258653405242) (lf 8120901705) (lf 8120901705)) (node (lf 16846250203) (lf 11408850956) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 100066497790006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926090784102505085681668) (lf 7379517370382741323804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 981896874993238092) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 801722101559345172) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999399) (lf 981902379597906006) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173263995074) (lf 100061195714600) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16846250155) (lf 1004411578487455764) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 11946229810) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3293523) (lf 15838576700) (lf 1597575)) (node (lf 1433647) (lf 702640711941718032) (lf 1433647) (lf 1433647)) (node (lf 6241755149) (lf 109956397858856) (lf 6241755149) (lf 6241755149)) (node (lf 7584210991) (lf 15838576703) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167521805) (lf 837759150552727568) (lf 990893079265771576) (lf 5167521805)) (node (lf 93696104730989123407855638) (lf 100059182333976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 981883680853704756) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 115457848393736) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 13086916648) (lf 972885278631592004) (lf 5838921751)) (node (lf 68723839311931) (lf 981896874993221656) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733439179) (lf 918839882737614912) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 101162049536012) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564833) (lf 107215269298240) (lf 1564833) (lf 1564833)) (node (lf 1035945575462789314) (lf 900805693018800156) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 138546787516494) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522841) (lf 7748524305053594992660) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 118760812511306) (lf 13221666949)) (node (lf 1573038) (lf 810727105280507920) (lf 1573038) (lf 1573038)) (node (lf 7449731147) (lf 119852807913512) (lf 7449731147) (lf 7449731147)) (node (lf 16846332147) (lf 122609640030268) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 112163272884248) (lf 8707773031077955321912) (lf 1187857)) (node (lf 9076653868811560468630) (lf 95665028186136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 864791189650931766) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643491687329514818043960) (lf 9002839845076273135624) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252200188107210760) (lf 95668451049518) (lf 972888577166475338) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 1135026961187029016) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 1116998268758130752) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 1062960569982205964) (lf 2056439) (lf 2056439))) (node (node (lf 4362346521) (lf 112163272949836) (lf 4362346521) (lf 4362346521)) (node (lf 5973286981) (lf 85769423847452) (lf 5973286981) (lf 5973286981)) (node (lf 16040911047) (lf 122609103093823) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 1062930883168501780) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 15838576744) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 918813494458548240) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 925713) (lf 95665028497454) (lf 925713) (lf 925713)) (node (lf 112434676557187077582389300) (lf 1098989367538040895) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013707411) (lf 878300893853155356) (lf 1098986069003108412) (lf 12013707411)) (node (lf 66524279119913) (lf 100060793061400) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973401685) (lf 963870383332311094) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 8117513223126915891208) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 981891933230809140) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 1134992876326158364) (lf 17248559289) (lf 17248559289)) (node (lf 139103053652125) (lf 109958679658568) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056889) (lf 111060607123476) (lf 1056889) (lf 1056889))) (node (node (lf 30239321546759) (lf 138551552344142) (lf 30239321546759) (lf 30239321546759)) (node (lf 972888033719779464) (lf 900818886352863272) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742795) (lf 122608834625548) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 111062083518506) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900799099506311300) (lf 3391869) (lf 828755793951522858) (lf 900799099506311300)) (node (lf 11363464596172608782356) (lf 1134986279256981520) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1089988771729391762) (lf 864790090139303988) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135041812513980596) (lf 1062924286097981448) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 83418980840614172431630340) (lf 1116982328255512604) (lf 7748524331441874059332) (lf 83418980840614172431630340)) (node (lf 33539064487979) (lf 105558753935384) (lf 33539064487979) (lf 33539064487979)) (node (lf 136903762043081) (lf 9298059835337991585850) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072701) (lf 13153894412) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682645) (lf 1135014320695902262) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840344261) (lf 7379535384781250838556) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 981896874993287244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 828743699323617300) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 119859854573658) (lf 1400875) (lf 1400875)) (node (lf 1053962173196812426) (lf 864793387331960872) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584194661) (lf 1004423673115541524) (lf 7584194661) (lf 7584194661)) (node (lf 3211591) (lf 107764488110136) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p35184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef622b87bca38b1d9c279854d01ee48f48e29254a0eb41d424484a3093e3e4a92bc31d24ad41d683a849709263e5283acfab0956444a7b7c6ef0aba1c8a23fc37108fd3db67b68f6f095641d27b6c49709263db292cc33324af1534915525583720c74929c14502e9494624b9114a22f12ac24b9116a49f056405981b2904f1d7c9238465105e20c444588811076209c8ed818f097549363af84f10a9a48f40dd8847249705d43d4c7f10f5149260ba821b02e548ae0e2922aa48f0524374924588ca146a921c6f1062149061038310a407480c8138f5b092240aa1c6c03d07191ae63af91db0d7248fe41f887190e621c291ec1bb0a9a15d291dd23b247a2a8c1678a9ea47b0b9c16a8beea4770ba416982e515b148e691c88ad05ce245291cc2e905ca22e273dc8d7122a39ec4884c038372300c73dc31d245539d673d923902de05c473a52399d1205ac73e4e7b9d0639ec0b68ec6a46f015491ac03b00f548ce113820ca4632a5c1938af4a44b3e74891848b223548367de9127092a454283cc363007203fc8f1837a88ff193423f4cc3998648925c4d20d172e0c6c5c450778ad61a741cd84d89ee33dc483c849520ed43b67c790ed092a437a23fc0eb08fd48be583831b15e948b6583831d15e924b649689a505c62342915c7670aea46ec340522986de17e42cf52278b1e007c0f8431386960c4a1c7c42b071d330e66182e3059a2fea661cc1905a2330a912cae715660b2c583522381c21202910c017003e01ea90fd20f2425487601d81092437006c03d52198916125470c83d71c21485e2b58502a42b099c015820502ae0c52909c05503e148462b4856b08f5483e2e285c10ea109360e9824ca41b0c9c1998cf2a4170dc4070847ea41312347c581711ddd481e90381711dde3bb424283d71de1481e7c48f8b07ae12147c652058de20c4a901d2031ec212347b25203894e125482452018ed60d828ffc37108fd47f62dc80470bb601c48fdc8550f1320e43c4491b9236230c171899ca3f300ec04051f7857a04940405107a20e10f488851f5815208928f9c1c70abe47ba18ac34b062947c61a586f1062947be0a78186a3db17e404c8210a3d71d5432a870a83cb073c02281e4a2f7169c2ed4c838c4e18942cf44fd896213f21bbc36306ed0ec61d8911f077a44021d8c3c7076244ca208cc8308223cbc2068f4c8823320c208840b1e6110462088c839e7e3cf42118f2898df107c20d840922192b4e8bd8ad3190631941738c6e99070b3416a8c8295a745ec5698ac1059e2b128f4c73f0e6a1b6a8f3c413081e44928f2c34b0c7e190c18847f990721fe23cac8390f29478e3fd87978fc61e5a773cedf1dce124c76951e18b06161437e517f8b8e45fa8efc0fb02e947763a287410e7e07a415f81ab0471476e2788574a3b31dac39243598eb20d040e2833506b1475e3ad8356a3ab470c3b48750a3a70db42b583a6a3a304c425180fe8f8b21e43e251cf81d6120a14fc345053d1b7636e87f4a39b137c2748b1aa36f0d048db51cb80660de28e4c36d00b60e9a0f7c1d500c208bc0f751c789be13a459b4a5d8ad6185c015814b03651ef622f844f14b906be44587bc833f067c0d780cea38b20f43d1c8810f45470e37686eb0b3d47062f88628a37f07540f7517f83aa45fa8dec6ef0aba1c928ddc7ed1087211442151b9868a0b2c8dbc1c506b546d63748149060546ce32680eb04c5062e31e859f0d2619f20c4c1890332062a65dc2e305a232ea8d8c5bd009e0e623c2c0950b22163c2c5821302a600aa36ec87b0f091b6636e87370db146be412888b0f3146b63b987f2a3571c0425486648e071c0c332477d8efa219c33251a98d4204a415d51a78782432a404c80910f21fca8d2c019002201fa8d1c49701aa04028d0c6a10252135a8cfc1bb032e15d43d5888b107546763ce884510e904462f7859f004a0842085c345022e1a2c15086c10f9e222c43740858222004c0854083810a003c041519986de46628cdd197020d46662fc809907f5465e06e80db036546562d8905ea3271344351484f8bb61ec642787b08e53085c7f2438986d60e22393c7270e6a1ca28bac1d9050e45d2402c839100946461138240a31721e440447fd86d60e3a3b9c7730ff90016002800304e6462a427c879109d203e1b5880ea31f1ffc405481d8efa20728c6c5b9072d2146218838e8eef1ddc428518b85fe18d412747c78efa1f1a3ffc7770ffd46261b5838c8f6721ec3d9480f8b660e3a3bfc77f101d461e43c87b0a30b16ec2ed46178246049c01546138c2e160c3095183824a048401551818dde0544299517f80c207c20cac19503261b8c182870d22fb1f64445887c8d030d041ac467b8d02161433d517ba2f645f417082c915b145f68bd8cc3058e2c1a8bdc2db05860b64573517989e613c426f8b3a99df0cb48bb83210a7633ba8bbc32119d945d606f864304c545ce0cd81a3030d362659184e91b1145c68b890bf084e429a8b8c415081e42c28b7c5a50d6219728b6c73d0e7605f40bf81b2a2d706740d28186a2cf129424690c6a2cb0f2486e5163a2c645948b39020a2c7458c13c826b1ff545a639e8735029e0c4a8b3c26f1fdd45967fe9163a01e09cc7f6516188be29428afc48709323eb28aed15d22be00bc775515f9d02457601880351ced) (ReplayFast.packedGroup 6 0x714100831b0dd2052491983050fb71f6c3f352ff8bde083a97ec1c524654bee0a79204a3bf051c2a291dea5f34b9c0ad888706294bde08f868f032e1f5414f52f5808a078a979c6e10e194bb62a581c125d94bc606f825ea5df04a426c52ed89e64bae2ba92070e151f5e3eb8732a4f3080493c52e986e20dbc29852e787e2056429a52e58cb603ec7de52e382aa06ca970c79b0f554b7e3c787faa5bb1ddc3fa52db831245ac0c392db019d32d6279925a994732d42278ca2a5b700ec03b92bca5b3465c08652d7807647dc01552d5a1ea3e3425590d8a5a747dc03d52d1a40e15d2967c03d07114b363cd87e906b54ac60dd84f301ee4ac491e52cba2fe0f82964c03b02194b1e2c185930cf9221e107820b0bf2221a962c6ed04214b0e418883ca5831a040bb92bf8f4e1fb294fc145253d4af60a5814d00554a7e195929ea577045c09f52b982a2061a7b7cf6f030a4ade320920aa56b06cc1578238a567053c8f852b1a4e20502957c5b30cf94ab639b873f0e494aae34c87508c8f191c3a842238c46088a954c1c923dd4a9e3bf87aca5070cdc94152a58e8e08e2951c74106294a860a2929f8dc60c1294ed1b306254a6e2f7820ca5331a0494bc70d252b219c3f3529384020c12948c357243e04fa947d18305794a3637d8536a5171a3c08f84bc87cb0f9421c488782b614d23d4c7a9110d14760a4851ca51301548df52878b620e1a942c119027d4a0e3ad8680a503054429a527f834a033a93ec1470a8e49ee370851c8327216c0d787d90326088a93cc6e30e1a065443e9277835e088a936c15b0df614d2927c74709b1490609c879f106948ee0dc92398eca1a02919c7670d01218e3f78862a44b03bc0c1521f8f3a1fb20c9c193060948560a386e12489089631182248a371b8428d488990ce2222904c5750e1a481e433883ca39704648e551fd909220ea8fbc05100a606ca8fac1971099479e2d6926ca3b71d648ebc5530ae91f863f08846a3a303ac3268264a3971e6c09f51b98e1616a43864cc39986481a8d5c1d92429209e34488268d7313c435c518d869a47da661c4a7241124b61de91fc9127075490f4891a0ea4892447c03123a122363af91da82170b54085411183ae0442445c5a9235522062b4924e90ff0d3c920487b882a479a43cd239125921ce0ea9232871f0dbc1c7486d868e47d2430d23b198521161a091d690730d8c8e5483386ca46323f8c76723710d6e1a0835a84470d1c111439386ca0e4a1ccc36507310a861a282a083c7073c0f141e1839e0782112c34704490fae1b383ea853b0d1414e4221868e0882127c1d3049d0d5e1a0835686ab0d041aa435386820d4a1bcc36306f10dd61b1837486fb0d8c1be446f86d211ba1cac36507290e5e1b2839688db0da423647ef8fe21fba3f0c7f10fc11f5e3f887d68f731fc43dc479f8fe21e7a0cbc845032d1e9e42287a69027211440947e3908a20ca3cec8450f3900363f1800c8f1f1f8c3c7478b8fc61e2a3e5c7e30f95207e41c881e90bf218442f47c190c21f02411c87310451f3643987cc905321cc4144867910221fa418c88110611f6e44087da8f7722043dd4849911621223c0c88b0f0120be445882e904b222c41247d991161f623e7c88b0f9d216642c8866905b2164416483790da20da40bc86d102d2036436880c8f1b21b43c6481590f620523d7c8790f5d1dc643c8770903321e440c473391261cca444c88d0e65213644887329097223c399484991121cca2bfc84b0afd1ebe424857e8f5b21342bf41978f5e065a3d5c7ad032d1e063d58196801b1e04006477b8ef600323bcc77900191dd63ba800c8ee31dc40065269807e1ff2181c34306050c161a1830487d30d9c1f443ed86ce0fb2238c36908e1457e250915ea4c7075c934485186d6214292dc1c524b5490e1a59242871b0dac1c6520186924802909c1d5242548a60eb9228a40b0d2c902522386e2488a8dbc767236d473e32691cea36b0d0c8da51b186ca46c28c0c55d230108e61a782388417075c105420f83ae083a106c1d704190e2e1b5838a8a5f15a4297438786d60e1a1ffc36f07fd0fe61b783f887ef0dbc1fb42b9869a0ae215ec34d05790afe1a682be88f70dc423d431786960c5a188c34b06210c3e1a5830e83e307540f841ed83aa07b20f9c1d503e508460eb821084bf076412f426383b2098a241c371090511f61b8847c83d707540f543a586da0e9226dc56b09b513662b584d889af15ac26b42b7869a0ada15dc34d0575099e0ec826684c30764130426583b20992109c1d704250e9e1b683a687470db41d1439f86da0e7a1d0c36d07410fee1b783fa87fb0dbc1fe448186e21202269c56b09a513562b584d486c30d241b045378ad214da299c5690a6514c62b485308a6b15a429a522786da498a908c371242147b60eb91ec8b3b167491351a18ad646828d9c1d9236546a61a691a8a4eb00fc4075273827649c641f879b90e61e6a0f7c5c703dd49be29181b28f6f21cc3db482b908a20aa3e8c8730fa13a2e0a781809cff3a2c0b58e7ea4db198c935c37b0ff221a27b8c0d320f13db67b68f70a4d308a4048820ea4cf1e5443448518b622142932c05500c20f7a931c0610b8e0e9a930c1d90de21bac133525f817602e4015437b86c60dea92ec58f003e46fa92dc7670ae9)) (q (ReplayFast.packedGroup 6 0x4f2e3678502a7930dc48e753c78d4a485a9d5c569274717b41fb537b80ae0e82387c7590e1d4cbe5e193258a7e2ef294cc6fb02b60c5293fc33706562baa8d1c75b0dc24a6231cc6390dc6093a74ec54b0ca6223491f86bc9c3f4cc46e2d32f17392a4e9928a9296374c6c8ff4821833249fa3c9c5a526f516a60458413275504b62bd8470818700f40618ea88193164c10840c38192030c200803d005a18cc24b812d085a10c406a8e9d1d46022c0b6850d08e2208440d878f101a029422883e8825b00f4753803d005a16a409680c88e074d0c1ff40c38186032228cc46f00120e621c1c4630a722c6a064c03d007e3a02061c03d007e00b400880d50e060e0c31984971b8a468c74e808b27463a5c13e8e1f0f221e4c40c878d08de11c428c84091926029414a8293042a030c06482c104923a4497b85ef0422094466853a3807a05ac74b51a3892e18cc06a85ed07fa142c23888210f2e3a5c70fc27d02d6468a6a3c6ef0a5d2c6e297850d082635fa447c50d1afd222e2f78610910b089c97f486b8bda0fea3e4c4fb16351c0e01e802d07063a9475385a502590e16107858b237d0e0e01e8ea8809300f401f85b30b620e141c180490e061f2424b8f0e8f931c0c24b8795a0c6086c81047039dd63da410d8f58849b15840a88566832b054429b41678a121a542804049911601247408eeb27923da20b0c08b0bbe4f1a024c5a1005a004400793cb00923a9c73b812d8e063a5a024c5a110d64f342c185a10b024f2402440ff8b720ef40238396809318cc06a83691c3e3fe413a8795049a093c3e488690cca4dec33187550dc61a943538d4710421e5c8d180ff02d6059c0b0816d025a1c3444188850fa2065c0ca80490d620a823e4c63301aa201440f846f08e212bc28583a507fa40e482187c58b720ef49d147958c6603543e487c50f2a207c432888f0cc61a946a353cd8b024f340fd81f9279240349ec8fd28e0709f4381816b10d21e548d14d478c6603542378471095e142c1d283fd0a0a415481f9033082a0ef46a3486ba7a23c349eb886aa7b30a8c0f8486b90d61c0c77e53d79e1a18cc9e880d50f2e223c7838efd0e06219440c846f095e14029eac6f10e414f4e2dd92f4a7a309f477e53cba7963c3a9e7c5b9077a176a9e6c3cd18414f2e8318ea9279310841e68d46a78f10541f5488b9ece4184016800f20be16842c08f0b111609f480e488b9d4a18cc06a93c708de208440c879710ca468c332888b02be1bfc2b39058a78f12bc1d2903708420edc6a353c58cea1c829e1c09701320c52993c6a1264d4f061cf83a700ae0f8a960c1b925814efe06c863b08e14ef638e93bb8b5e19fa9dcc13100e14ede367867aa76b1fbc43b408d8ec21af443b87ef06b501260e7808d009200329d9c0e102114ec62c193af8b2619da9d6c32b19d91c0e24b86330e054eae28683eca7530f041bc53a3808e4e8a9d3c5b90c560ed42ec53a580de47ec2ec53a3887a0e5a9d0c13301fd380e7019353033e08f28c7d18f07d54e7e32091fea73b164c109539b80660dec36e806ea7331df4401539783f600cc3fd87f50f161ddc03882d522f54e562c58614a72716042c58610a723037c133519da33a04ea9c7c5af0e3a19da9abd35717b13dc62558f708cf3164c33c538d801e006c086538b86960d341a781eb0036099c2c681eca63b0d2c1a785f90132084a6c4cd89263a2c729c4c34d069221829c3c5e707d5362625784e71b11207640e8802a70b02c40cb4a0f8ffe1dd2506ca0d059e283a9c1c5c700c207ca9c0c3d3071908f61a7834904794dfe3528508a6fb015c1d24d09863a0cdc684537b8d5e128c33153798c8219da9bbc0eb0c9a099a306c5ed0c190e2e01e838aa6eb34fc16a8cc0a6e70d2c1a7929aa4cf03fc9338662a6e3190c1304c77863a31da9b7cb6916ce0c7c5ba536d8b6210c41c3536b877a16e40238398a6d316cc1c65367897e482a9b2c63b01b211ba9b1c03b26c30384086535f8b664d761eb838ca6b718d433153598c82488a9abd35705960b445625357953a0b345ee5355869a0d241795353869a0d3c9a8c05503d54ce62769338a69f0d0c371884894a74d3c22f844f14a54d3e52c84511aa94d3623b84da8c8f192c323534b8dc61c329a4c1c7030d4d1e022803300e21b741bb5345897a0e441ee534382b61bec29952eb8eb24baa9a0c0b3016a00aa99fc1450dc60c0a99ec69f057d4cee347811f05414a8619f8201254105de2a98176a673046434484baa66f09243288292a66b154c6225333a30600ac12982baa6134c2422d844f1aad4cc622d844b176d4cbe2278ba2a65b0b5408b868b05414c562e8810a9ad34c5459a84ef16292cee59d8d68a65705bc0b88ef0967713e459d53298c021c3a993c12909b54c9629f8a98a647070409f4d69a64635a427d8b10a647139c2748b14967713dc2728b3aa6431a2435e531f829606028a2c41110f644342139144a63b13ec6c4531b81d203940d95319a2823d242079120a62f061c8f7814d0421358627c84f31ac14c5627b84f1161d4c4e01d8108a6230d2c0a781b2a61f053c18a530d82a20fbc29a530b8a9613cc91553099ae2112c6ce53078ec61804370853f0e1929b65368a7d08a23672536c45f089e29b2982c12b03654c0e13492f122c54c0601f810ca467) (q (ReplayFast.packedGroup 6 0x393206bc5691cde398c2478dce8157386c287800b1c2a4f649e380aa8183031c52b40ab8ad615a40558e6f1cd212146d140ab9c3a1abc731848f14e1002e70d8e110016385470e85a727b2385c2128037091a16a4404837c8017386c2878a311c22109401b8e1d0b4e0d8c9ec84dd0ad215ec0058dc11cb239a404584a506fa1fcc3fd87f70f1e21640558dcd27ca39341d780c10096013421a843d1aee2c6428a853f0ae21e048b78799027d03069ec93e51c9a1dcc72c808b1cd215f42bd85790ee20e6441980d1023a0f9c41240aba7b2031c21284a5006e169c1be87fb0f1e02940b88e3e801715ec2bc8e1b0a1e384421280371c3a169c2b5848d06fa1fcc40c8b1f1b7e39842358dcb078e02ac9df846d08e2002c00480d701821114712922709650316212803702d2031405244b3836206840638435019e0f745284445878e1fcc8c38425006e07e49e981e128164e5c05892f6818315a4a0c40ab878e36fc21280370b4e12341be87f50eee1fcc8c387730af215ac3738511015603fc72592271c4a01140fc93d303c24d1c2ed939b0bb21a2c30f81170d5a030406291f481570f1c6df86210a221b9c21280370b4e12341be87f710b21fec3c787f310321dcc2bd853f0cba1a9c356884d102602ac222879f096a1462055c0ab268911ae2878b1f1cc236fc70d8a311c22109401b8e1d0b4e12341be87f710b21fcc40c87730afa15ec2bc83631c821b9c28893e51c960ebca1086210a3211ac25984b5015e14fc32e86ad109a1e7e2b881968e671e7c39945198af615e428c5345884a00dc2a09344a8434f9472580651b7e13741c98397096a012c21a8b190ae24b869708138a7cb15ac9f24e41884a00dc2d3848d06fa1fdc42c87fb0f1e1fcc40c8569277e11c4718800b01a23904a0cc4351aed390601d94210d6238e41419418963f143c7208e22904b022c26e856900ca00eca1086a70d6210d458f813d087a1e6441284bca843198c1349419820e057c9a2c451014939062bd8e1b146238442468425006e38742d3837d0fe62064286847101a2462c04583e90fee21640d081a9268a00eca0c866304d23902a0cc56b0d4a141c1ea843d1c254d1670d8e11091a38742868569268a37241e38d5ca68b386c5188e11091a109401b8e1d0b4e0df43f988190a1a462c04583e90fea1ddc2bc83a9268a505e22785d6a68b137470e86ad0d4e15ec6de85e30bca2134415850d08da11c408e9344a81705a40629421014939060c381069463386c2878e1d0e761d243698a311c82392472286af0936397428693d91c8539762b48dac94631d24287873b0da6386c70e8e2314621abc70c4e518076389e02a80809b4714342738da2946328c47308e6f09324f642b48e691b9f14346d64a318e861cec2b484a51b5a14fc3918db49447037c132478d8ad60ea4283450fa856143c70d878d27ae1d0c21a8a231c2e12341c14a2388264f5c3a181a1035215a4721850d070615340c38baa8f1b4f5c72c8e5d1c8210942468435034206a42b48d7f0a82061c5d4450f8b6600fc8c483a927ae38742878a23281639ac732878d1cd638740d8856b034213cc26f94171ca2489ca048e27019e373c0fc80c71461505e2b5843d164d1e3604583670ad61e34a0b8e508f1b06c42b581a10ad2489ca048e27019e373c0e7804503f21e3401780c700de29cc3c1846b0ee1502e9eb940b0ada398aa05ca71090a3862538c50d036206842b48d930ada10f42288e4f281629ca511ce5b0ada3972287c5b3007e46249eb81b10ad606849af83d1019e50646df8e591cba372c7258a23018e1444287853b14ca29c42b785710882110c25984b523e950660d881a126be033c2d9803f23120f449eb942d1cca373ca0c8e50a85b06c40d0935f019e16cc01f918907a24f5c511850d1b9a3934063843d0a762992511c1b103424d7c0678569144602742a68a72944706c40d0935f019e06a42b48a23030e11445da4a23834206a42b48187144550ae9eb81b1034206a42b48dff1bf2060c6fd850d28562ef424684851bea37f49af8dc3019e031c511542b9bfe05c46f954298a1a4efaa13c64301be0a1c1325425885e4eaaa11c44f1acd50863c3806ea83b12c421e941c9b4f13ec2b584e91b4d507e0d081a90ad249d49e8541d8ad6506e2798d90a833031c21e8a6714c9505e258843d1b212fde60882cd17ed16f602785bd072d505631d846ea82715ac1eb85008ef31de4a08c80d02c1299e2b5856914ce1194534540fa4e615d2a06c05723a5502e06794098ad650223bec77d0fed4e562c09394a813015c1e983a0a80f031c21e8a68a80b10c4934c5b124d1500e207837ca80315a45e185411b5d4ffe2b493fd813217e41ff53fb8c8609929fcc42b27e54fde0638a20a7eb031c21e8a12a7e715a41fc83f70022160c3fe53f1888e113c59053ef9632115c59453ed964a113c59940af815602bc3b84b318ad22cc29e4c56b0ad24f229f5c42506f92cfe06f810c95272a4c2a08553167d2cc65988541151d4fa6321867ea7cf06840d48186844702c411153e587aa4dea9efc56b27be2c9a9f1d1e301f91e362b58d9108a229c23c3c78d0f0d4f863b28354a7bf113c59c53dda52a1c2a429c85910a54f6e2f7860ea7b315ac2b493cca7af190490853d18302158a9e6c0e108f9) (ReplayFast.packedGroup 6 0x4340c14a31838e02d40d94a2f9462295c51783b51da9295e52b8a31878628c252bca2f1d9928c61e683b7220928be1e083ab1db526be14181849193191c13248c7837e04ea41bc1d506da171c8e1481b8a8215d22abc8c71192167a205c40b0a1a50a42ab883710352156279854d1f6920b6416885518fe03d457f485581f603dc562482d95122da407c8b928f131e242a08b95089e2e423c4cd2b089e34f2372c6430ced1ad63b486d28d5315a4971451383920d8227ec48b094612843c48e4888df2ecc2278bc4875f06ec0ba4393880e10f46bc40fd84ea3822057c6e7034206a41d780af01fa379400580ef07060e4c0c1800b1cd605b41cccbb1089e2efa1c9d3f9283e10c472d83931cd903f605793d70dce15b407e8de31cca002c9fc941f08620e0c72c8e67072710f43158d9481fb15b437380af096203f4077800b1bce4fe46f0941d27bd03f637384b10ad612cc1c18d91089e3692069c62b087a12c46cd40af8afa1ad41d786e70a260e4442a8a2f07b2034c9e480af01aa385a057d3c90706169c01c837b0fee20b43fd87970fe61b9c40c877306ca035c2b585691b7a385c25884fd07260e646b289af08de1aa4057804d0dca03f2069c6e7075e28bc35a83830a26169c01c837b0fe6206470480d327ae385c258941490ab2154517c3af1c3121561c183af0dce144c1c883d90ad613a46ad46b58d6a1e269eb8e428d6b1e2437383af1c8a12c41c185130ad6356c373839107b10ebe35a83af1c211e260058ddc8d6b295c3738a31077a011c2be838300621ad42d193a70c5621546ca878908a201ba35ac57d14624d7c52b838301de1b9c0d881a10352033c534843d145e4fe49f98183085a37a435a8e70945f28bc6f04a6994ca031c6ea4a679866113c6204a2f818e28ba52bc3af14ae299c005857b1bb1299e1d78383034206a40778181036238447078dd526be05ac6e480cf27ed295e0fd8e1114634d7c6e443af94ae204c2be86e7075e169c1c1803901aa0dec3fd87971c1e375413b8a3094af15ec7064a3182d60402447c44f16a920962c9860e8f3f38241388e0e8b5336542288a74825b143409685a88d6b05b49fb40fd877203f427e86b5028e06ec0cb8441109902ae21880aa87070e0c3cf8e110956388a3cfc79f10274f5c70b479f870612547084383870616142d992111c46125c70b438387064d741c692191c32385c25193d71c450e0e37381b10ad606842b4879f27f20e0c23e801310a2033c6e48dd51c2a1dd471043839b924fe40d881a11baa38541c18e168f3f1e7c70d84911c2d1e7e9eb8e1b0952388a3c6c49d0922398a3bac0c7087a18ac5354383819e0e0a399c3d108d51c1655684df15551b9e709856b244e3812356cda716691a9e06a848b274118862258c368bcb0c4c10845e385062cfa2ded1870f05035e2b580d68afb002c6ea457b8d9e485a28cc78b100d1456246840b111d144e1dc83af1c8914463b991b08a1f04ec25bd21f06ad12ce6e9800b80164ffc2598e06896b008400881088967085470744718ada3862236d2dd22f51116134808488270364127440f887a16f21f6d4091c250f9e01d921b02190df61e3883883c716ec02281f903c103062d393a88017002c0608e2082d30f1c9cb40c18436383a005cded001650140b4837d27b2385c70e940503c6383c10a8e0707ce030471187f7092618cc42c83ed0cc60cec32e43ed8d4a1abc90b8e1887cf17bc38e85af0c1d0df6a028e1083c7169c7084169806e384208dc5ef0421030608d80c11cb2124c73040c19c3a1cec2b58749081e03041bc86d30752140208dc41b06f9035e2dd85b91c0a489c70940c1881e035c1bc878d0181035e20783c506f103160e2876706b646ec92d40c19c8a396c7378e630926500a055c1a1035215a49e8400b9c3a15ac0d081a90a1e002c6ff8df91b76060c70083670116104c2d280ab1bea00dc25293eb0fe61fec3fa918723161e2c3c78777018213740b480d707da15f42f185e507ce37dc91393e51bde370c02283c7018a07e43b8917b00e2078c08d86a70d621ab4399813a87cf38046ff8df5094a169401b93eb0fe6462c209808b034206a40c184dd01ae10f41f440d782d212942d2803727d61fdc42c87f30ee60d9c6dd856b0ad214342898dfb06e2473c6f881d30c6a035c35386ad0f5e178c1f3884d1056111425b84bb075e01341cb44458ad615045d941698ad616ec2dc8def244e37da06bc6350cba1c146f940c19c0237fc6fa84a51c3a1cec3a485691bfa1b4c35780c11b5902ae7008e1d0e761d240558dfd0da61abc24d8e5d018315045e040ab815637ec28681b1034215a406b81691bee50246e180cf079a03020b4c569076a10f46a940d7836206842b483d107ae37dc6e180cf280d02ae1b5808b06ce15ac2b491cf1be2484423e81d30b1a1614068801b26ba474c6e18df7005e10f402387750ffe03fa005c50f036206842b48e1b00164f6470a80ab01ae11ac1e883d7019e05a47268dcd087a031c532853b14d105a62878e1b0016385405580d708d605a4247844488d715ac2804445836206841e883d71cae033c6e88383887a031c53341698a1e386c0058e150a1a02ac06b8743036206842b483831b2610e42d8935d019e114453940d7a7b21cec3a486d30ada035a08ecdcd2812)))) (q (q (ReplayFast.packedGroup 6 0x6ec0e08a88a97f370459d54bd80420992a5dc5bf073d52e62c094b8a57f35045ca832b19e13dfe8518f7f04ea422a696c0fb1669332e08c811719951caea2f872a865f0c641978331171505ee197948b257e05ea68ecd2d089e115c68e54b98b0618a2a5bc5ab1d9931d6a5b8b73063a31d2a5bc32f06322e1aa3bc58f28ed52d62f883faa967003c00880bca963016c1d154af8be6083a615c551185552b604a81b2965f139c59754ab84a24814a54c1a30575529e094945d057d527616a949ca70b03dc2aa875909e64e12712c6e3065238928a5d14b103547ae32a875f23d552962a08147233d528e1b89343140152862f9820ca93f014c095549d8eaa06dc27a80f70ca64672a4dcb49293303dc5f248898dc22222a4bc44f1619525628484d8a49b0f5c219447388e615642994eb5a8ae06444b54dad84b23ad24b5c0f7249922e645c82d512d51f566d687d50f9e210c3ce886f111a04ec25486bca9271d1c0949491264e0db464181d503b20afaa48c6250c4e1d1c1b8945d1906075415f548f865e477aa46d3c107b1522e0dc832f06ad522694c8562a88f152ca2354878b1a164c314519d822e1a2c8ce548585b2328aa41c1451bf5049615d82b9024a46fa720c3111c820c4aa40c157041d51fe3ac80f50aa64e12a3ec7410e8e0974a39d473057d51ee3af9479822e515aa3bc5950c5151d69388574a8e7068c18b4dbb838236eaa38c5e90c1d51be0a78251062551b60ea81d905714e160db8575107e20f43cd87a3270a04ea8f5d1eb0ae951ae3a087390e4151a63a7874d02fa04149a081b2a8cf17a4308546584b20c4a7d8c7550ca61af27cdcfb1090e3e6aa31c74f0e9a465c084450f85b206fc07a832f0a1d518626b84d3024e0e8aa2fc37106da134aa2ec1d906e219342cf545b84aa0aeaa2cc27d20ad3fd613a8ff4a8af13cc0e080f724e648f2a2ac3a700be0afa395c61709b11b0e320867c8d7f1b0c39586bea8a7054424054518ab214d232cc6590caa3112a27c1dd1ed947ae41f883d10e2219c35e872d23d550a626c942909a5363e048820e9937363c32c8c9aa89b03e45ab47a98f5205d2a25c65b1945512632a865317c94b46968934aa88f0cc48aa5445825222020bcc0f702f14a062ae9280a33b467435e544384a246a2a20c129057d50fe0db87550aa613eca1ed2d10e1d50eea1e943b16e550f607a80f7195550ee07c8bbea8730bbc36a54378ebe312aa1ac04726d6146628c806ea867219c387543181ea04ea99dc3ab20591f5e1a2868f0fae4ceaa17c7590a9615d2a16c2e7059a3382a15c553066e4552a14c12309015086010814d14ad50761289204a8330944902941583460afaa05c1171b59501e29a852f02aa47faa01c32717fd4fde6ce84471b194fae34484bca7bf045c09d53d389d236929e8d19702554f1e18381b2a78b1a2c16a86c0896f06fc07a832f096e04f29dfc0e7036545c68b88f211e2e103478c53a982b6054c24053a782520af2422c1b9066e2112418c8310fcd4e8698d8480a737111c616539787ae16d20bcc179031a05ea0a0c7410e724f1209ec141031e04f29c2c19102e936de29b8564947f2d042748db6946732842288a3e945b28cc2278a2ca69b113c607534785d22c129a2c05d03e14a465588c17059a2fe281dc1bf2521374e6e990529fe740ec7ae82751fe54cfe8e882bea653014c26d530d956213cc6204e799cf240bc20d8f0c9a9b18043018d4ca5f34bdc1e583bf1d314bde75083c32051486690c8b4109e636c2696cd23088e34b2977cb0709e634e2976c15b062d4b9603091bea5c7112c69652dd8c42308a96dc6cf05f545ee02e917a986318043018c308f63011476645d98b76078c3d885d894d729ac2238a62a507046408b8cdea43313ec2788b329ad313e427d8d709ac335846b45215979615346d852118f0601ba8e9c20f239f004400c8080a3771b3c2da518180aa014c15f517b855207c28b7c0df04c5455692d91bb1bdd452e37491fca27f1b3c2844ed58d161b02768c28303013b36019806f0dbb1b7441c4eb5829e0c4a74ec7f906f908d611a86289cf310642108efe9ce3038c13145bd80660f1c02281e30b7a01ba737c1c7030139ae61686051899399602b83a29cbb306c19f8b4e9c971d049e1831302b630ca724c019041d390604a820e9b9b1a646e6440b891a102a6ddc7551b7538fe3ab932882ef06ec0bb4e258eb24bb2702c6fb25f137fe2aa92e4904f139c4134893a6a6224a40dc1bb103537f601b94029bf70d1c9c24d6189f635826fcc545242937de0fc93d29beb1a649a64df386564cfa6f8c55b261921fe0dc92828df31be443f4def8ece0d526f3c569230137661da83c12045374e1e483b5206537460a7831686fb169c1be4dcf8a3e0ff26e6c59b0b32185c015839d09b132d629d8cb49b97071c96d4dc380ae0f548fc4dc18d424bba6dfc643050a19f26ddc4f11d3936b6345829e94a72f145294da7a27e4554286914a9b4705442994d779cf23afc75a80c309263aca695c6f31a55359602f83a087630ec476c83ab1da134f60d1819b030534ae0a884730ab614ca619c5f107fd2f1622e845b089629aa5d9c55b09012c7e2df83a29633016c0d94a7589de13e45924a7194e2358c2798b1694e313bc27c8b3694d33d8c1388ff494af) (ReplayFast.packedGroup 6 0x2084a9581e10cea19b4338871d0c2255ac9a489130476072c90094e7019e140c14483d1085a498c2578535072a39d4abd8b59911e2d6a1cad15d16b24574ab88395206d2d666019571286a404c780817116ae14ec5ac4c03aada50d481a4913aa562084a7287410e8e08fc1158c83062a076448982bf05f23a3a0f0c1e1180635de0e5920098071d1ca9594e503c20af441084dd017e1d0411f821f016e08ac0678315038e3a3429c9575052a0a3406f810904ce193439c87470daa3a3c4308c031aee402c7e385bd1ffd3a363a087390e450786a95882109ba02fc3a087392a9e0bb427f82f1047e087c05b822b019e0c540e387230a7255d41ee94c500360784007810883c30a4c23f81e11d1a300cabdd5412af339dcabbc2151d2155d621895738b62519a0f0c47f22ba0ea42f483dd298a010c00d82670b0a184420081e12ae355042bbd0dd042a55ba0f0cc0300de3db43c1918703c215dc766953eaadf3c2c0fc8ef4aadb41640fc8fce939327ac22789c88f131e2492c853b11ed55a68248f65092e41726bacd81089e35d2aa7c5e90e821ce4ab487232972553c2188610aad355ac160952b29ca1d1c11d82f9057e076412a9568aad70db41b583dcaad31d0439c87230a72320c30584dd018a3472a95c5c12a5608bcab3c1cb047d5596243904eaabf557c17c50798b5a41827c3caa7185e0b9c6064f839fa607e482f4f819f023e1c2498f829cf7035424a9078922b39ec0e28914aac70a54a7d828caac30a54aafc2a305253a3eaae8ea51d1e07dc74a555daaba07ec0fa8fd0aabb3f1c0fc900aaab716ac2d3905eaab3320c11f55578b8246faaaac7410e41554e2e0822f237d554601991e6aa9f17a4a73554d8c66479a2dec1f90b79552eaa584ab092a431aaa5d0b3092e42a2770c74f0e9a4c6c240926f23fd3a367708e851d0e124c7464ee1aa9612ac24a8ee0aa973b5c24b8eceaa9312548274c0396ae300c60854b7883252daaa3c2bd10c1551642c95438c661992aa0ce97203a07e47e4553fa04e3d6c24b9030aa7b357c2278d4e8d7f174435f553b851a0afc17c553982120a4a92bc6710a112ddea54823e96c31d8ca2b491d973e2d84a278b769227247449584f1123a244c46a9257121d3b6e76c83c907960ecc76d55378ce251aa89fc7410e72480489f8720aa6b41a486581f91d6d54ce6118c1f889e307a6aac457088e3552a98c4f709f22aca98ac1dd262954be33886b4aa5b30942788c20aa5708bc11f81ed05d64802a94cc23183e112460e4d8d8baa174c6c650dd9fce07e47e14ec1a1ba3b241e08ec0a1bb0f341e190dc93c345e44f05527aa4e08643158fe6aa4f18ac78555259e1a3fa410a901eaa4753841f090550b7e547c0eb82598be6083412c859eaa43168c2d5911eaa3f3c1c10c8fe2a9d31ce43a394e8aa3b13a459249f19ec604bc80349e193e2139c4f04a4f83b2293a9d0cb1f2742006c240551b850a1c82a8cc64d1489545e0278a0f2361545681b8ea5072b011c03787830ee60e5421e9040a9531d0439c8721028252a2a89c6750b692dfe5bf8b8d064e339aa88c7410e721c92691cd2308ae116c688550f835e088aa86c5411afd2dfe199831b16fd542e3a080cf104202cca578314a8d3040ca3450bf9e42102485f50a587820ed4852519d85aa4672977c7dd0f82088a57fd2ef09f62bfa937c74f0e9a4684094926eaa131d3c3a6812924de4c9a35fc7610d7e0d6aa83c32719d154163a7874d2a074c6c23e54bb86660c6c5c354618402088a9d0c7470b7e5184a5d497b8e9e1d349d048b9917225ea7cbcfad09263e5a1d7c1470a820ebaa80d2e31a27344c68b52e388b64b8aa7fc1090529525e3b2835a9a8b113c6a248b9a92e0b9c45c4cc9999a113c66454fd837e04e2a7dc0df0211344e2278d1284b30964a404aff89e22bfa110c2a10fa60882a7cc55f29ef20849a4485581ee2152691cd2308aa345aa7ac72305120622a79c1a30135538e3b0835b0d020b9c19994e2a9e3217c31654ef8eca18b2a76c7390e8e53ae33886d4a9d319c436b52398eca18b44319238a9cf45141ee4b2f89f613c45975481a486520490254e5833606ac06754e39516116c54a50e7a1ce105c20290d4a1cf439c20190daa9c30db41b583da8f531b8c0a2870d8f521c32a6fd4cd04cd53761338292a95319b4641542da85a4fda9dac4dd295125ee4bd88d0a28b16fc314487b8ca613c42a592ea882310448a2887b0852109488746bfa76a1afaa6dd1d1264d475e3aa84fb23ad536617084fb28fd535e83b859ea9ab19b414954d386460c945cc47d38f821f4aa54c72b167505ee07a817a949f53340154a4581d61202520c25129520c4a506ca45141a0b9c16a8a40948b293c50d82cd1489534612a864e882718d4209549791720b3c45949a5a1e20ed4870497b934a0b344bd47ab88b6525a0b2c1650f554b462a992d09da3053c7688312a99f19b412a828ca99b1d3c3a680e3277d532e3b283569a03142480345918b22165c3144baf9a022ebc18f8b809a0350ac18e8d00a99316c41ee4a3f947e13ec2738b38a98f12fc1ee54c58b7e0e9aa61c64304c531d663a8c8119e20c8c5ca542d88ae113c6bd537595ca0b3c5824ee3a85a4dd276ccee3079a0ed476c4ee39dc60edc8994cdf8d121a2c66f54c1838a)) (q (ReplayFast.packedGroup 6 0x136c0d18532846b05042f483a907ae01dc1ea82350476072c17882eb2aae032c28886750cda1c74142828928ce332ca4084350a06528425788052406299c1b1866712f60c9c65b81dd18a925ee5bc81dd16c50d8e80883631fb2405c7ac90131f923bf40e8808901aa00e4a8b48058e9e1d34261897b0a5206ca288c141046a032c03b823b2aae0bc417581cb07aa0f5c1d485e905821bfc13487410e721c8c5e08ed10abe157428194a10c2212bc2d0858512f6454c7958fe10cce201401b821506f614447ee48059e0a3c3c7809543236220144344f2ba0223cac20d8efca2a73e2c601cfe11806085478284931e1d3e2e8089017092640826fec741149e4f0ca6f4bc18e821ce4391814100f201dcaab947707aa0f5c1d486ff04d218643a394b9290e519ca318401085e1564149850312f6293ca6f84af09b6055c089831503fe547c5338f2b17823b147c58eeb1eba3d9c7b58f5f1ea216942888dfc9f1700e40b583771e023bd4288c5110fe53b1677f816b1eb52f065bc8b631d8a2f02795d021202216b41ba87f72a8a405a76dc4971e5533b62018f02933f347c1998ba88ccf3bd410a8fc28cc3454c24a8fc0846b050403b8747046a19c417c94ef2926555a11ac141019a032c1ea807900ee0f5ca9594691d1a08d414186610abe39bca33814d0b0e293a330c235299a0a0c29c83a909ba0b0437f82690e9e1d3476d82f90d4a13fc23f812b036633b494c81570ac6293c20086612a3e546c199899e8cc3408480886610cce18cc7c54ced88fe14e42f486ff29be18bc2c2861108021984062951f2a360c9c676551faa7e547ca91d5491ed5547e24984ab1ec1198681093050cc221a43fc90110b5a0dd2982d0212a7e124c2558f8a9db70bb412a8eda846b1d3c3a687470526465c11a946309fe0bb40be9304a4d71d3c3a0874d2a0a2c6c98d92e70b3600aa333c5ad007212ac9358666aa3703145c94e919d22218e22b8862a92719d433694930a055456a98952caa17547c82a4f4f9e9e208a842c2ed210939d673a81712add5426ab68ea29f433e8417c54f58b8207b2916c0c524560b0443082e305ca52ac9168a96a5074a0c09f53d3a7a62ccc26f8b38a7a713cc9e94cc199820b445824edb85f21d1c11a8edb0a06542452254ef850a08d2a71cc0b184a0b3c5f85435981630941738aa4a27f094492150d3a2f23efe55584fb18853b6e17c84ada64e140a11ac2f92882140a0f0c5c1046905060f087410e7217540a08d7728d254ac3a384ad2a8e434a256cfbf0283050433887410e7207843904141828250d40f084ad04763cdc76d4f4f98523d3c86e4edb8a123584a8f44ada9c612b40f081410396033c05a8b1f227e3b6ca9954e383c254dca1ad52b29ca0784842c7410e721d1c17c87211f430a1415f4bf3954e30341668bf29e3f421410c8f1e828350d40a08d770e8e54aca348fa121a73f5c10c8efaa0d73af483590b10b7a434aa34c22b047d4e6e806939b1d4d50d60a08fbf83c254ac7df900ca73707d47e94fbf8e8e35dc7d0d4ed2a8d3cde3a087391e6d3e0e10c821b1fb13d3e10c956e9e6f17cca50951b290112b60f0952b104505063a384ad2a5e0502614cc291ced3a469cd8c36985308647484913880e108420c8f2890c7113c6144141895a538439c882103c21d040a0872110c619b41428913240a08eca5081412a4a548ca9392189db310842038f3a895b07843a08739095a17563388720895b1374a95882129ca0784a888539075202fc3a087390e8e55ac0a0872110c6194433682850512244c902823b0396528406785030166164425785d506e60f4426d84631db212b473fd5410aef15dcabc48239f063a9a256d15d1cfe299c2568823107e3cdc31595149e6f312c5ad875f24793b6621594b49cff45745ac901f1db239fca1a8f4f02d63efa76ccf3702d63e822eac82129ca01041ee9341097e03b20f0ced90baa35dc3a381e12af654bca9595471ac2419e75b83cd21953b662ea8d770e8e0784abd952f0e822084431952b047e08ac18a95472a662dfc758906703f242822eac7472af654bc43185d499971d0439c94f490c7071ca728821019e39bc0c380b728ee1644a3445d58582175411d81cb05d654ac66588629d8b1a2c0ee822099f71d043a3872b25ce50a2665d57b03c21d1ca7280cf2a1602d458f84d916763b647f593091c3e332c3af945717130c9c67d4863aaf607843a394e5019e02d458f84d916763b6483690f11d8a07e4a9945d5aaf607842fd87410e7218643a394e5104254ac11f822b062a02dc06781b505f20afc14287232aea5614aa08b7f17124b8c2ea94bb29c6218ca775585a5f254caaa3d4e52a8d560e6258c1705ce2ac2abdc1e12af65606a768508aaff52e4a33557baaf60bc40f08508aaf70b0426e81e10e821ce4abd92570e4614e4abec0c525c5500e5ac80c5280555ee11f80b7019e071c3a0822b10420c54a9581e12a662dfcaa055718a7248aa7f5c7ab162535166a28d4883c307842f4882129c23fac2d895752ae219b4338934912260f8411d9144aae33facaba8e8ca70f023c9c3554f891612748a854e78946126c2448fac9de33d047a284911de13fae0f083e29fc33f6c10a8efe98073fac7ed84931fc12c6e3a7874d16350e56094850283c30ea42f480bf0e82) (q (ReplayFast.packedGroup 6 0x31fa330c6612251323e79f8c79066a323a79fc32d0676346a79bc5810b16183a795d05f1fce085c80e4f21842208e235fc2e50d7d3c7e01f83889de317d41fb4ee18bd6183a3d6c1291b82468465b933e8eff02bc70e446786d20fac408877f001a119c3d64e4b863e2d32126c24d1cde159a6fecb4f18360cac5ff4bcd863e2f326fac7630eb235025e3c54d0a762f1a6f8d0a5215e0eac85c48278a76209a0f0c5f303c136b634d945a9a4b0b54a054ccb8dea36b2661c6ef250132e635093a6996f171c9724879824637d2303c6f71be109661a792b4846b015c9944141846a181ca7482591aee05043a391cf0f1221e401e808100aa015c8c68861276a401a43cc14104b221e465b91cf087610dc2ac8c32996f050412c91cf046a181ca7488791aee52d44898bc116ed2696a7189a505a60b9465c48798c0e08d412c8d77047e54aca768747196e218443c93a70c162cec22a83632a5132dea768b779ac2401a4d2cccf05963462303c259046a56022f0c71d05290d8e82981f71f99096612c8363046a53b46bb86070bc1215e17182e51669181e3a3886128da0dac5bb45e1846a53b44d283631aee51a48038cb72431101e21084071e31096611a814129da35dc12c8861134a0d8c03b87472a2617849d391a9234204a4aab8255292117861ec85bf278109661b182351b4e26941d486ff201a0f64a89836d0b7e17840eb822b04b1178678f85a30c56215c30385e11fad215e42b87f919963ffa4d2c363028208d4a7680771aee0f5caa98cc32a2621e411f4913922626925e0cf871bfa2f046924dfd85ca0ba457d4da79b4e10642108f169b4f42c420d8f209987050403b80cd2aa6032c1eb8363046a53b403c87471b4e19b4661843b086e157c281946306de4e9c6fe828a9987369c336836302820f5ca8982351aee330a6e9cb892019332e1bc80371df5330e11f9469198645c465b8cca99870dbc66194b49b4f0d8ca354d238ebe15d265bd52720190d8e0a085e9046a53b403b8d770e8e348c33a866d0e3a18441b1952b0196033411f862710f2369c8038dd306d60f4c64181d913c20a2c26c9173196d374e0a0807900ee08d41ec843506da37f4641828b004632dc619880582a24d221b1c141046a53b433a866d1aee0f5c1ea85030196033411f843506de20146418363004630ca691c1410bd201e411a87410e72348c1468723052a037caba8dd30c22157ca7f4dd3846a0a5414680df028201e403b8d770e821d1c2c085850b0e54ac11f83d923564e9c9e04da78e8e51b448e82b9298a09541ec836b0b3d21e63a3886110f251b415c82551905348e0a082351aee1d0439c874701960334a959469051a1c8c14a8503196e4e9c2af92b329be1614a334cfb83ee3f3a5e0c2e316452c6e009801b010117565c4901e846b33ec58d81410ce208d42ea8bc104763cdc6b0950a978319c4142874705f246040408015002e2dda58dc5d5028201e411a95110e8e2c6c1b583d319f619d433687fd0ab250a4691823b1781348e3a3952f047e51a4a5489e12a1533ee39c82352aa9337e77f82191fb52c6e39c85d5028208d4a8887410e8e54bc390866d1636032c06683d90b7e4f0466f82f904763cdc5c44cdf9dc2468258dc2350e8e1754a97952b16360be411d8f372a492c6e0a0807705d642140948b1a999727144e18c82934b2694204841b221d269679884031e7d175611a87410e7217544d24cc38046320a4d2c235134a2f0679b8bb9aa4a2e265c4821b042e3bda5c4cf831df926d6315901c934b08d43a0873904760be4a498720923b529c8d0445588b611542258d788f13005400e80808b2343c41e090d88adf113c4da4235828215bc4bd8591134a182c3a382352a5e0b0403287890476072c1758511290e032c1c68d61196e2e2438e8559285211ec6e993092a663cac7f5891d0ebe113c9588d4e97131d1ca978d610e821ce43918435050a392c6e98d611fd6406470f8855171126962af8cca8f1315bc2c88747046a54bc0a0897b05f2370459d860b0582269429c8789178126963a3952f05f21d0439c87230cda0a148c08081002a005caac47898e8e54bca3489a525c644fc91694028b23519c2c8823b29711646a3386750e8e08d42b7952f0e821ce4391853905823584691456f846a050403b80790f1208ec0e582f105d651dc06585e905821d0439c94b90c52521c2c886110b7e0f64aba842d0e46332c67d94070ca20a24935856f16b328fc8bc8571889e365c27d8b248adf01948288b59203215c42b78bb9242a337c35e88750f3a4a0c8a98b329773113c5dc85d11b4e3d1c0b88bb49773365c2a68bb896b3299c5ac8ef102da330a522c89120ea12842438fb28f131e24a9582350e8e54bc17c823f2aea1c745224b1ba98a0f62522c0b70c4e1d1ca978141019a0f649e091a1025249bca9d825514891e26a95814100ee08d439c87410e8e1c8c33a866d0ce20be47d081a3033606ac0949349163614cc11f94c507b20dac64189e10f1241428a9c54d152931568f684348f131e244e44235846a495c62a4f2b98b2357ca278ccc9a4703146914c5598aa08d428482f1047d344e01e8850996f00eca314c55846a08ec3a087390e4614e426e82c12afa2f060628d1296c704fc90f835292f716fc732451180aa555a1b1c7410e8e) (ReplayFast.packedGroup 6 0x1c6c38a8750abdf13dc27d8ac6abdb19cc36c537d84a20bea5dec5c30d424df2208c6110821154629e85510a922ef2af5c09707fd57a62e1869526f9153e2a7854918894cfe99f903097df0b641638beea86750cc3f355e78bd217ac3a855e589f6045c16a9322abc70b845ee54d9867a536248ec39b0d422472aefc65b09e6577aaf0c6410cfd577e2a58f7ca78f0abc9e34fbf89e23efaaeed43b152a03ec568542b977e34dca158db2abb70a2417d55d98ed21b6aaebd2d515614afe28f85649a1b19cc2da4bcda57e2f345c383371a192f3618e8bcc8cf3160c33c4c3788a230daaeac46d01d64682ae9d029208e12547b155d1824656eaae7c641090157363a387390db5556eaad902f0b4640b2ae5c6690cde167aae4d0530d62415a972c76d25c94b5662582e117d1437e96a90df1f12127c7c750df8942128c86f51af869e02e404b81b289730464274813f235e12e2aaac6950d420bda9eac76b27a93d2e854848921653d06aaa8f4109263d2aae3c20f041657162fb8312ab87026421b55c18b861a541d355bf883600dc1bc55bd8d2e0afaaddc69509ad56e67b395b784e23fda1fdc0b307f511de1b6839b024611da127c635049d11de26b84770b3d56d680586af201d1836217860cab6711445944049871201241c34c818abe10ea63ecc81089e31f2a20c4f318fd11b6350944086fb0f1c236837caa8b551491355b1a3f6176aad7c5f50a4a0ff2ad6c0990bf2083aad5c64509013bc62928ef0ab5316cc33f55a78a3e120232cc2690cb1569618e923aa9b7536c8d454d38b06164c33f52bb859a4aea9b7d36f065e534c5be55a38ece55f2ad0c59309014aae2b592aaab3f0bac0f8529f8c8e099a0bbc7d90aa6051494f832b269608640bb52678c660354933559d845a46faacdc4d1074d56660e38184a7e33b8c5a053efa7e24fbaacbc1a306254b063ad81470a8e4b02acac69b057a0afc12a82faab271cb4181559183ea07e436054658dea5192ac7c6f123b156362e8901cab171db4ac4c1cb06c103f66f680fd1c450496105820d00420492ac3c5810b1a19fa724c1ed03d6162c72455858eda144a6d1c76d1b4556063288722aa97157c39354ad84160244a56544985d632e2972c2ef0d2e1b6a7c0d54b1f0104962c5859304ca04928bed44917d530be6178ca305d22f82617c2dd05c230ba64dd17d25ca326a967d519264d22fe1eb92ce917b22fc45e802aa673119499c557d827a3cc60df92cc883b107c20e8f30a04b102420d9024a7a317b41fe50a7a7a206ca78cd0a71e2e100c78c50a788361024853557b883655d601b837925bf4b7c052556d886a443c21d5559a9fe0a327a6c4191e99555e10d8efaa0f3517c26b81b301c24d026c6c5a720f1173e6c68c2f0b9e30b2aaac487093e3d0a9a3c42108323cb28a0c2e5268d34fe5a082e31a7d3b6676c8f4908124502aa4d0e1087a4392aa3c239047d42960eb90a4aa8b46848bf55439b8232dc65c53bf869a04849df953f8d2e0aeaa9dc253056d453695e818099bf337c8174f4d8836105c7a65119a32e4b227dbcf9b1f6e448424a914c9f373e6c250848b223154de0e880890ee1516e00c945aa87b12c49b55093878238727bec75928793dee8498f7d09263dea849c4ab092a424aa98c5b10c19491e29d8cb52586491aa97c69509a554b61a786270ea154ae3138242886705642195529a9c6207c29a5527a35254648d04da385de144a31fc63f0c82368aa8dc15b251a11fca8d552582b6546e37d831282f70b640bd5493a9260f62a8bc3dd0a11544e0cd8180a9ff16242cd8676a9df16cc1c354ed82fa042240fc36f0b5e207aa49d4930ff910ce0aa802a87df0fbc2ac860908654a5e94b8356a51b056c94654e98bf610daa71c6f30dee167aa6fc03f2311535e1d48508a99b00540138108a973539426d54a9903a46c2a53c227196d524e01e83e08e1b03dc386481f8bda167a40bc8171001205640f88689017205440554918d2a1b4a97ac05725e951de00d8108a8c70f5c041545b802201eaa27c4bf08f5512e0108480a81700ec9d95403843e09029f5cb1b02114bd61e98080a30f0dac1bf94d690ef10b43fe41698b7601143f98169230e4bd23dcc1dd1daa07f43dc8876a7870d3434b8750a783180480653af80c24eba9dac6950da94ebe2e383a2a74f1a7426c533f9eb609d47f853298c8e0982972c6532895191632486450ea14b8e34c87510c92136a95ac48f204d4a962499048a2fb361464986551b052c2e8be830494a32c2c528806918394a0e31f863d0ea14a0637085430e0d49be19a8680a4d7040c082925e844b02c41124e3d866e0eba71dce3d1c7606ca916c6930d22167a867c76d05e2144a861d0c3219e124c85544ed8d1213b4360521fa43e46da3b0c1190d121d841ad87e90f3620a443888c72672125c35e5215823213b49f5518d8dde1bac39f84ff0d6a19bca14839b238545e63b582f129d545de17391b6a2e3071c06744798cd21ad203ac69509b101ce23c8536800301d40008072896f0b6425b5153820a0622887c5ed07fd42c62e187508cb3196485850f1887210d485cc5b1231142c66518c430cb6313a852c1d50471421695282be9f9f16bc9d7860e9f430dbc1b585950b0e183c2194f878c8211ea79fcf3f065a0c6c6394f3fa2ee))))) (q (q (q (ReplayFast.packedGroup 6 0x276c0ca8653108e38942ab48478a72211c32987550dc60d0c1b5836f109221f4a748706908f209c4d19621226624f2413c6e3038a57e23f7c31f059e45520c7c9db032a1d543718343084e0db41b893270fde452c4f389e3029227340c7884d0c4625044d184bd863e48aa0c7c84310561f8c2ba927b031e10f425e47ef832a276c329836d06e24c9c14b87550dc61fbc4fb8149065221ec38581c510fa268c3ec929312851fbe0ca89db0652209c34486530eaa1b8c43d870b038a21f44d1934f128a188c4e94195860227144ed836d06e227d44818195264e27ec3f789c7104e3b3c50047ef938a211a0cac7ef138a0c04481819513b6431c4fa83430ebe275c500853b0fbe20ec42489df0c46253c18d89a293af271418089d712051fbe4e2830112061fbc4ebd2e90ab6271c423c44713bd1fbe4e28a0112fe0c04481819513b6431c4fa83430ebe14ec3ef883b108e21244eb87ef13460b3c6f749d793ae253a3efc88d0382234a0cac36f06e21b7c374819514010c063ef89c51bf6268c4a789db0376109c3af89f50a9a15d441d88470fde281c0d790ed0602088c4ef50ed8fbe27144ed89f5028a25ac4694dfb93b627143ef81bb084e1d7c4fa854d0aea211c3f7831d1bde0b944984a0783761d7c86383431092275c4a789a3063a1a024ebc61f140d1f7e4eb88c513ae452c4ed87550dc60d0c3ef8941134645dc3f288492c1227ba3efd60b036e051495087df1bf627324ebc32b13b6057c2cc8587138a19dc014836b002e0dc4329810921d927164eb92c32c4526f64e289bca297276c1b683712c09275e4ed836d06e25834b11962513de27fc413853b13f24c9c4bc914b2c4e268c4a4862313ad589e21382cf063645528a5c36d06e2209c4fc932712f21a2c1a184272296584c47e5625ac46589422789d2ac4b276c21396250c3a187c4e6893d104e14ec4d1896f059e0312b02c6890d165812b12d60d089e0d0c4ed8427139a209c4b7868b2296584c4774a03888e280ab11ca03088e2712b10c61d0c4625224e2c44f1389280e4eb84571379276e501844f13b53e4621e8f90ac3f1d6419a925b240e4bca7c8c36b06da3e8c2498f909f3f0db41b783711f4a10f47cf43af81ea0ebaacbc81926c95386a2f899ca733112c22d89d6a6331d7c40d5271a4e2348a49dc343068e24ea419c5a5273220ca0dec1b7037a2262863c36d06e21a248634fa79f4e4062960c119118d155e2cc85870b2a163c1b683710d121a2c2ab93271165494e16e82e9194545de1738844916f0dbc1b888b6a2930cac929496f86da0dc44b79327139d44161b683710232045cb0b50c78d16585a4a1c36d06e224dc9938942a0b70db41b886890d1645227a5c30f0622066439a836093e745dc4ce49b9889e26aa468c337258122ee7a5849f090e431a27bc3c92209109e4f9931909ba416c27b88bb084e13ec4dc48bb86d60db41ec88ba89ef13e426e905b09ee234298cc9e30b32161c2ca858f263127ce26f89f311894c662798556a267187c4eb4fa79e0e08547f14e8783521d4220ac36b06e210547438491094e444a7cac289021910561b5836f06e23e547d38fab1f6a14342468414a2171a5c15c506d93462502404c3ab087a56fc404816098ef1df41ba49b1829e0c3a4d6c3ab078244ca20ac9e71a8e4ba474289f4865f31dc197440da632103488584151e5916763ac94a4884f0dac1b683d8881b10342138f3a87630dac1b683b10b39260e12882b9056e1cfcacb49579e22086c836459da9c2255c2ce8ea120a6245c0fc8fcc92af3a84a70836d06e24c9c4d889571306587c17582ed133a22ec4dc81bf0ec226b2b0fd4e113060db41b790bd216a10f44d54983922e07ec8294957a9c23a844ab898329c222ec16e891693070dc4823836f207e255c80c89172c3e0c64062850d1305587e4d1925d2c3b3f340fc9052a26f0dac1b783712216124c89b46dda35a0dea038c6dd00e1586e1b5837120ea448c7dccfb9092a453ab0cc73f0e41585e4bf932713f558561a28347126d584e961802506d6157cab652c38ab2351a522c4dd148949e630a8912a2af0ca493c4df98aa606ec3ac84df1bf24b0c2ba49a3a2ae08ec4cec99d089e268a4d9c2ab03e122de465928d116d260e1b7837113064a344d9534b8c024d2ab08c19906c1583e3e8932c9147225c44c9457114558363af87631405517e0e49200a2af0dac1b6922107ba294a773c93106d60dc491088d300d23b9a8a4c8e3264e23d26a3c36f06e2351a742c5530a9623ca475c8f31d0a23aa88ec4ff20b71a54a2f4ed386564d2a767c55b25d13a268a4911d0926455a394d01b0e52416a743c36b06e2452488e84951f693a1645583a9003e0dac00b889900fa01ac7438e851da612547444e85892212347424e8786d60dc47438edf094e3b3a974c15125d1582630e89cc88230dac1b784350b0e16541b5836f082226fa4d7c76b039226ba4f9c4fb09d258244f9869513c5582e1b68371022e0464b02560989ba13a4a2f89e2935f26bc289560784a254fab02c971264e278ab01c14b02060612b00c64908f531de19b936e865f4dbc1978c76abff0ba41728b08abfb2f3c1748a98abf706240ae55f9863e21eaafbc2ed288557d62d78610abe71bbc2404ffb9ff63dac1398f549ff709c413e8ffaabe3) (ReplayFast.packedGroup 6 0x3e7214cc96511be257c6fc895c83e71664160818f0b0e19fc01480170212268c00f836b0b1e0dc413181f31eda1044163829911be3dec07b8f788823166401482c1031e161c33f8017021225fc47189530cb603dc7b5418f831a26743b689a3004a165437883610332083c18a418d93b6150c0c682e7088106361b8836f031a4a3421f85430382276c3af842700520dac00b836d031e0424479905b00e2223441f879b0fa221c436086bd20ea140c99388e3265a57940fc88d6831f063c3f784ad137e157c20844ad831a063c97d82490de20dc41b7928d0a8607044ed84270aae12b4a3786b912ea1fb429d8843111912b621385990052161c00b836d06e219f40868263095a586a35cc18d029e063c97d86f10a861fbc4ed946f12da157c4d789f28aaf07043af868b022e1f520c6c43f0a8607044ed875f031e1fbc0c6842706da0dc44c6898711ce155c961855f132214ec446883f0f3621c435c813b01de105428184af1a7a1c2c26d868b0e6e1cfcac086bc8d73150c0c789db05820b9ca70443f93b61d7c2a1818f0fde0634213843f131a261c91e92c3107e2644414855728ae0b5499c870a8aaf150c0c6811702321c2a21fc37106de4a344ed8543087e0b9c2ab89db0a860b9c21389e70a82031221fc37106de4a344ed875f0a86109c4d184410aae10fc4f3960b1282529405889cc8aaf276c3af8543084e0dac1b692b100ca545c1d844419346150c0c689db05820b5417482e1121a4974220454393b6150c45685d1119d150e46289db0ebe109c3ef8543031e584c455923d107e21c40dd92c300e200a400b81090aae0dac1b683710d721b0483a82c10a0635dc99388b88fbf225c22888c280e314ec2a688f8806700cc0384657a73226e44db45438fde00a400f8025002e22f228bc029002e042447544419222260c485443f86820d1c836418f831e273422789ee831f150c32b84950a2e063c21f84410b32161c33b818d0052005c1b6836f06e21594946898b087a04247d146578a2e063c21f84410b32161c33b818d06da0dbc1b8912f087a22ca28bc43f13b6194c2a184ab092600a400b89df02123e7a0c7c43f0a8616642c3867700520dac00b83710a2e195c246818e8caf00a400b837122a2129c0848fb28a2f00a400b8371094a124c25581091f5910fe3f7843f0cae145c97484410b32161c33b89db06da0dc42a5913522a210f4423846513a5195e1b5836f086a271a28bc43f031a276c32988a7133110fe2a189db0a7210fc32984930956234c863842706da0dc40e09105111a20fc3cd8829027612ec16a9616887f11042cc85870cee276c213836d06e210fc8a7912f087a140c2578846887f195c2b084410b32161c33b89db116e14e41b5836d06de10f472a84370bf610fc22789fe887f10fc28b8465104e431c3af91fd0fbd209e1b683710eaa4a0443e88490d16113c4fc932712f1195e3f7818d06de0dc444445438fde06341b78371104e150c44485430882276c1b5836d06e224f43298a010cae250c87f46578ca614e424b8656927b16642c3867706d60dc488d836f06da441c45bc9d308ca276c423c9df12de211c4614543904e11042cc85870cee1fbc1b5837125d2150c4539127223614347d089c0914f053c2cc85870cee276c32994a32692229c29d8ee6904f11042cc85870cee276c1b5836d104e22dc2a1893d0ca6240ca5185452206250e21e89de927b0dac1b891272236143447c85552945150e2cc85870cee06344ed836b133226443298543224d22de2cc85870cee06344ed836b06da0dbc1b8928d1332262c3299106904f16642c3867713b600a41b5801706e2209c88d86531206042446980f71f25209e2cc85870cee06341b5836d06de0dc4413910711671594946898a904f11042cc85870cee276c01480170ca6125c4ef81091f2111062cc85870cee06344ed836b06de0dc422091092222194c247849713324a34500865788ca27ec1b68371264e25fc21388d30fbe070488282d524e511062cc85870cee1fbc0c6836f06e2250c32b913b091a209c22088898ab64a344c344418b32161c33b836f0cae0dc489d848d104e12541b6912d1cbe109c8a1836b0ac210dc2fd89db06da0dc42819327127a276c3aa8441116625d40e09281240e2232220c9db0eaa06343458847118622dc22088892501211e3458846927b109c469897f0ebe07048ce465793b6109c1b6836f06e2194c32b84a5226e124c895893d075656fc46985030fe612bc99387df0ee625fc41f91b12c1d250e014801706de0dc44a18493095604247d249438b32161c33b8029002e0dbc1b8913b092a04247d4493d86de0dc42498f38904f0dac1b78371221a44e424991468fdf1004501470b86da0dc44c7932712d10c0686d849321d5065639f8722831b06344e284010b0e16541b5836f24f1063e084920c831b063c18089db032a23cc3298e850eaa1b8c3f7832910f61c2c0c68b0a8fdf0c044ed819511e6209c4d1820111b5063e3f7841125d2276c0ca85990b0e271433b82fd005200942ca86530a96209c0c789a304ce084c84a908905fe43e23f7c7ef032a276c4df86530052007c01280171c4a22f2423c2d51b751fbe29c89db032a1d543718343084e156c0c78847229625c43f789a3139a2504311884d108615d40e093ec908f)) (q (ReplayFast.packedGroup 6 0x14ec47847a18a8215344f2479d9336113c4d0479983ae2e22385c5950d7623a419389808d770c6c19988e48d7307640ea81d703460694842468f934e0ca44c04657863626222ccc9a10636264a2cac1d903ae0c3c18881a50e8242922c7d56f1ced05d60ba823e8a8701a409e4175920a22bc2a1893502ea0b447fe858f02ea0bc42ca89328a87150c177858f82ea163a2a1c1d903aa0c9615c82b70e6e01f217fc7570c021c220bac543127205d4190893282eb0c94175893505e2252c3458905115e0b040ba85431272075c4a3875d0ba21aec43787cf1a4a0bfc7f343258a8624e40ec832512660a341458599129a0cac46c90cf29fd1666a2f94cc864b150c49c8323064a2364a2f894c82eb0764328817522c60a344994175858205d43288543127207640ea81d7120a1664499829305e20bac077894b115e24d449f84f5128e1d742e88ed510ea21bc3ce87cf027a349417f90dc8b3305d42a18321127116562a1893903b20bbc2cc41758b2a24cc0ba88d90a8624e40ec858f1b46166649a824b1fdd16560ba88d9219e163a0bac1750b1f24144a5958d128d05d63288595126605d407a88ae82eb24fc32885950a8624e40a288af0b1e06dc2a681748b1f1e843ec87a50fa224cc2a18939028a057c0138015115e041c2c782c105de24d408b824b2b260a7a2cac1d905e20a322c7c1d903aa442c148893512660b1c12580f51ee9161e3ab934a8a8707640eb89b111b2161c187819906221cd41b088af03aa068c39f82bf126a150c4a682f11296527449f458783b2075c4d89243129a2364499833d004e005445781070aaf03d47ac402982b600a22a1c1d903ae490a28bc1d70ba912f63128238895b13ec8f541938402187c0c9862c889b1cfc39b96110625110607b80f916d90c5e930829284b7096c18b443f8d16045c3cd87d110e204ec69286bd01de4cda213cd7b089e4fda20ac4e925811046113823e87631b14365875086e346b41bc435580720d521b7c45f14750db63a387390da50dae34985c886ab4f8c1bd41bda0ea22445228fb880ff00f403f418f8eb64f741aa418d893e122488a40a989361264242911a805307640eb86fb062d009629b85310dde159a00fc8210301005e32b836b004a007c00b836d0052020474a402986da06f44ce836f038202a43b18025031a109c0c7844f08be273c08c93230f3620fc2ba8029219e3a144518d7713bd00a6014895a86db06f44ce80a900520634178844f12b506f61b781c10152009421391b70cae113c3f4818f2396273a08fd001087a400a087c5ad06f500a6054844f273226ac0c7810f139a14e429d802913a5043e054844f1186273c4e680a90ec6009421381c1023203e4a0740299a8e4ba413480a90b3200a42c38017021e19fc22789cd11de37fc4ef40a981524e644db40a9815225e449481bd004a109c0c789f9119e1a3c08f93230f321e6c3e787e9054207744a487f1134506f6032956b03790dae032956a837b26dc03281bc8153005c00f80a9010206f44db40a9831a02a4177899d05da0db41b89327004a109c1b588c51162511c06288d30a7214ec6a388ca86d70dac1b683dd037e0094213806507621fa43cd813d027e0464b0580f912b90ec601291b681530db41b89327004a109c05488cf13f204644f78767018a515c29c853b11fa4ba44ff40a9831a02a44ce4025804a0dbe461844f119d06f61b5836d145d00961b781bd06de109c01283b106da0dc420893270a0110464bc82d112510dbe012956a837b116c4dc4071a76a140436c4025804a0334038859506de0b040c684270b0e0dac0de86110c1e10d43b496130a720d844ce82e3122906f61b5836f122610dc4de4025a44200920c7d11d031900962138025076101ae3b494ea804b00940c684ff00e20b04213837100d6063c4ce82e31222248448f91c5248e235c49292e91bce14e425e8930831f06341a880a98eda268c0c7407d83360d82035c2c1031a01f44d1899d2b0a01aa03ec2cd05c62432035c071127600940c684ff084e06f403582d112d225cc44e8971126e238c08c80690152051407b92e080d706f449d84271222226c490891f120e235c08c80a9028a153407b87810f321e8409c80c702e5009601280710b2a1044109801f002e01f41b5836d082a244444d8917120e01ac1008eaf07563ab220ac41124ba007c00b807d05823a3a208c9a306a20b8c48d889b089a245a14ccc291d4d01c603882cd05c6243403882d905c6242c03882e3037e063416082510d2e52ac1b8836f251a109c49289310dc214fc14683350ca24baa038c2c1031a268c4ce876d06c2072c14c841100e2226c0548906882306343b6818f86c2066c92e81f280e30a6416089a3133a063c0c6876d0a2601c4479961512e2045c1b8836f251a24c4213859d12490a6616089a3133a06343b6851300e20d840cd82d124ba25c40f9c697057906d63ac857480e30b040c7837106de4a340148017021207cc0388565036a03dc7b241b5884e00a400b8109031e0dc41b7928d133a159420a818d0eda0d840e581b51346240c46d88f90a2e2264a1784ff107e20ec47a8829035e119408c84bb0e621a3c43688e303b6260a0f9c2c1031e0dc41b7928d06da07cc993829901f20b740148017021216642c3867f12620dac1b8865b2a46) (q (ReplayFast.packedGroup 6 0x22c409184d4918346cc94648bd88da0e9a45cc20125de4a8245bc55b02a2566245ac55b07e210d2459c05f1631211644e8182844351bc1288617044120d681082751fdd15760e4876b02a2379c2ae8f6e8a37051c19b851b108a20d4099924a908b051c28d8831108922c62698dc10d32098a457cee507864482456c6ef0e4122ae3a387390da922a601f9360914f00c49dc48a58b7e42c200bc0172b95228e00b95289143005ca714433802e10ca44fc0172299227600b92bc9137005c8c64899802e48b244bc01724d5225600b928e9123005c5274889802e372a43ac017268121be00b933290db005c6414847802e4b5a413c0172355202600b91d4900b005c52e418b802e062a3f8c0172385185e00b91828b3f005c30b402b802e00aa013c0170b3d00560138015021915be2b789a88fdf3bd47e982191f851f8e0df8b62839b073421b47df8a6655b23eac03706ed1f4e0d38e868f9f07640ea95bc8f77140c1f04637837618da2c3c3290b0d063624d818c8f7316ac40447a980763e52197c351065d05a60fa816884b7054c12d479d85da581a3ccc5c32b351c2e37794508d770484a9d4155885a54c2039c15500e511e634884788d731d9c6fa468f802e087c0ba925e8caf0cac3d446378eb24b420bdc1bf02f516663af8eb48b2b0cf4a3f45178946553a239c1b723ad0c16379847284431cfc15f41cd8876156c1ff40298abe10e200ec029003a05d410087d48053165400ec79d044200a400e8015060a07342af934901022082182c1d7171200a40ec924302ea16242cb85990c220c1428b4599844200a43ce8175043e009c01180150abe4d240c48151104255b41eb810d047e16640ec81d70052490c0ba86370402085445a899509f63c1a31bc1d71fca15b47f145179326115c4c2429d8fa60a72182c20106090886110851702ea08042cac175043e08fc0ec81d70052490c4c981d51f9205d448781dd12ce1e64ac689948a2f07640eb8029248605d410088e5066616544c08599116a26543af84fb0a2e227c22f89928a2f07640eb8029248616644ca81751aee243c16082eb132617443dc8966844307640eb80292486088428b89810d761f5228bc1d903ae00a492185170cae3bda28bc1d903ae00a492181750396264c9008763121e1f542ca859905d622d44ca896709f64c52110c221064e1f52110c79d03b2075c014924302ea23ec30f87d50636165447485991aee0bac45488ff0582235447081dd022e1a2c110430583ae3fa2014c3050a2e00a40ec81d7066a0cfc34789b111d1145e01481d903ae269c28b831b0666265c4d889008a2f05d40eb892f0a2e07744be87cf132e08047ec451783aa3f2214dc80d270d087627980c4805308743dd85890b2e183c0ba81d50052180428b863703ba3f4a014c029043a05d40ea81d7125e265c0ee82011f8500a610e87bb0b12165c307817503aa00a449781dd1f9205d410e85890b2e183c3dd8029125e07740eb81d50ccd00a60ec81d706221b7c4d88029052e05d430f81d50eae180414d86b91fa50a6e0ba834703b20754839908f03ba0a6c49188d51092151c43e92f2843b1eec2c485970c1e07640eb821d13621f3c470897d067e180480f421d8b12165c307821d0e16145a3ccc1d903aa1e623eac1d71fb108762c485970c1e076428b821d0b320bacaac47bb8b12165c307817503ae249c50287bb03ba25dc3e78993065217523e7c1d903aa075c188830f0e7e50523ddc1d903aa075c3dd8993136223ec19f8fc88f7705d40ea81d704020ca483247a583924ae23ced40302e91e66177910a8e1725f419489668d7305d431b833f03ba238232bc8e5013a227a31bc1d903ae0cfc194890f1362235230cc1f51f99166686785988b9711b4281459983b20bc4a66828a8b2b1654190833911c916564aa832711b9087610e89550652258a10ec33b0642265a0bac1751232113c493417582ea07360e689bb089e270a0e6c457088e27520bac175043a117c0e6421d82ea229422889d4839b113c45041758b12165c0e6821d0c1e05d2182c5890b2e183c28b417582ea1e64182451d8ab64ae2182c23b203e1c2c2ad8804843b07340ba80b7214a1d0439c823b0282156439285fb060a1c8c328879d02ea08ec38580b7214a1d1c0ec81d5043a147416082d705960ae44a8451d82ea08ec38593e10fd21f3428e844f0502256228ec44f11da256407a88c0843b23ec4b092fd05ae1fa43f3901b0f9a1eec140816d04390c162ac8175016e42940a081c702a214720e6c17504761e740ba80b7214a1d0411d87990f4a0c140e380cf0046165c1ff8589002a073429c956d0872183c0a0851d03461ae48c4874707ae0f4c26c82f32b9a278456990068a3b009c00a8a56860b07640eb8dd0839b05d405b90a50c321e642cc85950eca0d0420081cd038a113c97e9239112a27444c487ed0fca172c2e681490dd21f8c3ec88490a3a46d41828637270e179c953459582ea165422786568b3305d411d87cf0b2a16623e7c9fd25fa1fb442188cd196a27223d2c175016e4294385879d0f421e940dc87cf13fa4bf48d187ed140a1e9c0a0896123be27aa3e7c1b902ea02dc85286192472174491d87ed0f4e06e4915844f09ba27444ec91a306da277433889c9291e25623d2c8ed089e23ea3d0c7a111ee) (ReplayFast.packedGroup 6 0xf4428811d1c3202bc0698489023a002c39d87491c3a1b4c35786ac81a702bc70881831c36034c21580ab2812002c2b58e571ce63984258843d1c3a18ac6cd40af9c22060c70d80d3085602aca04800b0342395c7398deb1cc239a41b2843d01164f649e48161015e380471988e7102200d40e98e1d001a013c1c141a1823a002c39d87491c2e4f6470e84b30da61abc25186ac823b3844a0980aa81a70474708873b00161d2406986d31c3a06843158e730d5e50b20d0c11d1c221cec005874901a61b4c2b58a3e823b384406980ab1c3a50247278e6d0c560e4c72d93ff1c5608646f240d3917e02aa057c56b2a3a3642005ce110306386c9eb80ab26be502401e85b3283e21448c4838f08020ea470e877f01ae073c057800b006a04740698e4f1cda396c02785df0b4618ac045843d08ce365208ec0ab00ca047472c8e67081e10f4a08880081a702ac0c18e1b281200f44288e1d0ad6034c729862b27a5034e05581831c364f5c9af9409007a21442d9838f1c3a4624057800b091603541b480350efe073c1d480fd0ad611c402784b10f1a201c0068d91194e238c3cb808b050a1a9c71c40af8ad637946f48de11bc6034c6ef40ab81560b0439d856b0e9202bc0d68e18815f372405581831c3606c40d0857d025e02bc39993f91c26375406793f51c2902be0d48e1c8157060c70d81b1034202bc6e48dd5078a384439993f91c3a002c7098e1501de02ac71080cf0ee90f166ea8dc9015e383407e83c50d4a1b3c70e800b1c460f1c23584ab2aa10f1690b80ae8157060c0558e1a835303f470885a7078e39ec70b93d72792388c0d48e08815f38646e48e0d11de0fb41e2873b0e9202bc25982890da502be21281310e761d2470e86d3015e1d345554425878a388c9eb82891c2e122c25943ed8e761d2432886d2878b1cec3a486d327ae385c2be8131091603f4566437b89be13cc58842759ab613a458741ad8db62d620d4c5ad04e903f60d687a1084a15ec70c879f1c12190c134857d01fa385c3bf8e1d0306386c9de81a91c220f141bd41a981de383c2b581a1035206041f68dd5096205ac237437b9c42168c70b857b1c32122c06b8e110b5600e41bd940d0fea16043bb8dbf0d4a18ac2eb45ab9c2e384c7108e11075a11c42d580390db910966e484250f4206b42b593cb1c31109670e87a10efe07e43cf82690306386c704857d0c8603bc9de84250b463882212ce1d079e109406b856b0966229c59795b08f43388c707827d0af91b5e0108210835b1e843a4873b0daa1b5c2b581b1035a06840d48b590a0638ea3d0c6d70f3e38b40d687490efe076c15e917510391e7e3cf82710af91e7e124879f0f411e361dc878c8f43002c6ed46d78dae388c13c8e0e8daf1dfc3d082c10e9206b40ed82bd0e7623b436a921705821d240d681db057a23b439d8e190dae23be2b58b5891db45d4704826b1c1d206693281f084eb09d47b8412da316206409648eb8aa614fc5b8481d9c1a1e866f682771c1d1e362588471103a4d923a1c74305ba0b5c57c4743954a0b6460541078076041a211c423162d15a614182a305ed0dde01c810123c60dda238c4b1236111ae31986351c2e4f24704442389d213e46b5418388e223d42bd88f50efe38742b488f508e2387406b846b0f1a23b42118183080215ac71b85a70a061d0c28086a50ce20ea4475808506ea12cc3fa80f50eee505c5d8456983ee15a23a1c78d08462cc22b4c78d084615a43a1446b88d611c23a6c1f91b911d0e5ab8541187d11ae90b88f508d60f443bf81db0e9a1d242e4818311da15a421187a10a721d0c39d80170c121c92471ce31087a38ba3c6c74311da1cec29c8725084623bc47a93d7030606c40d085af11ee238c721842d1bc6396421e8e4d2702002c067878d07a2294a471c8f527ae23dc25388e291ef12442be48f58e761d0c29c872311db108c47a88ed280123d629d856911e715342a58bc891df23bc2a285690a9a2ed2477c5690a762ed2476c4230ad2154c99248eb884615a4654854116dd239e2b5856901a2035423e8e6891cb0044010810c91c7002c6f144238a724f9a0c2ca730a9629ea0c1c8e30a7206840d4818311da239c0c241838ad2108c47788e5030603f447593ab27fe23c67108e070432375207ec56b0ad24f649e48f8701f9060e47184230a721d0c39d856927e6060c70a871f27ae49d470b850d1bd9060e0d081a924d2060a477cc970a76324a476c4230ad22392475c5691c2e384428a8e1491d3473458e84f31af9239e21185390e861cec2b585690e4a1c8c9ec93a324d219c46c492171c8a398c28a8e5a91cb23942a5853b1b1523966c2853f1afd143628684911afd238e211856911c323842a6950c91c32eac29d8ba88853164c2c286108847108c202842888474eac2114429883e3782212c045008e1b9a211d3f30846391c2148ddc8847108c2128de891bf120432086eb0e45199e3338fc8889b49fc543831f151101f6175844d14820aec39a807c91bb15a40a086710ed21bbc38f875111b71824305889891b313a4227941a91af0bc46bb48d589ba23542278b332432137cadd8b3891ab137459284df09e22c9cadd8b2a91a719cc3358026919f3efc62184f3156523366ab84fb1619232e06f82870219231613d812f24cd230e94c82669163)))) (q (q (ReplayFast.packedGroup 6 0x101e20390be947f02540154a3b83f63caa518c20b12e213f250ec30912d10e8600383a1018128568398ecb03f243ea186c34d02521a84060830d01a5281e23693af1b81281659d89af275e11b24fec34d13f9280e54e8aa305b62aca500cbeb156a0b8462749ffa0a607ec75049fd82521dfc8d449fbaa82208c10d858e93f30c6c19a8b8a93ef113454c49f586660cfc1938cf493e727cc68d832919cd27ce19a831b19fd27c61e28377052527be196833906762e624f5c64b0519279e17482d5145127964bc82ba93c700fc85c49e192f20afa43cc095042111de6e6847710f1277e55184e9182527763ae86c093b70f1433e49d991321b4a4ebc5ed013527562018f3c93a716ac30749d18df64bb24e7c5ab0df9273609480c09393376499d9036938f13241ec46798b5e19e430749c58c1618244bc49c38b2e16243074971803225c24e0c007074d26fe1f691fe895b070425649bda876577459947498eda1d224ddc79f03d522ce15380d284b7096c45949b992f2034a4dbc69705da01aa4d9c769072526c61668bfc935f1374a5f49ab834207c24d4c0d3034225e40f849a78556034a458d1b31161268e69a853d1a3d2686253877489571dd4255920c933b17ac37a802693374aac34e8026933314fcb0f49979ec63fd482b49958a124ed428040ab81564fb42748d3293270e6c2e440ab89e602aa4c8c1c12bbd06160c2853b0a7e29e24c7c017115526361a785df2391262e2278a649313147c9fe49878ab210ea24ac49509563d0a4c2c1b323fd260e7768ef309263bba4c0c567257e10da4bfcd3716660b3466e497d8bbe0e8a4bcc69f0d36009a4bbc8a1086614d222cc7bd08b117d62fa80d288b3116453549758d8e1b3406949738bde009a4b8c021025525be8148f63094e41424b6d1e101a525a636486d101a5259e19f8b0892cb0504a3849638b56183c0a0894292c32e541938cf092bf457c87784a71f19257630a86eb004d256e4ae895b1d9125764ad83b721c5256e1da83cd1d8525661e68eb092ab226436a49538e461cfc2e487f092a30f7426383e2929f4664489494d9272252e39f806a92931a8c2d549478b8a26ca4a2c1352461250e48f860e9283076c7018377056216ac013493f898624f601285628a1b435486d8f890a1a435a49dc12f152524e633889378ed21c8249ac153018124ce0f8889d0c2e03020bdc76702f524c639f87350da924a64948e99079a40b2494c3c107863a9248bc929122e2e32494c33506662e92493c927066a0ccc5e149279a760cfc5c9436f86de32aa492d55f05f5248e72e8333066a2d7a40bc81708c1248609580c0923f226408e491b8e2e0f1248cc3c5004d245e19f8d1a8743131c1d04915a03a0f1c74b4911808a16ec9d2490f84f640821b8c371081d243678586b11e1d242e44e80c0920f037c01549058b665782481c903120a282c07d8a08920b03dc07c8a1c9207285451d80f51441240645088e291ff57bc65148fd8b3e136a47dc4330a6523d622d88f491f3038c09548f79dc64dd49f848f588963352478c59f09a923be1bb82629127224c225889308b63282476ccb1089e327a473c52d11c717d41ff452b8a561f4a3c8c30d042104b6450853482030c34109403581aa05b401a812d0f220402464c43307e2026a459c15700552296780903904323f72449cc8d089e32223ebc1dd0fad214e0ab884782a600aa41ac09707f903b609080ec903b21d40674813a5325462408c8351eb1202696e845b183d01f6128807c8feb48a42f784368e1f194c2aa870e8d1f1a3c11c47a1844e56b23cfc05d00b203023cbc5a523091e4e06680c08eff0c1c060477789ae048c08640fd807603f23bac7750eee3ecc2528f928eef12342478f9c8eeb3e5c7de47518de21c8a3a6c09501811d2634b94388e77072474546059a9a35243028d728e67030444e80fc8e0b16bc373d4d30c1d1b7634a84ff0db51ab635081290f5a5754015887502ae0302353c5c30745191e323868d8d1a04d40988f568d1b3a540998e808c8f27c47504007800e22ca322c00725a5177e00388a48763001c1d845db800e4ca22ebc007235d16ae00395e68b3b001cad5457d800e57c22bdc007278d15e600390a68ad7001c96c44fd800e52b2259c00720f111c6003929e88df001ca96446b800e4462234c007277d119e0039502884b001c9714419800e23221f6c0070c890f1600392828727001c9e14383800e28c21bbc0070c8d096600393108367001c98d41b1800e211a0d6c00704b106a600391f68343001c9074183800e224a08ec007101103f6003919a81af001c8cb40d3800e1d42060c007036502ae26f8b00809b1c1427984e91879012e00381d50e221c5c304920f004d00e62d2866310a6176a003c0070af9002e2bc83ea800f060c70d800727fe509447840079c2a002c01c8e1d023a03043f9877301a60dcc05580fd000e103c70993e51c3213f40258e23102603541bb8dd502d6383a025c00b0072387408e80c10fee216407e846b0f25001e6de800b0072387408e80c10fee21643f9918b0ee6169c06b80d301fa1b9c3bf8383087a388c1cb846b000e0024026804b0f2619941f4859d06ed0476005841b08063784005841b0832060c70d94251bd1034e849800a815f11a434684ba801702ac0c18e1b1c22) (ReplayFast.packedGroup 6 0x2d62730d21d0525397e7a2816b1f6939769d993269cb705042be4e59a96a56bc0694e578c260d344a38e372ac126c64d88c829cab0c1c9ce82669ca7149421b4e4f8d2e21ba3fac58b0b06164c3fa4e4d9c9a2b8269fd583228234fa726c0ab009a0b8c16584df15c52e962a6854b1749392e0a78d269273498449c490192d20dac4804e478e7e1cd43694e45a1e64384792816121c932fe4c0843a931310dc4c4843a97ef12348a74bf395522fd41668c0e95c32fdc5708cbf05a24fb256ecadd17e5390e52f845f1b01145e28b94e71f1d195e35c915514ea113c32b4e3b89e627da4ecc76913b12f0e46c93ec97272e145e1831f172535060358f3693831b344e04cf18b0a183a61bcbb708a2289260ecb5b189a18dc6024a2d945a30dc22f8a2c945730b422f8a2a975b30746a585d11a912e9e5d6844f174d29ae53594348caf2c145ca8d4119e206dc07b85550cad38e612883130e7e2e6271bc5af0e2e16ac3084a7783d2009a229c5d114ee114c6cb4e358026486a719d0f51f1a12a487748c587a6202a025c60b0095125e24b88c49c631bacaf9489f803a227a270c1bf09c1385e70b93ae8807170c8c943ab8756100a6fdc7371bf52d9e1968b6693f30ccc4fc4e2f8c86230a69ec0b3019d0fee2f683fa8f3306ec8ed47518ed61d42325c64b1a791bce02f879880e71bcc03947618a3e10ac2c183fd0042161424041a183b60682270c4e10ec112e60e084b89c5b494c96a457b869a15ea48ec91d1b811eb635087ac8bb307e42ec486fa8da21ba715d087226241ec047913c9c5302f4060494f8802253a65dd3472242106c7a44b0b96163f8a593cb27086d2b7665d8adc9c4b46046924e2385ae0b745844e2189de0dea4f2c2e3158d27564f281d5056d101620289d4934312444d0911a9c3b0b9c5a74e1b8b1600648df4e19988630441738aaa9c2f0f54aa24e1585ca0b8c5954e138e862f7a708c64d2752474244ad46d1129383e1708d389c1b0b6c16c8b34987f30fc706841f1e2d382e07380c097ef2fdc5554add95f60b2c56e4ae185c60b2c5704ce9803a21d25d7cbaf19d137f66fe8e0a9c1b30fc8564c8399062c224d8c9b1156937f66fe8337063a3022705cb5f1c962d3a704c1b91c0f1d6c94b4e0394d240626c5c59f09ad349e04a821299d333a45c7832b1a4d12ae90684ab24a21dd2637c59f097e018a586c1b30b3927566c58c6f13a929d66988d2915fa2e443ac92b090ab137453a8b0d1a9e21545ce4e018d2a57624cdc99b01a518de1958636875b3fcc1d6933e9bf7075439f89790305276644c89d90e22034a1fcc09707f137e63cf91be9beb19041494def821255824e7c151139d37b665b83dc9bd70b5c1728ca29bd31bbc069490b838e032c03b80791215379608181050055378eb0e8ea0939f069c3e9814f139d222600e88889bc33ff46efd01d03f63a5a6eecddd1d9207d48384ddd83f607dc7554ddb9ffa3f240fb901c87f710b41fd46ad869a1ab21dccec907723b0a6ecc5290a4643c26ebc1a311f215e41494dc79c06382c0fa8dc69bab00ec9f54dd1833e0f726e5d34308fe27426e4c1db03da068670181a09b7b11b465b932694d729ac57c82e5162936ee2d289109b1731bc7974d859e0208547ee4c27984e154c5a84d83803a061c0c4803b113932961cd839d12ed23aeaa490ef11d632926bfcf09042a3f92479c53b11e500d6248803496af4cd45ab4b758346026c30b47d5806e4b7c3ea4b6993de2da419a8b748dfb068c37e864b057d35f604b89209af722742bc4d6b864e2da25c0c31b06662e026abc251061d35360f985029a8f0a4c23f81bc93831b1c4e04d3d8616039c1334b6786360ccc5b34d358b5e19da699cb591f4d143687385510a1a12ac61546fd82b2055c37e4d25869a185c01580c101ce0afa68fcfd719ff08547fe4cf59bae38d410a8e2899db25c40604ce79e322d642304c77a04a31dc77f4cd585263a2c1334cc58aa62e7a641cc1b05a2331262bd4e50f392c0e3ac920896032c0c5808b091bf22a22624c8212b3127062d588d2833f20840cf89c0882f31242748ab4880b107c20284171e5130ae68f88e901892d4e06b8108924306a449049ad83ba0892470c54d0a962d7a2a8c55111c113de27b8b530a922d5a27bc54d18550ece1d989ad22020ed488f43b3877e0ecc27b4a65983a299462b4425884a4e9c0134b07a4a6320c16b82df160d320e6418ca2996300f497a4c9f877e469a644c69d0b91264e34e899299070ba41728ac498ef40946764c3f882e106c78e4c3d9b1a31da3f1c1190fc50e2e2d8838a983f1594ab64bc9869603025b6c01d16d92eae5d583cd078642ba5d5ceb307823aea3e4c7c91b052e6615e937d057d2e2e0a082fa852f0a5c1794b718daa4d7c36d4b6d802e1c82488c1f912212d8e210816093e727d44f98077113d2cc62c0858d0ced2c9e1ff852708752c7604b843307fd0ede1db9037079a3a6a1dbc3b5076e3a92462c03111892c6617482e3172d2c2e7e69033011e40fa53dd015011e404a53cc4010ff929ce30b82f8902f103c21e881694d70ba41718d188807100c047c5e7011e10f48c7840e94cb07746634a5d93ea175252bc5f7041927d64fa89f916fa0ca45cc4a4faa862d62405cdc116b111860628c7a82c310f40b0880b08c1)) (q (ReplayFast.packedGroup 6 0x15c066889f07f20bb48bf866b0ce212cc65880cb07aa261411f94c5047225d44a78c950876122c6ba4c958aca394c1264815848e20541798057019a01e400e8c9512160484704c10d113d32561ea83f91c8e0db440a82f313660074259823f00f203340658cb100ae03f464a82a308220c4452e4c9584723e4451f8099129e128421b8a3898fb128451c4815848e0fe4176917f07aa0db465884b30196033403c823f04720f541b690a505da391c2da80570eea00ac1048099012a226421b8913102922f67ce8f0a902b2484060839b099a009c3278283037a35d23bac0d701c60a4a259c3f907aa007425982f30d2e1dd436685af1642204611f8e8513a51dd61fc84b305e61a5c1238079019a032c00e85fb07aa32c402b82c106da391c35a823f1e6e204415482a308221dd44858311094231f45b390df0fed204611c8a3f11791fde63f8c73195a2dbc19786e30aa63822259c3f9096619cc36386cd0ce2274a259c3f905da091c03c83d5075212ca331c815206112ce1b6917f0196007411f82390bde3a6402b80cb019a45fc1b6823f047220442008e47017e00743528cb10b421614413829301ae00ac04a95c10af212cc25784cd010e0a4c13484b502be198c3fb90312aea3d023fbc7f7102b40a424490268fef127c24990468cc7198c81883750faa1fcc7a195971e29198e3319027102a3fc2331c3750faa1fdc42c866326b618cc789486990d21fe41ba9010904f038c4134811ab8239b2250cffb102111865648c9509d21182245c4a12ba63d6c24590268943574c25084871ec136a60558335238e36a240ad365102a4d6a7cec62b1e1927967ac84a1202124d65ac8d1d2afa4fba37ec7170e2226e227ac2a501c60a9c060802b0b561bf406943f985f20f546588057047e091c10f80cb019a01e40ba83f909ea279421b8f9d047202648f6861712693e7610f81750e8e531469281290bad279611f824705f60be47ce8f3713ca0a0c7d44f9d843e05d44e281411cb6506462a823893cb08fc10f8175048e0bec17c89e504721d1ca3894c51a4a1614aea81292342220424049e5a7b628fc2d7829289eb0fe411f821f02ea091c03c80cd01960bec17c8cb100ae251c15480c112162d4c2138437012e00ac0d98e16884f0a8cab085af084e535402544278ede274a1fcc23f043e05d41238079019a032c17d82f91962015c16080651f4a109c1fc80ef01ae0a0c015846d298a08e404c89131b1227921fcc4271f4a08fc1238079019a032c17d82f907aa32c402b83f9113e087c0ba8141047228fc23684f529aa068c090861723fe2d6404c80250ac6154482843f9913e08fc10f8175048e0be416083f9298a08e451f84f50c2e081404c8f9c89eb4cf4a4643f9abaa04a4236802b018228fc44083f8884f3e9411f8247019a032c17c8cb105520304113821f02ea01e402b843307aa0fe61fc93ef1226109ca8584f50f913e9611f821f02ea091c03c80cd01960bec17c83d51962015c30981411f4a08e44458581147e3ea6236948c947f0a940718a3f01813e9617c823f048e032c06682fb043e05d403c80570552395c4858b529f3b244c7ce4fa38346544a7cecd891f393e8682a821b1e0d3e7e8e484bc9f3b2ebc80c4f97823642127cac62b102d3e4e21985369427284c22f95b29f231a5c6924f898d9234941794bf3a522113c5f94d87a61e099a5eccca31b0e328c5ec82d515393dee96785029ef30994a4384189eeb29fc2288d9e926b24d40154e0b8056038e0718e0a9ee3133426183d892c352ec4b04f6f9c6e184a7a2d1a107aa4c9a79ece5b0c2526864c987f08f03110c3c0477583aa0aa4399473d8e961cf436d44ab89561dd425489a09e731a5c3694f29985e2a9a78eca9f05862a8a1d6c3ad132d361e1748d869e2f2f7c1708aa497df0b745f74ef38b5e16ac388860e9ddf31142798ab49417282c2748a3c9ddb2b442748cae9d6707a41b54c7b9d6631ea6e7c5f107ed356e6e785932b4d14ae2958b0c961f2c3c6ad84e90fc53b9e93691d098f72b241718c7a9793530c3218bad81ce038c5e482608b9f173c5d64ee38dba0132767c5f107f93b2e1628ae69d93494c1638bfa9d871da47434ebb85ba0b5c1628ad89d6b1da436a4b9f961e322c07a8b9e960b2bf42278b049d670b7416b8afa9bd31dac6f4487782aa21dc35a4eaf8cfe17d6a4383c48be317c42fa4ead977e117c51043ffab420ffa513ca2708be2fa2755d5cf2b753a9623a95ba9867238c61983928f573fac3d5844b165121de2d988769af3031463f4ca7994e2dbc6558acd18fe04643b183332075351628f847c8f7b1ef453184511af13266adb901c992311546a24a399922113c64c4a339466117c2278a389c2704f40e0947499432f8c2278be8993b111c65049e59a3a568c9f747439c261d0c4f28c788fc7358c68a8d5b19162c3c19887e2960f32742278caa94072c1c5018ea505ce5212752d5e318313a6e4d982f29d333a149ed4e8b8e26391a743c39313553a1623c886d13b1321600e811c94330cfc1998c848d5b1ab40ec846c942728642278a129cf717dc2f989749ce70b749f64d8785a62b02590c34d0d2e16aa25ccb210972361a736c6130ed238dc3694425a49e1092734c76912a9399e3b4872293730d344dc4ae985c60b2c5744e63a852) (q (ReplayFast.packedGroup 6 0x1e14944425b80ee0fdc06580cd00f2007400182f3147e03f425082fb0d2e096c16080c102520cbc51c891307ae3b6420dc4571dd90cbe2508065086e0f5c35a8e470da60c4c3a98b0708364064197936f25622b1220dcb07049f4f4c2798137889e2b2a001c3f7003a096c03c8077019a032c05f83f907521dd401580950132030400182f902520aa42818b591db204dc82a821b203104de7a48f4708c23cea001c41b111201e403b80cd113e0a0c07783f7003a032c3ba802b012a030408983f90132021c134825b017e0ea416080650d4a0bb46eb84af09fe1a54a97823f044e000c3698753026d000e0af8401176618bc1278003203a407c80a90131f2a3f22001c21b0005093e45e8ef51e02205c7814003a0723f4c8318ff920be3c348d885a5100e200c3e5878f10b2029432f80030652093a09bcd1d27de06fc966813688c33cd47ca8f108837033406583f700f201dc1fc84f5003a1dd4015809501820bb46eb84ff2a5e08fc10293772a710fde03c8077019a032c230889f01ae043412d80cb003a01dc03c8461113a033444f80d70056026c4858889047e0fe414183f705f20ab409482a91a8a08e43a0864f10da4e5c444807900ee033444f80ef05820194298841a87ef007403b807908c22274066889f0196035c015809b11120fe411f82ed0972143428b952f0a3e0fdc298c42b07b1118612d823f003a0fe423082fb05e61a5c29887690e421d0435a87cf07ae46ea298c46101960334179825b047e007403c80770b6a00ac29880970bae0a941878a5c8b6b03f407181b301da054c52e4461847e01e406680cb0eea118417c85b5028237bc11c45b588c20be403c801d019603343ba825b047e0fe432b83d70b6a0424ab0829304720954436465780f201dc00e802b047e0334065865705f2370411f82c100ca14c42eb82a5052603bc20d45318a62026a32bc2f9003a0424ab0829304720a9412a886d0bae0dfc21b4461819603343ba825b00f20bb423089392a71118606580cd0eea096c03c807708c20f5c27f850d1226042421b8d750526093423f84aa88c30bb406580cd0eea0fe412d807900ee042414986570d2a118446194288caf0bb400e877500562484298c15714b9145e2c584b3a42612f212dc25b00f201dc06680cb07f2007444f88891216227406b94050056145c20885ef047e08ac10284b305f20bec1568f3d1cb622d49ed876f12d912ce06b801d096613fc96482ed0af1145e03c8077003a0334065825b113e035c0158889280a227448583f9013610bc1ec92c90a1a0be41568f3c8a1b13fc25c425b80f201dc06680cb07f20ea4160801d04b610442f7823f045613d4259836b07ae13fc3648969128616144c285172332184c2be86f10dde046c0108095096a248428684ab05da3cfa28bc0cb019a13d411f86c909ba104400e85fb058201943d4860b05e602147c48a3f0132081425084350fee14e44f9865689eb007417c82fb147e1dd4a9c44b387b20dac2d8894284b7007403c8077019a032c1fc825b05f20bec3ba802b096604a47a28e5d1102546414944b380f2032c066825b05f61dd417c81092ac212cc27a8612896701e406580cd04b60bec3ba82f90212558427a8503096513d60a095468967100406583f900f201dc00e80cd04b60bec3ba802b05f2042414982a50182025c440847f04a255841d482c109661ae4298441b926a34743af876527ed096e00e85fb00f201dc06680cb07f20ea420d83d70b62391c1b684f510a21ff4200842d0cba0bcc07e839313662dd43a980c10866119c12d82f30582019429882a309421fdc40a851711d52056197936f25622c02298c5310e6740642b6901a8cbb106c2d8807907f2032c00e83d709ea0db403b80cd05da1dd4015810912420a4c0ab847104ce1da44124531a98201945e685311c56113c5498a75292e55f43f6816f10862eeca178bb08a632f0ca738e3b0a9a417227ac69500ea1cac43b94f28837007403c8077019a032c1fc82c100ca08fc27a861308521da41ec84dd09fe1b2420d89850b561c8c30887410b0208e490982a905460bb439984a10956329a27ac23f07f21a9400e807900ee033406583a9080214c427f86d10d921ea4179808509ea1bfc30587cf0e82554c436947d0e4618bc2ac95050cba300c982465d9e7e40848088d8d10d219723e7ceb3023913d6179801d13a612cc2c28435130a12ac58384a1054a0a8c27a85d711211ea600e82ed0eea12e4a4f802b086a220472d85648a630fe41ec4461aa5e37049d9864d05260bca20dc01d058214e42b38e5b0ac60bcc04292990866030415284a108c214c477e841b202114c622b8c748973007417687751afa00aa259c01d085e1594219809b018200ac30b877505e50fe612383f9102a0f5402b80cb019a01e472982f3096604a48d087cf018206cc2198eaa89670334065881500ae12cc03c889f01ae1ea2259ce5305e601e406680cb00ae08fca6290a5244e08e451f881507f2015c11f94c512ea032c8528e53019a03f4179807909660f5465883910582019411c8f910042026404a894f086e28e44af853108c638c425c89ef14d34074315901e92bf3a2c64a45318a621544230902b1856257c8af8a689ca7032c40a83f905da45fc00e8e530736234c73d84bd047d394e03c88150512) (ReplayFast.packedGroup 6 0x1d0c2e5ce8f23d22092277c84709de172a423c2c505ba0b5c74795cd23d22094327cad91366193a412c76d25ca08ec6e4464f9c460cec6f042c78c9e1d0c5ef8aa5058e4b945f8464f8c9e116c5f4464f8c9e205622d8ab08c9f0b1c16c864f25ca116c5fc48119d2a0f3c80545d3a4a60b7c58a8b410ba6414a401cf1718491fde3b682468fc72a942798c208f9f2a941638bf08f531ea42728ace8f5313ac1688c6c8f1f0b741628adb09ca2b8a30cc6191d411e1605b8d8e8eeb039c18a476f98ce2b1c1688bde8df3038c1324605986239aa2dad25305be3b2a294cec52021149e1888313040a211a1d0c4112831000e001824d869e08fa110c6970b69000e0018083019a2c6c8e78789044232c401e8389217200ac71381a9049a0be42938dc10741149e282846d264e3764a8c424d8006020c06691cf0f122c6c110803d005606a4029838d0b0a389c85c824d0d2e0bb415f8265060e2ee2126c003010603348e787891636088401e802b03520e342d985831c4e08fc06582f3049a0db4723823904220c1c7688dd5052509360018083019a473c3c48b1b044200f401581a900a60e342c2838919621b2412684db1bb21202126c0030a010886001824d05f20bec1108509010635843c4850d0cbe3e9a1d0cb3b0a19088612682f90006020c06680cb074214246b082210c0a14a409485271b8114a69bd85288c0b020c0668b1b239e1e240d88dd502fa1c9a294ccbb076654f40de8467130e3242110c00301060bec0a082f9047e032c8e782212ac20a4c11c82510235088617d82f9010608fc06591cf0f1208821d0c24d05f2000c04180cd01960e845de897b0a524dec09484d701821dbc295452980060e8412682f90a0a131c293c97b177a020c11f80cb239e39949d7858b17323c82292c129264e030424084278a4614a421a43a18006020c12682fb05f2033458d91cf0f120b0403285091ac237041d9953d1a8e03bc0d88dd502a2109a110c03b050639446ea8a7304423e5a126c003010608fc0658b1b239e1e241d086cd049a0bcc964852512f625d41e28e650b02162c0f4867f04721bc410845258d9e1b3429286c71b820ecc9cf953d1f6e149c334866f0b6b21b43e745278c0a0eb44ba822b171114962d78b211d0a1c12126c00301060e8436786cd0d8e08fc8e787890ce60a24338866b0b6a21b44ba824d075b10ec21b852511c50e860018b1b07424b2417991cf0a4e0eb43b48721115a1bac3788c3304ca10dc4898c7c875b149c0018b1b07424b241798083019a032c8e783ad1772093421b85f926f62c9c4e643ada5922ee44a78c91087610dc4c493fd264e156c28083ac8a4f0e84179869700062c6c9648083047e033406591cf0a4e1be43ba897b136615f411c86ef0de20aa4afd80c08eeb1da434b86b50a0204a499380c11c2214ac11782be8df3046c11586f11365149e0018f371cca000c35c861316360e8496491cf0a4e307c3ba86f902351dd694c82650ae71284449452785e62c6c9648083031222dc5d993270a0206f42b943a18eea000c04180cd1636473c3c483a1052606c46ea817d077f10ec1df43a18eea0bb4001808316360a0c49c83a1049b09341dfc41d19210e860018083239e2c6c06580cd05da1dd414189390f0a10ec21b89810aca149c3c783a1037a54f449383be8f1f000c041823f05da1dd48e78b1b0196033414189390f0a10ec4c08c95086e159429389210f1e1a543c484d3237624041158bb88f1f1a548bf822f12d2134a3c2ccd51cde06242c98b2704991dd6001823f0eea0bb404180cd01962c6c8e7878902821e1414981b11ca2375411c814f02351e163b4926108e2060c06982390d2a0c1c49047758006020c0668b1b239e1e243098775052606c46ea815102fa55b23bac00301061ae41768f37019a2c6c8e7828319aa099c73286f98c2608fc60f86fb253208ac4b483b3122e437ca9e46b98b2633c228fc51f17264eb469d464f88b6305a1d6c43b0a720b040328cbf0aca46840de8527161e03049bd864f054a0eb2327cd790b9713e456645918f5603d470f43bf8b220efc8b245738bf60b0403283b30fc6358c6458d151aba0cc42b685732345109e2138af91a2e346c3ab854b1c25109e062853b0a9635ba1fcc2271771000e00183f9048e032c06680790c9e0be417d8285084e08fc20885cb07b216cc35c85b3003a197c03c8a79075223143ba46b9803a1be410286b88eeb02fc8f6905320aa3c1c315821b1c89172e32782f900060bec14284270822172a35cc9791c49197e2d785ef27b6259437e44279772000c32795db05f60be41238077019616bc11f896504720aac2138e568c9f193c11f465d960e14ec47646579fb229ec7e4464f80060fe436783d90b661b34363821f02ea193c73d822b0822172448c464f80061b3436786c707f20f642d9821f02ea2ee42dac5ab102114c68cc8bb8883b3d3420e451f9a122e4a20ec41d224a1084797450d9f42406227acf75089e117c53740038006091a25cd21d08c300ec0bf817d0c890fde34a81410ed2226c069432f89fe370212dd3d311b22352090c4ff00e9000e03c8077019a032c00e83f700060bec1798697147e0cbc06086170132000c1798079003a0334065807707ee0bec34b8a3f065e03040908e0904b50cbe0d182bf044e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c44fa4137866a0c6c57b40e5826a18ec05586471d1e1adc021866b104a45fc09b86950f1e01d4a1480e51c5e0a2a09bce4d0b961b6a055c6b70c7604d402182871bc204dc8d48b590ce24b940558da905c60cd426f8b3c826f04d435b8e8f00860a1c31d8137096221845ac85b3007e1e3c9d9945f26f104de02186b7026a3a3c8bf863b104a378414391e90ce20c4409b83df14e20cd419f832910e6074479b85cc90e7388405590cf170904deaf68e8f003a00fc8c481370b991ade02186b70529211e0f78de88d6f04d47478847003a1b6431d81350086378414682510d661adc5ac8dc10f1e550c03094a703de54641168873020a2514abc4873a9f610cc0e481ac8d6f48bc1718afe8d671acc35b9060908f04d44238e8e90d3135c5ac48478086211c14a4859a40206648f84847a2fe1b6442383df1ac1211e31d882500860a3436c8861007e2d64ab1878f0a264ddc39a930e904b089c724481595b60b4c58a481181a6177c3514803801e51da3f1c97905711b6e9f684df0db51dbe120958b047d1cf611f8247016e08e236dca1708be2ce2162c2c5201918ee09a863b026a3a3c39e85af0db6104411393db1aee090239ec1351d1e010c14686db0bde22141138873003209440f546db9bc23bec10a8fd68d1b038c133463ba01a555c6f044b19ac22d641ef91a922fd0b1e1c08040858b555c7fe41378db219ac33895ed0c26183c79b85ed08620e041f080612a8a45fc4bb944b1c9d04d64678043026e4c3436c86510ce2013477786950c021b6c3b6813515562a8c2a58359066a50ca09ac6711dde13cc09a813315c23044afb91a9066a509c741413780861b643288671009a4c3434a86db0eda3bbc258863b1545010e1628043026e2b42021c043058a328c163925309f6401a164c8a907c50b161638043058a0b2492982df16810b2616280432432401a162c2c7059227fc02182c70592494c16f82c515ce280c346823b149d1a3692982df08be286a327d45f048d0b2616382c90ba2402a164d0070592010c346864f1eae1cf4123823f016e34b48b88a968e7b517c54b8d2d1ead193e327868d968a4f0433c900f0cb62cd2164c68d0592193e042945f0c9d1cbe5119162859313ec164464f848e18fe11f85d3838e02dc06742c989e6010c6da833b1ff90b1e02182c92bae0b1caeb844f17c5120e30081c10ebe154c239833f287e2c0c42086b10e5e53c2163c0430592280c16384831566174ca2f8a81067240622e9ca010676180432a90f50cf243ca241c0430592280c16382e10906517c5ae833901ea02147c6448385c2280419d86011322310a164d007058f010c4674217842e2acc1648a9e842f0b8476440438086328410b91e92b9a010c2e982c713661ea4a2f808509062aac540833901f63e32241c9b30f52517c0428646858f174c10b86d900860b1c39e876f15622a8c55a86010906266429c8553155e193c31f8a808edf0b6460b8c1b0c020cec3b7473d8db21cf4ae682c70eda0f14327d5a907c5174e80382178086085c3274417840e08fa10bc2c700861b642e98651082e1f8c4018ab115462ad419683590fce219c10b480385b218ee2798c108ba71da477144178db2194402188030c76200c021930d09e61b643288043058e105c40885d30c0231122e9c6950db23af4098823f048e3e1410f80bf0ba641ac482927507021dda408c7050db1200e02182c70fc71db477147cf847209023d4cbef1e391dbe4c88c108e8708aca57464f953a13cc5f2463b95622a8c2588ab4882f277c258841680870b1c0218e8f25964b9411f82271f4d01b675d806d158a0b2c560406d85c60b44632404380860b1c972806c8b9b28ec14c42d7889e2b7a021c0432b9a47a416b85cd158a0b2c56089b315aa0cd46f042d7808647a4ae682d7058a0b7432745cd85c65102258d1b70fce219c19a82178ada38fa0e8d17f268a01d2036d2cb1d1d010e163876f0db2371c74a801d00860904123876d2b9a47a4747900b25ca1b7436d83c5044e3a1c8bf8fd70036499480081d1273e098c2d983650b7240147f68899287a12c431d85dd0ffe2ce42e6857e80871b6474a8dc70ede0b1c1d480bf2b9a47a4747900b0e863d5c01882170dba0e4c743917f0086006c800806d273e1e0c80287732879085e2e58e8f08221da43828fd7201a085c6f0476f858e1a343a1ce8f0ba70f841f188a92a8913be4ff9006858f0b1c27795150ba6205483345d3aa2a200c80344ef858e13bc2e988ff13fd174e6b085d289df2ddc163c4ef058d120e196922a858f0b1c3a192e50ede1f3c16282dd15b50b1e80388110fc61b6416385392b9a47a474787a90ca2191c2418b130eda1da457c8c8f162e0714a6592951c7d1ea67478dc7010a37840be958502fe1e7c7618c8e858f0b1c41287a91ac227fc40ac81508b638b2412c2c70f52200e4019253162a0b7c56347a9858e2dda3c7d1a122fe134c26a85c526890b1e163878f200d120e563873d23d2573436d83c507263a1c0d0869515b607b48bf801b1622089c80094c309623fb4802824b09062744576478f858e15b480444ef858e419c1638810849b0d2412642c7858e27fc16384ef0e864b943c7876e89df0b1c2778825048e1db497286db0d2a1ea2412c2470f1f1db497286db0d2a1e3a277c9ff09de) (ReplayFast.packedGroup 6 0x13945d084e915152dd602a807e846708cc0f54b579b1a40c42d2902c96ab07246c14b458696097a59ec4330f0d2ce625a93b31b152cd61b58c84964711ac0c04adb95b60f041e18ee895fb2bf40c44a7994f20bda460c8c104c1114e22985a896433ab461b85d10cc123864708b56962f4c9c7738f7a962b072444f4b1189f6328a587c1051af52c264d0899a957b139c27d8abc8d7b1d7c35e4b0385065492580c25904252bfe37e82f895fb043406e818695f31c540544af79cb61c6c4ef4aed9526200a574cd5519212b9e2fa867c95c71e7c1548e288f7b12fc913445988b21ef2435c1a5033a0602049c09310d52976472810d0c2e037c15f49f7854a0a9c52e87d3018109ce504827313ee3f140fc8ff695b73b5c1e6912895b335cc56ac44f1ab1139627c84e51521195627a865514d929d653a80d2959f45846a44acb84ba490a564cd85202511c60718470958b1ce42e441958e6e065250fc44f143d2b0630f861d17a52aae4ef84d6946b117c51a4a99a08e124c82b407380e6097a54bcff71f8a07e47494a9382fe05f40604a7b88da285c8d04a798a0611b450b932694eb06843144a738136167a538c293102606f20f7d17f03de26e2537c5490a76348252ec0c106161be2527c6ef2c0126863a089a093ff293c4ff8a5c9417282ca844a6b9cea542252fc0c71df906361f6920a815302a40c64a5da56a40c2527d05d254a40aa180c30121f12666656853f19511296654853d192502a60548a4f094a2662527c0a917ee448a520c53b0a9632ca51fc5490a76325a510c737144128ee17c8a23a3422d62324d2992a3219220c6ce89031a449c24391508c930c4418786492751192e9c5864a8bb71bc42ed4a218e7e1d1c4cd4a1b8506204c255452b996e07b44dd94f50b8a068c0d2852b09b5285ea8c929923a1192e0f689bb0c960682505c9ff256a2826754906103f23f524ffc4a5091a413a4fbcea904e63a4a4f9cf6704fa41823b7c47b290e1dba4f5c2f10005277e39f87470e96266a41ac5ed106927465d6826293630bac0014999891e444a409c81326ed26462ef8026931b406c7ac816d1df9261ea8c8df50901260e1b688ef0941260622f84df09e6285a4bdd3d308be282a4b6d17f07b1259e73b81fb1e15257e1728a968db7385469782e90db5255e0fd90588cc3198488b8faf09263e623c8c0950f211b5e2fb83090dae11c23c3c8a10a6d196632c917d1945125624a898280031e1c0004495892a3b6c79949459702541c5c7427b8c0e34ac013426f928a09ec1378f76928b3e3c136909092734ddc37d9518926b1fc439042cf998e34441678d4a92171534062474d81221d32475c90b11d62a22485c33312cd125e35885a5092d240600989be9023131440847bf8f7e1f0c3cd81970276050c91248ff84aa1f8a47cc335261523ae19a8a9891c707fc93b48d593d60f1a462c94f178122f6284804291770ae415b8979035617b45ba48b583562dd2457cb5d05aa2d2a456cb55067e30ea41cc83917d5211e4238c1b065a2faa448cc2f1e522b2416f8b2290e721cc430487789824a32439ccb90a05216647c877e90af1cfc2e4484786760cd45ee41c3838606ec50445b5867e0ca45a64217842e16d45ec4839867e2d223fcd0011fae3f1c04790028f931f2427984f116451ed645d90c28f53386442b93ed05d234e23b7c3ed08f51b6e70a8afc878f0a349c88294842f085c5ec437b801e0e9216dc3c718162f7c16d8c2484eb0dec13a406d80da1ea49ab46b789e2328a226c44d13ee2c2418e8af68c8f320c57489b0813f191c051809f1441191e5d4809d14bd18662678984873f4ebc1cf460581c6098a301cef301a517360f3823e89630e7403143c79bd6346416f8c788413082411c4169a42a0e441f040aba44e263425e4043878e02ac0218169096216c436c86710b9905a602180ab02d20f1c36c86712bda17369ed8fa686fb33742278cd282d302ac02186b7078e1a9405580430db219c41be876f02d2087c301437d8c323adc86590cd20d242ac2dd860508020df21e3c0ab0086173405583c709de12c42d8801d1f4e401c2f793db145a35dca7288610b7b25e415e43c780860f1c09a80ab1f4d0f1e05592f7078d0e7e65c839f1aca170c15e440da5fe3e9a1e3c5bd008602ac25883c70c323e9c20685ef047608341f1807d0b9516f6120821f015616f22ecc88b28ce08e22ded0531e0e3a8481481e31f990f1e30c8eb721963c6c83490ab008a169c1e381e3043e090411f80bf1aee3b34200861283c7078c2de87b5013e3a72206c3e314d505a6a90950b0bb2255c8298ea10c8e087c1e381692b5a103235bc1352a15180e45786028bb317648298ea1078e191a301d1591dca44847a4907d0b4e05a404f85bc8bb3548482989571d4217640f187b50ff2191c30188388c8f3cb410d90d882d305a441c46198c3254d22e5c5cb154918ee16882e9199d173609a8fa68b972fc416a8c24896302ac2864135844e209411f807d041a386c10540e58b9a374a055c0e516b2358405586b70c7604d412680431d1e191c3c784b123521a846e094432a3237842e593ed108e13c45a2832915e9172e57f82e5245d12c6430882522fe0f7c2d9937910b24ddc14540e58d6e010c33891e9026a03949728697048e08fc05b8de11482)) (q (ReplayFast.packedGroup 6 0x3e9c186c56d115d052e0de8247061a12e41ae8063121e052c90e83e2829706f412384b906ba0c34120822b0bde498c0a582eb06be1164126829313e21b5c5888471040a0c1c06086190fbd0c3618b830d00c60f7c90e8fa71cfe233a1efc4b9048e052c175806314e216a218bc4b9048e052c175835f049a018c8bf926510320f7c4d58f371c6a48d418b430d8972091c0a5835d00c609040de801d22a6580c0c491730f4a2df446f92650d1e1d1c4348fa68297091c25c835d06be018c120824d05ee19842f79263044e08ac1868b5902950c36aea830d083211b20a5c2410cc208ac11385ef24c6052c04284b905ee091c1ae824d037a018c22c8ba11186182c0ca8de9123a119c054836e91872e8480c896f16dd19860a580850972018c17b866114f634ca330c2f70546128435b8fa68297091c0de866109720bdc123845900c6090412681bd003a052c53d8b5917862e84519414b86ba0d7c11682ab055208bc060814b11861ae44e7490fa552061c0a6811a9187182c615872323ba1fc225cc0630086091c0de84b9052a48dc01d807b00a64874a2f851325521ae439b8bbc8973018c12089510d6e3e9c113900706c6289a0dec4590862018c5e1890f048e018c1a484b905d60d741af8459085e10c4149898b11861564a8c81bd0b51230e79b86b90aca0f8c1ec948d28b638d446182670d46132c946498b8abe1ae45ec44b9808612e414a490f88b209040318247086228cc4a8835d05ee2f0c5d084a10b52243c522495180860f9c13c46a38e862c422d4c5a908be262a1bec37d200d19860c492a911ca046a32ad26d0dde4b9c08d462f84f22cfc8b1445384f245bc8b1440f9f0219840fb8f6c80c7091c031865508b2007420785b108620f5c1e88381085a140cab182eb08a6175c5c484db032a28b408584f50aa62542229c13517ee4f6a207c241048e0d24031865508b20ea400e840f0c161dac50f860b0c121bfc0858a2d04d2100400e87150ab2140c4cd822f045621b43178e7f1c6a487429489872a3e30f42298fc11e1e05ac810440f88b219545368063021628b412383a91e6e1ae427a833f14e6516c71a83d5081e55b459082eb1cc20d7c1a486a311852c8614a92371bb5103e5ab8349080210bc59082eb06be484c81090112026194c1ba87f30ee6103c3518e60881f199c20790149643487414a4a7387ba55046f080612b3d287e3a88e8d032a1c8c6f487f1086a55b48f680110042516c34785c707b9254645781352a11150e1748542915f35fc80d4897915e2a022ebc1a3035629ca0c2ce8d28e1042e61b845f143e30da031c2470392140c32a84dd08b200742eb82eb112e10c41eb83d107021e940c4916b22e6580c5be806311be076c26d819514da28b427a875f0216194c754905d030a3c3a085c10b14d9225e32a82470a06175c17581c90692116444b87a5086a061c2f695ea912f116400e855f0d722f644a8889704812836abb8e968baf195422c801d28be144c14a8f3704821cdc08188970bae16c421883d104f628322ebc1c9069225443d29173086a175cab64b17a36246b4adf4a0da2e6237c26d48f78c12009a1beca0d08be23da085d3ed08a6042c1be4a6b9d1e28b232acc1105ee091c1a48459003a30bc28180850d4230c432a860b1d1a1dac6f487230fe20e6c7bd8c208cab30c4617808518220bdc12384590caa0f442168b171841195651980850a060bdc25082a304820d745368655145a243c8108b211e8a29aa618cc1105ee140c6178085048e11642188c310ab228cc28184a1054654647a28a2d14da2c8419c9540986311642188a33010a0bdc25082a304820d744878a2d14da13d47a28b21067a5502617cc1105ee091c1a484590392140c617818922d61e9447280d7260255b246fd2230d721dac46f4c2f82520d2422c855f0ab61ae461788e524461184549932700b602f4519822d0caa28245164c2f83921cec98f8265184312845194c11848e30442818c21069206248b592a90392517c28988e50236035c79b86b904821ce411c810d04ca003c8d481f098570d2474687510ed61062608c2470a063044610c08504f228ca608c45908620d241208a3304f211844a88c0b945a08b47474b6f96de0cfc6564b7d913a061a5b3c33916ce0c845be41e39e4e3b1c86d906f03c643da3bac43523da02649a1910e84c3098c3ba826097ef0d243048e8d0ed62c2258bcb170a052fbe06d84da97d7459c8594be3a352140a4a8c46112a22a4a5efc8b505752f7624f95648eff17bca40929a8d4709041ae822b04522c4423886a309921dfa5ecd31f19a92c4636b80d2959b004497f4a3f96920c9c5ed447baa3211ec240846d045a06ca50bc5ef2536363c3029480838707040e140e784c6098407391f0939b2d9c6b58c70921f0d3450b847f1c2208a44e64237846e363a252ca3f09491ade35b8b11159909e65ec8279121e3d6213cc27904ee3daa5eccffd201e09f47ab49df8e6e277a5e6cded1d1d2f0e1ec83e300ae48d25dec2bd078d2eee1178e8e975b267418a426f84de3dfa5d4c0e304bd2e8680c94591ec5138e2788c4709c62aca139c2732a812e661cd84d2972747249138238971f004c01f94dc97134ecc409c813052506160638184970b26c417c4b81829a026a5bbd30f291128d651a8c8c89cb) (q (ReplayFast.packedGroup 6 0xe145028fa6992300ec11d8011001e324264acc8f007608ec008800f0a123246177857783d615dcaa04c8f807600fc1ee4c7b85de000a606d3ef05c634725f0c76d047d2a9e63d8c0d154e0b645f04c8b9972099a2bac1c102721e6c41f8575036a1d8c626462f84d218ba642c7ab2a020b34641c8f5199123f634a88fc98fb020c021405f898e017a63ac55f0311228626988a10b3931ce76f80c31cf9287617c8a1d04cd31c615581ec94eb0bc42844a0d941a39da46fc79f128d21a615482ab018221a453a440391be100c58841e185560782637c6a32b8d31b603791fb279d31a6a118d5097072e0c4b04c678bee083a632c1c7030e040c0828a9898a331449958e5e98a33e34792816d21dd310e00e86b51c8e236c49b45db8ed251ac2ed89368f0701bca9b87829813302476c4b7388ae2dca48ec91d115d2e5e5ab8b971f92011474b4c3d8a060e742844b979d8240447668e9696d33cdc9ed8b688e031c046b1401f838e007a50fca1f1a860cfc5cb4c378896366a330c5bf238104ae330802a80bf017c09549118c562442619c02104ae046a618cfa309fa30be7d1825881930a940644c2b88da04a4064c0c901812e0e2278c2b17060c6c5c84c2b864e0ccc675412d8e163cdc0964c218a06531c2844c1189862612012c57d0ac613040124c09ab5a542a5ecccef1ff92a666748a928cc72f6454c866297ef111c6ca4bf58aca23242b34bef90f208e25efcd8f2b8a13f25eed0530c56415248cc6d92bb219fa366c5b30d9a39ec48c457793a64bfc2bb4bd997ba198a5e7c46d267a0e9a3e9d16319410ff604b83fd0fa5040604a87d30bee04023f7cdd31e5607dc3f74bbda59e46a25d6c32718e52e6684e90a30926425a5bcc1d500c200aa522ca450a96154c5bc4a4599b2113c6714a3f948a28fa5c6d29927aa15925c4cde116df54041998e1e96db16cca6f4b69803a2eb25b3cd29089e34da5a6c44f17e929d62f88a748ea308ec3a8929a91e7086c74b452d91e640221fec52d07f92d167fe901d0d624082590c75b2ad9269e11789a68193025418380c90df127be4ef84da8c0b038c30241e183c2034a23ec9ef08f90cb619683391719114e229889295d31dfc9ed46058c0a521c23c4ac5ab72407241ccbe118a231a40ee86668efb29c441c45ad8b5a1df253dc73f0e6a3bca520cb67139928e67958299077a229250fc33506662f3a37bca3908ae3272297d34323da084437b852e9433033c05b823e9417086c78549d3977220944fd49918b62222a3a2c7450e41237e06080e311bd0ee61dc83cf0776438a4b7c3210676302249ad5ad177123be2e183a691630c6c19a8c0890af1c8442b89348dcf370445843758b4e0dd223eca1916d111e65a288ee862f09344e940ab8156007418b85af0d9e1b34363847d0e2211e41ec869f849a15762d5899088fb02ac18b86cf0b5e0f8c4f586e6862f02ac34f8769148202ac2ae831707ce38d434f85a92a3e293c8ff847d1cce1564214455d8aba091a408cf3f2a811576055869f0ed20c5c9aa83e30d9216ac27f82ef143e28b4042855d279a07241ee917f10221d4450592f112dd287e05583e309fe0c5c2d4951f08fe308234fc0ab0d3e000c3b68a1f148313fca484a1f81561a7c18b800305de0f9c71a86b923fe098c250951f06dd1a7e34f824692df09cc1b7481182fa001c2bc92631cfd1a7e51680ab05de0f8c18b935509fe0d741ee917f0d723cdc8e4860504e628ca18bc0ab05e2091a055c241049a018c2d78a7b0e221c5c00e831705ee1a7c40883d90156164c34d86430c8207bc4b740ab8d3e16bc43680270fbe034c35080aa902320441238063048200741ea8a4108b10c5e53d80630e3a09342d787110e2e19b450f83d90bbe1f7c18b4a1f80c629ec38b801d04820a2450f84589023018c53d87170e220f8c2d7801d07ba0934123824110220bdc6df867d0a06164c0f7846c90231c4438b85df0b5e19b4175802710da204253dcfcf00c529e6126899a94e72c24281494986920bac4a44a7186720cec5af4a6f9fc24042408c5eb102216aa47bc5df11ed1a7e34f846e948b0ce41908b4c94830d7c5208289143d29062d782f70cf2182437e822b045e29e250fc5af050a3f3c388860929aa009c281869d08dd268e00b889908dd266634b8bde93171cdc56249738eaa1c1a4b7d1a128a925461098d27012233b24a0c3d109b5228606985c9114124fe086936117dd24ce0f4910a91e7255c751451f8aaa042a1a5c8f308a6458c1a58376806b43bc8748f2521ca00d47c6444d889a13cc28f491d94822662483c03f2ac51cbe397827888e3151c23844ad85c212b2479d30304f1115622a8ae891cf0374a7648df812a395246ec6271d65230e1768e4e89c30b9c270423380b208ca3adc3491bd108263ad926e817302e410448a382463a9211bc5f3046d21a604b88e69033076448347df83ae25ca0bbc75902ed1b5e0ea8932887f0b5421f4661801e31ba23bc58508ed18660d1893e8a3707644a044b98ab22372238c1bf0a350f7e2d788a2837b1da45b64185878652da0a5ca6f13450446479932e80c7018c0de824d048e12e41af835d029616c40c283df0bde498c9ed890f032a1d446f487230dd6046c0888b0d096a02545cc80c116b225c45d082eb14650f7e0de8063062f) (ReplayFast.packedGroup 6 0x19cc4db89990cd624cc08480271b060fcc1fa8560969708fc06588610a2e19cc338860f1771183603c81d500ee03349a980cb01ae00ac2d781350212360c5c0871d0c192c8611f928924023cda4aec9710e99151639f8737034231c223cc737054e11e2244c119036e151424480f7248117ae2d785eb0761240648087fc89a7288426945eb8bd62572571c021002208143474ac987a24eba33cc5af1dc251c44ba8678954b17bc6c79567019d285e2d8842d0c2127de2d8935c93a31a5c75a49b585de08fa4d0c2ed2a7d24460638910830b01140c2497d84d211ac250479381961e4a4b9c0d307624b1c0c548f1997232dca6d488389ba549c5ac4875a7da21d47068e0e90eb328c1738c7e9097007c403c1c700f201dc44f47458e4e2a4c8b6874489af488c26b48058e6e58623ffc2fb283a0be23eacae313751f2e501878d9ac234021bdc387071216041bd474f8d1e09022f9c2110416162c2f9834f02391c7e498871e8e0f1d1c3a78e8d1c6e544236fc39f264d1ace3678dbe8cc70d7406045e3a01233ec82c45b98d6656d22daca17019303243bf459da46a00640288055023608e439c85128a5706940a78bee8a2b27dc4e844d1936a18ac50544c3a136427484f8515212d12260a3924488270b8c1ad42fd90420c5206cc0c51a2d0346a8087ab2612387c449875f096d013e2f695f4801b15a40e583490a5615aa002c35f003a15a41a480d1027a16d4178800502fa22740a681511112015c284872b11e21d1c2ce4005847604f42da82eb26a20a2414182690ad200740688875095e057c0e58349017e06c40608087239e0ea424484c307ae370c5ab8005009e3c047828ef9001a3bd2027c0bf2af63fc481190271f960036a549364800b2d5c266957b20223fc48119031204e40b47e581d30c6a03641b285b9009e46c440387ff0f9600342bf8413000a177417e820d1fb513367878eff09263c12244c13d0692034400e81cb0362473c0c3856910ea030411d85b505d64d4414482f106be122465884d1099a0ea4043815f017e133c79e840109e240a433187d51e0d13c690c85e309e215c22f1c571089e13cc59544cf8a1a2ee4ad6894f086e1f22244c28905060bc42b481cb06920f6442884891606332c768873f285112262868bb92432528452b80d3099e178c2b88489043626d2244d04d0912418a2f1cf0f1e0a3c2c77c8ef51e0212243c645b581a215a4086413d8ad2007406881cb1039034611d801d002a15a40e583490042006c06b810301c2037c0658dbd05ee201447e84ff12f9005600a80d1027a14ae8b58084827b1e2c00ac5e309ba04f411d828905e20bac068801501de0b041af852b154a308c5e88b5117e230941a3861f036e045c345875d087e16d44258c270dbe1c8a295c35f0bc604f400e823b05120a0c17882eb01a215a40e583490a0612d4084852b0b3e035c06e8bdf115e238400e87270e4626843058e908bc70bc4467813d096a08ec206413d81a20bc409e88890a1104f60e58187029a08ec467840c81a315a407781cb06920b0429c85e305d60bc4141823b003a034408188751532044c49488cf12e614347d385fb25361dfc76886df019e0194590878314ce194c09e88830e0d25ce06883490ad2178c0818a9905e2007443a85030992167c284811302fa08ec144828301de25cc3b592fb0abe396c3908a571de2175a4b9c2f1119e08ec175853903960d241608ac90bf63cf48b8842f00ca026c3c18a6725362c84329813d1da2220c36f8972827b1e6c438813d1f621a2c54f4b218aea2ad2564ce9122e20f5c21b8099177124fe59083a692531d8ca1b45b589f60704938813a81a303442f1828305e20bac2b482c1021203742da89291562312c5ad8c4128f62fe2494c7631252481449f8b4b1592299a5a5ca81064e2a82564c11728ae223a49fcb4b064e2fb2494cab5188a2d7ca3c8bfc8b6b178c06886ff0aca2c0c2da478398960da62278c3881a315a400a85e305d60bc411d8929003a0a0c0e58349017e239c9d989bb096a04242cf80d101ae032c5ef8e97202e3bf47e48fd906d200bc02287829253434c28190188bc7178c402823b11ca013420648058ad24d848d082f72ba204322f1c56926c2178c11d880505ee36f4281480583960d242b4810d01ae021411d88e511ce00543b682ef0d9231bc06595331d2213fc5dc855f280a3cdc6e8478b8ad2072c1a4856a802b1e2c1d485090f161b241788ac9075215a40e58349271a14044728015010a201449f94b10b02537c4944ac98f160ea48fc8a7527190ece1d483b28f170ea42b4878b07660ea43c592f88767020402b83b28f1708ec2b490b92312160c5dc850d041e545417888e48ad31e2c2b4803b007e0044007823b2a6628bc3fdcb2107451e2e647856906be00ec11d803f005a0044007834915922c841d384c5097e01bca578c6701a501be65b83a9017e2ee450686670b5601147488a67228a01bc20080d30f163bcc3fd8b5718060de48084b218692162c2e185bf041e2ee49c98f370afa2c82564c03f00760f8a2b4c03b047600442b48cb7140925f611d8cb712fa319c73f497d86be0d244be45778fe61dcc8d88ac8881b10342864569991e00ec11d8011001e325464885770ad228162c795411cfe086c97f88228ad308ec008800f0ad2)))) (q (q (ReplayFast.packedGroup 6 0x6dca414039826e095403c80770196033409b803901da00745018d3f10c24e24160814915460a3c55686a1235204a44378249018222040a1889d155e2a04374831d2b4a1f6c181428f826e34fc0a48ab3154601e403b80cb019a00e4076801d10c24e242578689047e089c0f4828f0056185c36b86a915022abcad287ed1086434c98c428f95460c6c1478a8121a655c45be428f954656943f28aa915661d741a1861d089221245e086e911922aba0a9d445177905260e08039082204dc69f815318321d7403c8077019603340768343003a218414781130c2e04a4609868905662f044648c15181e0524374861d23ea2134415844324290ace09b84571a7d0a3e09b801d00ee01e406680cb271203042198a0310c20b046d6823f051e11ec7a2428f80f201dc06580cd026e00e40768153003a4e240608433182a1ba444e8b4f00ca304c86984890f51054e09b82e706d234fa076c0ed02a6301c5ff82e71541054e00e8a0310c20944429828e81db00745018861271209bc12882b30056035c0d9815301d90ace501886104a2055c147c411061d09be13782e305d233ca137caf505ca2baa01cc039026e095669f844f0db502e637181b7028a155438640a99a7e115c5e04039826e2184501807905821aec03b801d0056095405483a90172313c01c8c0684ab09bc11f4039956630640df82c110c232e462381191a7e1d5c501826900ca1b8c18f86810fd21f943f3879b1052219c30082ff0b0e095414780392472187461c40398eae00e430d85b7269d0a3e6238ab3023218cc31890d30975095627184a929f902e603c82c1026e218450186bb00ee007401580a90172306c16088611972304c3448a031a7e08fc300825504de2ffc194822084df2b8c10282510e8e1d04a3942558c3a303a110c6e30eba4d3c42d887d0c5a1ac438440b9826e34fc1738932815304dc50181410152075c39e40a9826e280c43082c10152164c2c288fe815304dc50181410e7a08fc09b8a03028201e416088610d7601dc01580b901521f8c33a828c8153033403c82c1026e218450186bb00ee00ac9c4874d0566050465c87a923fe09bc5ac822101a602a432f850c844304dc501814100f20b0443086bb00ee00ac04c82550442197c306426f826e140a12ac22115f21832110ccb10b9208843f840a98582218450186bb197247fc3d480990a0602a4658898b153208861bf85b11db22f02054c60d0e3602a209bc2c1019a032c03b801d049a08fc09b876904421b74036806b02821a44422828f0e7a038c42c8266826f007411f85a104560cbc137824d00f201dc06680cb116204dc2c68f3713260dac4c283d519620d8c4a793d311d210dc04c802b1186035c3238ae10c023e6a09bc07900ee032c066801d04de0cbc458824d058204dc01580d701c60a2a09bc07900ee033400e826f065e08fc2d0822b1162093416083a9010e2b8c05c809911a61b6449884dd07ae13fc4ae910b08fe09547c98a991a1a184c3ba85390aca057c5ab80bf026e1334abd902d03ee3f2a458c01d058201b434b8a5d113e11f46ed45a1865e09bc00e823f0582032c39e84bd0c4e22ac46987050fdd0cbe03b8411065e07c479b8bb887e725c446484ff28510cbe00e8411047e093416080cd019601dc03c846903d200ac2d088dd07e60cbc7a243f380f2007403b80cd01960b04234802b1162234c3398697074e4e7c48e83d70ffa0fcc45a825b1f4d2476137824d07b21b2c2d585f1086e303246ec2c1082208fc0f485a1116201e403b80cd019611a45a8413796ce0b8c09b922a916301e400e8077019a032c1608469005609345dc86130d72232437c8999103e10bc317891c8b4301e400e8077019a032c1608469005608fc2089553116109be00e82c1019a032c03b807917e609bc234802a84df168411f8077049a0334aa9884517e61044065826f1163055c0d6830e908b0074160876904423a1c4a5806c84df00842d0823f049a0b04066807717e607a413783d50db20e9c70b832f82522204ae7426f97e60cbc00e80210b42104403c8077019a013413788c51162211c29c88e1108a1584086426f80f201dc5f980210b4223741374847a4562312137c24d058203340658bd1108e043437c826f19412f460668b51849a22ea46ec4110d722ee22d0c01d047e093403c8077058203340658bf308d2442c7c88cb9044223742d0864304aa043413c8ca091bb08fc03b83d5298a1b645719427009a201c6fe90188b430b0400e824d047e2fcc1108cb900f201dc06680cb1f2211a42d086d9115647fc02683d70e7a2b8c04c88dd086e3a4246ec6130eea14e446e4b4b956224ce2278aa891bb2314458922a918b4d3460b45a1803a08fc03c8077019a032c5f98f9111ba2a642d082c1221609342d786730df22b8c10295cd00f201dc00e8ca10582093411f8bf30442211c06680cb1f22021c23480bf075213741eb810d118a14e44998cdf2456057cabd8a67154603e47754a99804e21b405c42218d2e3ad4aec86690cde0f54110428f849a0334065807700f2050433883f70e7a257401580d7051d24ce5fa95c30acd231620e843b154d22ee14682952ac60abc54c8d828c1b10dc4624561803a0a1c16080790ac22d2c5dc85af0c1a22ea2b0c2c1019a562c9008fcf17710fd600e802b050e) (ReplayFast.packedGroup 6 0x75c04c91ed233200ac21781b30e05050e2f68a16827300e47eb803919fd0496315900a813700e4162409780720b1404b813919620f540ec80b900720334065807700f20ea412680e300560494429809b0182081411f92011e6e2da42d790070c5e0e9c7b887b51df63ffc01b90050b725534807412583b2032c06680e3005632c40a185ef0e9a083411586f3035a15f421a93930852054a04bc13903b202e401c80cd019601dc03c819319ea038c015809701c6049418a8143828648040d6cf370d72054e64583a68287038c39e94c519721a3412f858512c904e601c80cd019601dc03c8143032604e478c84011322101a09cc143007201dc03c83a902a6402c06580cd032602fc09c419383b24c7404c8e0a82a7050c0ec80b900720334065807700f20ea412680e3005602640a983d71df605867ff8037201640047e390030b4e0dc20a9c14300f2076403b80cb019a00e412680e30056025404c85ef07b216c49ed888b0e165464269895d12f257644419006828700e468f8efa824b1cd43a083610e7902e69a980cd00ee02e42088227026a0e143a6882506c24a2415782b50e6a162c7208124817300e46e98143017200e403b807902a60f5c6588dc107ae34ca0a9c0cd164207a411d955326a6075406581530c263ff40b08b7d0dae10bc5c0416188fa27d44298d5682a707540a98d83187e3ff40a289450c12182c37e8027299e18bc4e6415383aa14e438e857d0d42271415a82b101820a348b18433106a339a0a2c85323e1050e0a2807703e217142c681eb0476032c28b80b9019a554c9a981d500f2050c79b93930afa012c21a8d83163a47c431783c7194627345a2414580ee07c42e2917f0172075403c83d7028a00843958d32828b01e403b80cb0072075405c81f107ae17142c6917f0056050c9c988c91cc6401a0a1c0391ba504de79b8dd281734d4c06680cb00ee01e405c858d03e211a409b866b117504e68068efb2002400c3158160817304dc03b80cd0072554c03c958b047e104405c935303aa032c09c956316a60a2c071802b17ea050c34b8251035a10cc04b9519028a0ec47d3844d1ff9051639a91e91de62dc426e924d1b4e2ebc261414381c6209c133873506161b744904139826e562c208823f26a6075406680cb00ee01e45be889f01ae04e4498828d1176361a09cd35301ae075444e81b1013619cc1fa838f161e13fc4b6413780ee00e4aa9958b082202e49a98039019a032c03c856b100e11f47fe40b9a6a61da4743873f12623bcc6e94039858200e4ac580b881eb03d4a268b4881eb03d4a4c40b980720b040669201017204dc5a0844f165504de05c81371686113c59641378072033416083610e6a1d540a182d3003a02e411d807700f204dc55c8ae50c3e18042e881390c5a2b5c42d8853062a06bc0ff822315bd04de0a1801d00720d2416080cd019601dc03c8193067e0ca409b91a902a6382a09bc039019a0b7c00e80b90692032c03b8079026e214c03e80c1150a185c472873a826f00e416080b90476033403b8079028a2bcc5438af10ba2227c09b84e7064a4fb428188cb0ca6456a0c9c143003a02e401c823b05820334065807700f208840a28193026e376a110c3610e6a214c18a83130af6376a0a9c03904760d2416080cd2a860f540a94193807208ec0c98abf152a2bcc45c8b2883271d541698039047618042e8819315762a1c30f862d10ba219c3878aee8327180401c823b058204e455c8a830c6e1374aa18abc828b0b7c55b8ad102722b0a0a1c0b9169504e6300875d0c3e0ca43718192817300e405c82e905aa04e40a18145180a113c600414580fa2d345fc4143819a00e405c82e905c204e41a480cb00ee01e44848bdb10a62c8c05c8e2d05d20334160803905c2480450084fb09062d2209cc039017213ec1608d77027202e41748039019a032c03b807900ca050c19487550dc60ba401c823b028a2d6c5a386010c3e064e0c986ab0441051601c8349019a032c03b807900ca222444f853901de2a4c089857482870d244978b5f113a03045be889f022614e40778574827302e40a284fb064e25ac05c82c1007235dc11d82e9188a1b8c0a282e909062f5423987e1252502e616080391aee050c09c823b04aa02e42278da081730b0401c823b028604e46bb82550eae0cac30080b91b2e22e4630425598c636e495082010fba1f041118d9c827300e409c8e2d18960b441724139828600e41a482c1019a032c03b807904aa328c10b92531256301c42980c1022604a409c9201140104e607a81b700ca434c09c879b107e1e6212ac25505a20da212ac2c1007235dc0a1823b00ee0acc12a81eb17f60cfc6ed4255807201f42278d04828700e416080cd019601940a1825524a60b4414782e59a1601f4670428f8072050c03280cb019a0b0412a925305a20a3a159cd0f00fa3392147c44f19ae01f46824255980e2d74a2f92a90e76096429c80ef0226233c2ba4143807208ec16080770286312c5eb8b5d28be313c3ab81490a722d520a1c03924a6050c1608d7704aa0ca46ed425585820b446728db5197213cc28183628293187c300915682870b0401c8d7704764a2409a8f37026e2f2cafe86011fd208045b24137858201e401c823b26a201dc94485c510de008409a8349019a2c542b088ba81db)) (q (ReplayFast.packedGroup 6 0x7243d286770182164caf5422180720952086d173021a088401c8bc284ab091c12092a90b3908868b9803b0102020c02b8383076605449ac917309aa09d4803410d8076370c1108b1b0102020c0b385090a0204341c184db0cd6514a110cdc30b5e00ec01c8255246e0f9c3228221095e140c36286710cd61b2ca3889ce851f10ec22c42558072072412342218752402c7ff85a720023f1c58b8efa828b1eaca808c852af9038e0fc884f1bed026e43c8180811f16c41f140778556151411d82f880eb2e2c39e4039819a00e40018349011e01dc065809b04763cdc944835f136201d403c816108da0bbc281948c80f317a4314407781c600e4001809b1362023c03a801d06be08ec1a480cd019601dc03c80c9028a088412a87472aa634940108f790136032c01c801d00f201dc03a808f01c6088412a8747019a554c00189b104760d2406482bf116a10bcabf4255819a000c06589b1069215ac00e835f02c215f44be82ad0d42271434d80c1130a10cc41a951f18ee324a110c0cd0072000c065809b011e26c411d83490192038c177835f0e463a343778161161a25f47a286b70273140c7d340e38072000c04d82ef1362023c1af823b069216bc573409b8072000c11d8349019a032c03b807901c6026c09c82f10a0634ca09cc08f0072000c11d807703d601e406580cd0692038c04d866700ea00741af856b05ee04e412a86b9044226144be951f17ca314c0ee8c6a84ab00e4001834906be007403a808f05ee04e403c8077019603342b588070476038c04d81eb028a2ea44be825507aa1b24147860b166a3a342ac84672a3e2c1a147c429107226145b980a3092a2eb477e425598863e9c20d8838827316bc33c87110d9e19a4363855d07b1038e047807500720074001835f0692038c17b955509fe16ac1ec86d30736005c33c40e3807201e406580cd000602e4403823b00ee07ac03a801d06920abc09c866705660a4c071802b119209542b288af143623840888541148a077462e42558072000c178807506be08ec1a480cd019601dc03c825502820a3a159c03900060bc4047801d06be0d242d78fcf12ca182458442af8072000c17880790196033405c8807011e01d400e835f04760d2403b93930852184c0a0828f05261dfc2d7938f009e22bc4bb8550851f0074071826724c2214c8f880d30182100c4e340b9869202e212ac14113e1088600e80e304ca058442992a2841b18245394139811e00e4001823b253656b403a80cd06924bfc3a68f71251a17bc00e84350aca182c57b408f80ea00e4001823b177256b4489808f07aa10dc1a480cd019601dc03c93ef044226c404d81391aea2d4c5d380f70a5208347af42218072023c1ea800304762ee4ad68075086e244c1a480cd019601e437b93ef1aea15ac07c8f5f1eb608367ae8f690f723baa0d9cb0f16a5023e01c8003011e0bc403a823b099d023e01c8003047601d40d688070a1a2ee4ad6843712264fbc6ba89e508823da410d8eea80eb0f5c03a808f080206cc4c88fa6836700e41eb800300ea023c11d8c08835b000c04bc349019a032c235408f8072000c04782f100ea100404b93ee82730d240028c30812f13eca16408f8072000c1eb8cb1027201d4200803900060f5c1af8349019a032c17b808f06da05844be86f6811f01e403a8401101d01d601c800307ae32c400e835f04760d24065807700f20ea40478097027207ac17b81ad00ea1a54a9786e70e56068c09186d30c8216cc48287fd11424814a5083f2835b00e4001823b00ee0f5c65883a900f2023c04b813906920334065809b1772214401c800307ae32c41d4807900ee023c04b813904760d2406680cb01360c3209cc2ef1015025e0018cb106be08ec1a480cd019614342d880972aa605845748fa6812f16c40a18b0b27b62ba40648604811f00e400182f11962025c09c823b00ee26c40f583d70692033406580790752023c585850d035a026a047c03900060bc465881b3012e04e411d8077136207ac05f83a916b2023c1068fc92026405440b86570c5606b480f408f8072000c1788cb10366025c09c823b00ee26c40f580bf07523bd47808f03011e205c77b862b035a3c32106c03900060f5c1788b59095e32c404b8139047601dc4d881eb003a0d7c1a480790752085410d8221035a40e48218fd3236210f40458801101a0fa41f5850b0bba288410684d32852546437a8e40835b00e4001823b00ee26c40f5801d06be0d240d64221895e00747ee86671fbe175c8d8843d0116109440085dd101a0faa0d9c039000608ec03b89b103d60bc41eb801d06be0d247859053203a2d6410a821b1fce417c8ca81ada7b617bc0a98b0882c30ddc28a41538b62259209cc3d70b620dfc3e4850c817300145a9409b803a28c44ae885310b2571a04bc039000608ec0a18934807300e403c809b0172025c1eb8cb1216a21442b690b6812f00e477d80b90136025c01c807700f20ea48008fff07aa00dc8038d1f03ae04e42d793db11161dfc38e8711086a149c8f641399ffe3fb480785b90c6a127c8b191e6817300e477d809b017200e406680cb00ee01e41d4813903ae17bc126815302c20f5c2d8888b0c1e10c432a8193035a178c2b69006835b233c85e90c914ce10f429d8c34832757344ec416187223c640b041538bde) (q (ReplayFast.packedGroup 6 0x89c11d8041016e13740eb831f040a4a34a9280eb025611fa18fcb832a82211a18dc295061b0a4c619825114390c2e2178039239e046c0668039239e000c1858c1f0a02375439a815b251a27f414a929c85bf2a942f7803923a506ce2f781d7038e0b7c9b9830d1c96083c94d8d8f1cde0304008801923e64bec8f788e51e7a094426481b2861b0c340e385ef262d0c3613a82df04761c6c2e9830b8072000c4ca42df85be071c2f786130d723cdc98b80b7038e075c0678039239e2c6c28485011cca046c5d988fd007630ba16fc1c705be17bc93180ce85bf00e456685ef0a020b7c0e38019016a049c58042df8072020213ac02d0b5e17bc0eb93db04ea0b7c185822b04762bfa185c2df0b5e4f6c13a8dbf15d10b7e16f85af27b609d438b871126e617bc0eb891b01a6266c3ef85c300861eec28242df8b5e4f6c38b958928d10ae6a4d8a9c84eb19c40eb85af0ed217bc38889a315d2083c01094c3136a08d66bb823e83db2a9c5e089b715b905263b489a31cd1051656781cb0692184c21493931aee08ec0a48c87028a4bfc05985b4828b051419c832117364acc67b4149847635dc46b82eb0b9e29940f68fd0828b05140418a51141905169c986131aee08ec80e85cf028a0bbc0f68666828b299417785ce81fb1d5c0a4402d8072115420080fd095e051408980cd049a000c8e7823b046a04fc97f802d00ae01540d4866714de09d415c82151e163c048d883ab0ee63c0c3f9842f221e0dd44578427091a3c1215cd01d1dfa169c2bb95be84eb100477b8fe7006e169c15c8378805b044c001823b0072473c22a8145046a04fc97f80fd095e100404087fb005a29bc13a928905720de42d382bb9e163f9c10a901c857315dc3334275822600e4040803b028a000c8e7823b08aa1fec09f835f049a032c06680fd0d3a3cdc63a8e1f04ea32240a088930b220cba13ac51126a215f44348434846b00e408980030476473c0a289c900ae1fea09fc935086d044e15c82750072044cac58c850589044e07e824d046a044c06582b904ea00e43d580652b16540411f81bf0576321426e921f027d0aee01c87890db238042d78f370d72009c3ef84b2846b09d40a280fd007211543c9869500722c6c8e787890576136c11a83a3163e162c5938f370ed2180c75a42bb884e1204ae783ff0b1a164c2c288ab128610da15cc0fd04ea1a540a2803908aa0d3409482bb073e1b7c32680eb019a032c292427581fa00e413a839f1b8200e4284427580724c240a287ab00ca09d411d935105be23d416a82b885bf54cc1748fc72016174466681dd18b109d698487ab2a0221843af81bf06b61fa43cd8c83022e358409f4145807202e63d580b9028a4c2418d878c828b02e401c803d01fa05147138cb8828b00e49b480b90db2137407e869516e21db43a9838d0b0a01940a280ef052a114a05cc039007a03f405c8127010102e601c838d0b0239942c19369007a03f413a86a10d2a059c6b084d505be2e1406680cb017208ec8e9881285bf224c37388a9132d09d601c838d0b02399401e80fd292a136426d89eb09ba4d8444980cb064a000a068cd6101a106b61858ad881fb03f401c82df190a1eaca8082e726120b6444989b7035a09d470f830d061621fc3f688430f310c3607e803905be1eac186950085bf00e43d580fd05be4c2418dc2e910110b7e160958a84eb03f401c87ab04ea0c6ca8082df2a650c6e01c827501fa1eac186c2e32a6509d601c830d04ea5402186c03901fa1eac40482df85ba0ba444990cf261109d601c87ab01fa0b8c12dc45b0c4103f601c80fd2a0201943d581bf04b606b490f928484b70c3463440fd807203f40d68501200d06b63d5827509d60c3207ec03901fa224c11d82f1239e0c6a07ec34900721eac13480fd04762c6c0d680ef01f21cec12d835f1ef21404a9e8c990792380a12dc0fd007211540d680ef0e7622dc8e7823b26f61004a2f820b1ba63cdc887928905be1fe20d6c0cb035a3d5c13481cb069211aa0d6c269035a03f41af803908aa08ec8e780cb06923e8c45b831b0ede096c18f40fd84d2072c1a480391c3e164406580fd065f0ce47ac432584760c7e3b6826903960d24ac58c7b0c0a380c36784a08637141c59d840c861b116c61b430b8896116c6cf4303849a498c1138885104a08fc04a82a90cc50bfe3008d9885cb16a42a584f485bf402c1da90008017022c01780c700164842039d01b0942159c2b2842b23662304946807285a7011c507936a85733ffc1e0900a856f141c15ad1a90a3632e2005d18b0ee6011c21e800b072d0ace2cf89ee855f489c15c425584aa2fac868425584aa431424990ac84ab459c24790a8847b38745ae41a7a43a043601d810d28b638d491b823d0442091c95481a70421088612385130e721d3a0d3c5930b06517cac28676821b08f48b98221007600e40e3810d1c4e47bc21d841d284e0adc0d38add0589069e01c91cf0476082c5dc410d847a071c0c381510072473c110956d021a35dc309410d847a45cc01d80391c4e071c8f79427056e061c0a881a7239e0884ab6910f080a2b74086423d803a05f40bf823d00722c6c8e7824d036108f611e8460844300ec5b6803900f6014c0288221047a2a4a110c03b16da00e403d805100a649d42d9823d044210e4123945f2b0a) (ReplayFast.packedGroup 6 0x140a09ec86b18610326064806f069208ec0e5802d019e208405992632b8e39ec14292c6819301041af823b0e424f5452b806f97720106020806f1011024e1e6953280df00b401a81cb019e01bc79b80591cfd01be049813d019201bc00f804102a63d642c88892827b00d411d839081930edc01a882123e201bc00f80411c3e0c9c0648cfc8127010422a406f80820054037809301960e0c3c54093a726072c0678093296249a463b8a2f028901be00a803506be08ec1a4815306da1e2c06580b51cfe01642a29553073d01061af81cb0072033c05a804100de054c1b6940507ba021409e855f1e6e0e9a037c1cb0072208401a823b069201ba020c039003e072c4108035003a0d7c11d834900de054c02082ef02ca163479b91f101ce0e345338a3f040203d47ac41658072033c05a807902ca1b2427f85ab033e53244a14165811e0f844a195c10b5501be9c98e911bf239fa020c15305ee00e48ae81cb019e02d4a72831b006a00741af823b06920594218804107ba207465b8bcf054e03ac502806e82cb0bdc01c80cf063600d40b28039019e02d41f183e11f4e0e0465b86ad16b1059601a88af05ee00e4410801d041a39fc65b805907ba16041fd8165025a1972106c0350072283417b801f10420ea4200801d017e32840b2956d07ba381465b8379147e199c5ab87b12021059600e83fb0b620f440968ae71ef612820a9c035003a0d7c11d81cb06920bc4175838f07420e0c0c488af005a033c41080a7016626ec0b283970b62054c46788e1041a10320b2c02d141a24a4a8a8e1f0f564c24a9981b711ea0f341a28117087e059480e43a185d610c41cb802d086200d411d81cb0692033c41089bb074228bc73f9532874302d4a5886a7163e0e7e2be8f36872f0e3c01a835f0476072c1a4803906360d341ee80cf22ba32dc05a8e7f127e131425f806e872332dc73f438f802a0e0e17580350476072c1a4802d07050e3601c8383904226ec73f43798bea19e453d85af11ed0dd673b88f31d4d0dc628680351f4d0db600695888497333403e8cfc84032a8454e8a9b153e2a04100824b01f63dca005c04700150dae01387f10b561c920dac7610ffa00440098d5a8047008c0da41b38b2606ca1b4c1bf08250d6e3a588de869f1a6ca68434d80720f8a1a1cc67110d04ae2a5812a864b1d1c23c405980b25672190c03922e10c6e01c8d3c861709a44c142df8f3a38e2146c1c9121d09d6a668b3883df07540f7420f8b66276a0f1c4fb090506d600c88c88367166c23b41b18b5e1bf2095c1c109e606d2083c74d041d034622b8bf6819b115c2238bb68193113c67c4099aad202647b58491209d026624784a91ec102561238035806a00e42f781b1025600d413a8095000600e436c87ca812b00d401c85ef0f0a4dcc13a8095038e4c5c0018295020a2a4c0298080812b00d413a803926e6000c8e78b1b019a0a54083811a806b17bc3c280d1080204ac13a80bf006a16c430583e325f245c40d98917082255045cb4035819217bc3c280d1025609d40eb93db12ca078c62180350e2a1c6c4dc81b305f100d69ed8275032a0a3404a934901a24f6c13a8195051a026432a812b1886078c3a880950ffe03240108269096a261c51d8b8300690a36095827527b6034462181e301924bfc08d823b07420be20f1c12b00850326552823b019204ac17980428193078c9b985ef24c60a346bb81cb04760322146c0d103ae078c30589c529ca08fc9b985ef03ae08ac11385bd057e0bec3b489b30de2046c010841883c704ac2f793db011e16c497c926322e206cc48b823f044e5504a9941b38396033a068c1b301a2000c2f78039036308ec8e940d18c2635dc095827503661b6401c806503c606c40a78307051a03420f1c039239e046a0d8c12b04ea06cc36c93730072075c06691cf163606c414a87ca836704ac445808f08a904ae18d812b06161422095c12b0c160c2c0d982df044e08ec11582750bde075c19081e3064a277c2814325869e15f4192828d0fa50c9601c860b28ba140c65c886114ce09541e894b8864300e430585ef03ae0be4a72959503c6009a185c12b04ea17bc0eb830b0636182c734431f88ae4a4218dc1b31d210c2e0d9812b05be089c115834f12d21b2437887151d22046c00891ed0c162cd462a83d121e106ce16f823b03660c2c1138b83005a5502185c2df069e08ac113812b005a1bc418589691d1d0c362278cbc86170b7c11d812b005a20843ff82271d1d078e4c98502820f075c0f1810682570b7c113823b069e06cc13a81d7025600e400191cf019a2c6c08d830b1bb611f40f1829486170b7c0958039163603348e786b9047608ac1a781b309ba09d418588e1108d0c2e08d800303ae11f418681e3851a0c1c0d8412b825606cc16f823b0d72089c115834f09ba09d40f1830b2a12211c186c47d063637f2185c1b311c206cc16f93db0b6204ac3098c5503c61ae4113823b04560d3c13a8e8f2a820c3423e41e383c604ac0d982df27b616c435c8613044e315418588e1010a488c5818e8e861704ac30993db0b6210d416f8c55040a14bc9fe41e382564f6c2d882df044e08ec10f81b32a12248c0f1412b8c264f6c2d886b905be089c11d80b7036609d429c842f061615940958085096a046c9468b0326ce3a3c1ee88088257))))) (q (q (q (ReplayFast.packedGroup 6 0x58e0b1857f0f5e1ecc4328665096e07940fe4163839e07f2068c087089e365a043cc5f016e157459982e30aea0d440ba8163010e4f4c190942a810f15740ba857518be058c6d98335016e2ccc171803906a203446c083210ad650ac27f86950086048c1ce808705da049ea1d83c0810f15d401c84ff008636cc62f80b706422efc2a9855d066a2ccc17191b70fda1e9c1a882f3010e495471e8d071b562c0c7ac40878aea00e427f80430aba0d4417982691666337408b8c5f016e0c845df85530d4a0cd417191b70fce219c3f687a70fca06fc4f689e902ea03bc09880f301e205a40938087031e1cb4703817718520814683418fa36e1f9c43387e90fa21d9c150829f03be1dc43bd88650f8e18e40c791b926b505a601c82c6824f1a540158d8b1146118c2388daa824700e426c83db0336049c0918381063600aa0b1c0b716660b8c01c835102d233740b1832103ce137490c804307ee0bca0f3cb33022e0b8c8db87e910e21f443cd876707fe0db4a1d83f71b624cb4345959082c72ccc08b91b70fd220a43f68767016e06fc1a093d31b4a03141b6928b1b2a110c0cb832102c62efa0b4cb3305c646dc3f488290072079c34b86a11b623694281816883cf00e41a881e709ba486406b86b483cf2ccc17191b70fda210c3f487cd0ece02dc0628d9501a236041908bbf0666206c6d581e702822c1ca1d83b31b4a09fc117824908d9079e29c86ef25ce02dc1908bbf007253948db87e910521e6c3f28b3306a226cc6d884151b4a079c258838107de10ec41080350c160c1453b873c896300ac23a88fa83cf079c2584415837e0d0408c8415242a058c3c045758aea357c2258d948aeb116ca9e40d78cd219bc436867100861b1c21982f301ae1bc40f488108adb17dc1d8441b931e106a2b5d21928551586178958a8abb2d9c11d855598be14662278c5a808f03fc02385188a5f4ab42e4836a8017430400590ba8a533bac10c8f5289930f5c1c5424d849a3bea223d05f03ee3f4a126cf0b03ee3bd204bc24d01060f5c055945b1c6a000c04b82eb06be0d745dc8743048208a429483ad0fea030459380bd0992111a294c459049b000c04b803914e9025e0018097007201ba0a9c24d02a50dae126836a868b09341a24193849a064a293c24d12011496126874c8a3709344b944d3849a134a28ac24d0bd504f6126813c8a230934632450f849a176a0b0c24d02c1142e1268c2a89fb09345ef4025849a0092275c24d1821138e12686cc899f09344d344cd849a37e225dc24d0d4512e61268b10896709344a8446b849a11aa0c6c24d0319128e1268aec893f093457b4495849a2a4a185c24d0615123e1268b08841f0934107448d849a26fa244c24d0df1120e1268ece87ef09341fb447b849a29ea23cc24d1cf511de12685f088d3093472d4467849a373a230c24d1d0d114e1268f6e889b09344ec4449849a2702223c24d1241110612689aa886709344ba4427849a25a2212c24d1375106e126891e883309343cf4413849a258a025c24d00950fb612684b8800f093400343c5849a177a1d8c24d07610e56126857c86ef09342bc435b849a15aa156c24d09f90aa61268418846309341f641a9849a0f120c0c24d06ed047612681a881af093408e40d3849a035a060c24d01a502f612680c0812f0934001835d0826025c05e8231030102f6126800306ba104c0d4945b017a0606060818105de0e520c0c24d1c6a020c001835d08360bda04bc24d012e000c1ae841303020d7ca2d808307ae02ac1478e35055a0d6c3ea80d3045a0eb40608e590552186449042ad81060f5c15680ab17710ab6126800306ba104c322835f012e516c04183d701560a3c71a8425018205841568c7b083713fc49042ad849a02ac4a7835f05ee0ab420d83ad01a5109611494b2883709342368e43137e547c20d92c70bc9106e721951f0e2619ea209c08307ae02aca2d8459164e10dc2fc8bb8881b08bc28840978006103404b83e6881b000c1788509049a00ec1eb8039068a02ac473828e880f09344d441ef906e07ba201cdab1b6634dc4688bbe822304442a0854d0aa636ba191c3231eb10ffe0df92ba87f708ac57443f5836e4f7a1f9c24d034a08a45ef43eb86ba0bea1f4c0850672155a1e0c0851eb10ede0dc8afa876b19b433a8026876704643b384e90a1d0eae1268eae8743093433c439f807228b211ac23504810e5e01c83d301550cb61968c7906662daa1c8c7951e1d041e126810684d709ac13b8f54871f00fc21d438d807253921c1c5b92b92401a071c5bb01c50de60688d7486e32a0407d8a9c86db3cc4463436786ce022c3bc41b5885606d21a4c4bf273d08de02a8e51007248d2106c6432b51011602282370d5e08321a2c00306ba191211bc3cf114d08368fd81f90f2d08062738d2283c307240c0419f9c66128c24e90f882cb00e403d410f8b5a043a064c3bd008e31b2037c073008201bc01689fa80df0d240e5823b06be007403780c9104a319c0f04153855226ea064c0110042473c40e407380de0054020835f0476072c1a480c91d2200b40a98ca1019e56b40d280b324c608dcae38e6f086e319ca6988e114e222cc0394153805a0d7c74880c9047601bcad680150082072c1a482f105d6233c06781a5035602cc7378c6f09fa10e41b8856510ee) (ReplayFast.packedGroup 6 0xe9c2e182ae863f169449642f5abfe2ad41738c1a83db140c021406d93a201b20cac1950582035c4e882f528be07b41238059063d0bd617a860b0c12065406b82c1003a39a217ac55f032a035c3b482c10e3d0656160945f05ea0d8c501855f28be00748a9804f068222749a48246809f4ab4027819486c70b04a2f80a886b31c4c38c80c08683003c00c85cd11290bd6160945f10c10b0e0db82e12861098601c8042818b031441642438c16182420d41758c4a189c10f81751156263c2d79470841f0bfc3b6899483c30d8c44b41d981ee03ec563417d81ee03e45b5404583f20112028c05100a6128a0a8cb7b152a0b345ca41078cde19a443689b2819b03345d340e7850a190c0a8835d0476039c17792af02a2041c03780390d660f8a083c17d02a20d7411d80e7054a160c0838bb882fb01040a840e7850a190c73880e705ee11e40834151850a0bec14286430cde1b1c3b481d902a20a8c11f817f016e0e4c11c86f1297a17ca0a8c26301ce008425d414b834246fa091c22904150436321810d0b0619d40918265004208445dc413989ba288a091c64f024645d4959810d0cea160c06b83eb054a498c12c4123829e035c327873b0ffd043606b8dbf0c9d003638e87170e2216bc02780c128ce06240068643284e05fc95491f30485003606b804f0e3a06248b98139021a0034091410d803a16bc38887170e3a1904284920b0d3e4e9c1b5400d81ae1c4438b804f018204e438e81890b5e071c4b2800d05f6043445e400d801a0d82091c123048104e638e916b0e221c5c02780c10b5e0c84120817f0c82190c091cde70e221c5c02780c10b5e0fec97d871d22d645cc06b817f045e19b4842812303920bdc1b0412385ea2b4c5198bd92011013e091804f08b1048e027871d22d6062431e8747003a2714025917525f6048c8f687ce8247035c38e81890b5e007430489df0a062714027814b0e8e1c5c091820f0512517c1be41238e3a10d2027c71d22d606240be81c7030e013c30483212bd62db421a404f8e3a062401a817d26b245cc0a58747003a16bc38880d7009e18440a8813903c2048c444925683c3078426a41e78e7a0b1c11f417d8c7a007438e8cc31bce207c34e92b70311052e06b801d029616bc30489df16b1052e31e801d0b5e1c7406b888b0296170c40f8027031249d40a8817d03c30e7422a417d880a36220a8d16b1702062400e8de5258d052e38e81e709ba035c1ec8d6081af035c00e87110e3a19a433786710ed21bfc0af81510866030428d839328be380434988db0fbe207c959826119863e1c0f3817d0296078481541e7a4d206220f0c8e906e6439c79f84872091052e252814b19de130c16181e10932121486b41e199a214f466d417da0a2129467790e921b24394205908c82a3035c38e86690cde19c40bf8241038e519c63a934915fa05f40a8803f2ad905fe10f817510d905f60089420827b08aca5040d78cd219bc3388769003a035c37892b302fa146c4368743048223940e3813c82fb035c97d867125661bc40be917511ca1d0c4d9417d81ae19a40a786f1003a19bc0f08e6f02fa10cc436824282fb035c0a781e12566007433795d9082e226206bc17d01ae193a0bec0d70ce219a4a2f817d1f4621ac0e3848903ce0b120bec17d003a19bc33888e50be62ee20bed4270ce21a54956869702fa05fc9c6837703560fcc5dc41bd85e607a439e40d781ae1b3c28640d78ed246f400e866f0ce206f47c383410e261fc41ac836900060bcc0f4804d0d9e007406b88232a125504242821b1e090da637681c9262e2ee21acc3410dda06f411f81c91b4612cc5dc4341837a0074334866f086621b411f87691b463724026824129420da403741bd8d9e1b1c3b491bd003a19a4337867128520d04179917f06b21d0443693a10b7e06f4120807306d300e47a743598d9e19a43b491bd0d8e19c4337801d06820bcc060889b06a301bc5294341a85204a43d691a110da54640608837057d06f623c81bc860b10640f842ff80c61422163c4cf05f10a8626e86d91ac10a7e5d28cc51ac509fe0b084a0846311ec102d47107623f3a0fec71d076234d20c6c231031a488c26085210181079e036953f1405079610f81df8956008a02cc02d00b1073ea538bb8831f063c50c41c58b8a35020cfc613085219c41e3418f8476208421241778a22078202cc1c70c7e033c05a80b30582517c11d8e8f00b20e1479b80e482c7330417182cb15c9048e2d787050e2e146a068c19f1eb1021e10f802394ce1574043816301a205dc3f388670fda210c0ba85750a3202dc19984570eca00e42278d7505fe36645928799260e154c76984dd0ae223646c98d0311461a54091839d07c60e0401582050045058e2ba80870a3202dc0b141778eca0da41ac8b3682c7113c1908bb081a305dc0b180d10aba05d404381c5089e063c0e78b071b222ec41d98b24839f1d941a883ed136e2b84a4b87ed108636445d88b251b2613a440d418f88ae35d20bbc0d102ea15742ba803906a213fc34a86b501ae15520b4c1c7007228620b1c1c70aba15d401c8351143103462ae857500720d4431f80d102c613ec9f641638aba021c37f83510f5207148db87e910e21fac42f80d10ba21edc3b286bf13ba3b541cc87310d0a1a1c31685ff0bfa4fb40b1844f1395)) (q (ReplayFast.packedGroup 6 0x2634457816f02e23baa163c40d26be16bc21a85ed1bf60daa15bc5ed0c1d0686087824682971c4402a87170882052c0d0871d0b5e020c11d8707058e0ada1d1c01d0b5e4e5430a851527610e2e04e8a368147028c06641918ed601ccac441738456084437680c0827720fc41e879b0f4604ec0c88172823b04740b2419d8ed64f549628720824b049480640bb8aa222ba03fc61300fe09fc11f821f017628640e380cd1a3a4fbc1999269004603dc7ac40bb80720e2a03bc07708a501fe51582470c2605744c88e7f0b62184c123824102ba17640ce92010176025c03f8cb129250e6624d870087271da446d80c080db10d421b806d0ac90e2604280d729a50e1e041806f00050db6008801911ca227a1b4c6c50d960c5a043c087047d0d161d184ff074d097e29d854d178e113c5da40b9805a294a029c0530172344c1eb873280a7014c05c8039177228b48c88dda80a702e41eb836913d631ec1e98039007a01ec71a834507ce014c7ac812104be0db44288f5914d226f212fc14f0312097c428901927a6407c4bd862b15890db680c838720350da61b480b907a60f5c01c803d06da006400d8053068a2d6426a8dcd090203a4291880320363d641c3c49d0b510db601e816486d302e41eb9018869701540b2431f821603dc50940b98172020a136c0971bb50986028816483db3d647fe826d1fdd078680e8a0b20bd01161e7804482cb0594040410f84fe043c3058458821f0a840ae9201033609fc00e819d0482176430485bd04c21dac0878711134607843a3817f0c8219b410b90070a06136c1ea8bbb145907863b59201033a09042ec8609021e1c4400e89a3033616f4036819928be08e453c81ed28b6046c90291750a06401c62881e0821f007408742a184fe294a0bac1750a11098613f815d0ed648040cd819d09ba090463e82610b5e1b64031426189ba00742ec86090326018c388826114f22d62130c4dd02fe2d643208aaa8303165c2c4861082bb09fc0c0815d0c1211620c0c2610481057622c8241045e089c0ea876b0c160a6c01387f10302101c00c801b05420d74391924302ba1062150c76b048208bc14d806d0e450a6e0d4804a84ff01046bb42618b8217141ca876b03421d6c10a823b2726098413f91a516ea55b213fc06312621ad4a3180aa84c31dac2e085c5042a06849c9823b045a171c52983dd00c60e04498917906ba28cc1ad827e82bb15642af815c842b1c441b4420f84c2083c14d80ab0b621ae479b94710c1e3b8415083e100060d7c10a83e68543109c281429b841e0984055829b007e16c40aa801d27b6175c090806284c3083c055803f0b62055400e83d104c23294150869527b61ae42eb84d68543018c14dc2890e09098610780ab07a216c49ed86b91e6e183c90595451f3e090210ac9eb1291083e01c80410c26083c21a86b91e6e270c1a683dd103e4d9c11f821f13fe008a107c01d0072055430985b11042010401a8169025a0db20cfd01d1fb2404c80a829b1d2d0636097831e82fb0084571826482d7258422d8b7e813f117c6b8406d80da1c7404f816b041e31f20b5c60b0c1201b400e871b0e3a043e4aa8062813f091c036c71b0e3a00944ca871d0db201b4012860908a901b6012806d0c161152036c0371aee00740368d77006e1c7404f406d92f22182012c2611aee00dc00e871d004a18243058e690a06127c0364025807200dc0ca801d0e36158c9c9810f0b62050cab988210f0e0094293410f885200d438a8b77006e065426e80391aee1c7429c83dd021e140c4e883c7010a2904915882d1eb1043e01b8d770e3a131404fc46900d902560428f5700f305f45cf4037803a1c6c38e80370c12182c4aa809500c6025438e871b006e182400e860b12aa157c218871500720d341ee85030736127c53c8079010a087c0b58022812b1c7438d80370c12007430589550f1900de04a871d006e0a848034095806e098422c40379df61c6c38e8037276a142438e871b006e4ed404a84590852043c10f8023013e00e4410816b028655cc012416b98423e02087c095006e116401c957f072a13042628821127a050c1ee409f806a1c545bb871d010a11a435083c6812b1c7438d8037276a02544ca8039013e212ca0283dd2afe13141ca409f932a00e42e940958e3a0bfa01bc03728be140c04a871d1156274404f92b3033d027e38d871d06961bda01bc037010a3d5c7fe816b019900de281871d11560e1c38d86ff04d21784a02818d013e428c84e8b99212e18cc01b810e813f1c6c38e8503115617840c68215013e033404e80a314c2298c508811916c10856a02871d006a35dc06680a3201e08544cf90810926420a1c3c3a9070e4db48038c9f079242ba1c3d4d707521c7475a936d1be257a45d5437d805e168c1e6891086f714a47b4406d80da280a074c0e928a509fe134827f04f103f661d8c0101fa2f4a007c3d1250e0dec007837d20990296063841f01490df61e8804886f70f4425f837a801f0f441c383890092160400783a5097e0df4782904b084218ac6a4437d87a2012445f8389001e0e1c2c083a5097e3a7c1e6904a86e73a6c17d42b99eb2550415c436d822222ba07fd18f01fd0dae23d860f06d31c5c060429b8f8a10f414d880086c7196c7b541d984d20214250417d82fa076454542afa352) (q (ReplayFast.packedGroup 6 0x71c11f84b503c902ee01c8041001616c41ee8017008600940628fcf1e6e10bc1c688210a06308426285370aca071c0b4823b099a02ea005c039002e010c062802513863cdc30785ed0016034401c882118421e1a068c0390082002c1ee80250c1e17b400b8043018a3f3c79b8435071a20842818565073a13140b4823b237e02ee0bb82bd042e2f3432c900e8017009430785ed0072005c02180c51f9e270c79b804108620e041e880f5007220840218503177a002c2968e8f0222071c182400b8072010c2818bbd10420e3420083a90176196410b800a818b009400b8039008603142d78368818b00e400b804309ba00944e18041018a10c407a958b02d204442968923108d031601c83dd002e22ac02184ff006a562c913873c8177032cab14025804a007405d876900821824305801711b639a420d847b08de08fa05dc0172b15009605d827f004902ee1d08040804b005c01c8025008500c61c08123230d009600b80250a060104304860b003a00c406280d101760f441cd80270fe221841a78085095621d2068c01d0a06010400b8039184203441c091a927660a4c56940c5818a00c400e8017004a140c02086090c1600d48d48cb901a202ec1e8839b106e0954013802315960d3c10f88f081a3010401c8c2101ea5462062c031002e010401c8035018a3084324937707024ecc1498a411ff9031600b80250a0600c4746801d006a02ec1e882550046087c9c1873c81770104304860b071a27ba018c017004a140c02086090c1600744ef84af007200d423d8717042a0edc042867d0c82190c8f28a4123523d64569909f21423ac484e908b20fe00c424880d503a6008c10f8203228a075c84c40418082005c01c80350c264e4c2148181004a003441083df017501ee27f86d880eb072c11d84cc8083005c01c80431d22184c00b80411aee00942148039006a0a542968de124d208d410f802313fe0a6c074807b019501063098017085200d437b872f04f24acc0424017808204b40688039006a03143058609002e1c6c21883dd104207bc11f91f10e7a087c0a080231482021415c8f592a8203e41b8401781a204b401a823f043e005c377802304be22ba00bc0d1002e3a3401c80350e7a08fc06286090c160074096839306e60be403a81e9004e0d3c9d9838118420d32062c0d1078e0ecc01a8017025a0f1406280390506023c30885ed079249a416f43c9936e01d2141c0d1076600d400b812d078a03144db807501a200d400b812d07660f1406289b7078e140c9c9803924d2200c141846d237e087c0118c2113fd0f1e06883b3006a005c09683c5018a26dc0a0871b03cd031616082fb0ed23ce473384dd010a14e45bb8a41018a3d621e2c0d10e2a1bbc096803501750ece9c9801d01a200d417982f902820ecc3f885b100720f748bf873c876703440a08429002e00e401a8e67084e2ddc04783e3171e1ff203ac92500e90e8601c94f881a30344096c04102d10346096856501a2184c4e18039002e0b0401a80f507ba0f8c26e8041047e4a6410f89f500460eccaa087bd1f1504b60688035115d03d62d88143086203d2068c613138600e429c811101a20f742d8814301eb208409640d1822200e400b8539041e3cdc01a88e100824a644fa9541047e2494030821f068a0344011407781ea0dc200bc3a10e221c7438b8039006a01dc1f083c5002e1c1c21983c8802f00743048017076a010417d40778742007407387110e2e16bc36783c700ee182402583b70c820bec17b8503047636f21e3c6cf07421c743888717007200d41e38707079309fc0f343c78d9e007407387110e2e16bc30483b705ee53944f043b7828229e428143a18b5e00741d08f370d72112433b43b3a2aa23121d2c0df260106c62d781b10c1d0e8e002886a87170b541fa40a3819a028c1c543898802184c20e436f87b201441ee436b804200440e5803910390a6e2a892990a9225120efc23f043e050439e829b2ac2204c0ef404f8a7210041b5854f06de1dac0e4804f0f4a0e240c3814d0906101493a92690e4d0e2629c818906d50dbe2a48087048d0dae20084f686cb21fc418927c86170b046bb4303845a32da005cf2300163afa100c4e7264248fc10042df886a0f8c22a42d387124b1a14dc7170535054e0d18152858f17bc18141b388ee0ff2091c699036502460488122856f06dc1db42398b661b0a03dc1ab00f508de1448085276e003436785032aaa4b6c002810d05ee04a415f876b237a4d640e7932684633a344a94221803a215a0fecf39061507de03e82de83af0d941694183807a31ca0b7c4fd0179052e223900c82270a2423540cb8a2239ba041c1d709c501ee0cd84ea80a30144123800302250146028816f07ae052a028c0510106562c2848051819600e4028893100c5014606583d700a201ec14a8279007238d40fb87f70dba22ac0c1848d06de103c51341f7819600e4031407b807207da028c039007601ec02882371c6a200c146822083ef1d2403141759eae3d9c0fb8f50819716bc118935f019605be001814b007202aa0a5c06f0105032e0a5823502de020c01a80cb02ea08e20b7c0390341052e20681fd056e1c5c388829b02de0ec40a542b783fa10342d7935f056e10d41d141fd881a1c7435c847b03f905be01c945b110a08dc0c482c7019a) (ReplayFast.packedGroup 6 0xcec06880871b561b8429f801f095a39cc6d881270062007c01183211b2a188c07882ef074633743eb8da481a300c459980ad00de03b45df80f11b62142406840f1ab0a00c2076cb330b2a39cc00f40ad966613e46af40318062071c28e80ac806302b45998d37037e2efc0188db304121fb442180f10f3100c669b8bbf066602b401186ef0ab24b9c97e87e5035e3654a30844b1a0e357c01880ec81e32ccc9e984f90062357a056cd37166600746d580f3177e0ccc056854125fa48ac3f693d3243213e43d38d5f075e0fdc65540ad9b562efc0a38d370666008c59981bf068e27a46d9840304120d942a380a10fda1f948d187a7035e0864924822301e20d9c08a80ad032d03ce6d58d37038e03cc07e91ef1a0d03f6919802281e734dc59985390abe36cc19a922b09f205a46af40ed8046087c07683431b9503b669b85390ab6156449393d32455021e0188b3327a6007c043855b0ab22efc6d98d9501fe32ac7398594810f072c00f8b33038200c49e9831b1b4a0464011821f0686372c6838d9500460d1c59980b128c21f0c0768bbf00b21efa018cd95010e002c00e80f30a7200c40898bbe81e7007c6ca80fd0ab615645df8db301e603fe59980231172341c03e952519ba092408b82d1135a077414e40f39b662efc5998cab010a03ca07ec00b003a00c46ca81231a6e04b400e80311b2a048c0998d37177e2ccc92d80ff107636cca1587d901f904ce69b8b33177e06dc011800b0072007426e92190ece1a5409683f71b660cdc0998f65071e09d2099cd37026604c41ab8eb90fca0bb40d7801f135a3372096c767177e2ccc0118cab010a26f40bd82d91f76522c3f282192a1d048e00e8031177e36540058113822636cc011821f1c0a22e468341138dde4762018c00b038e0c8445b8607063606ac05a843b00623794454837f07a227ba07fcd370046087c599801d07ee36c417380ff1c0a341a07fcd370ece06e418e83570fca06bc6ca85a928c2008a07ec2c11a6e0b9c4bf8db1235257dc1248df31a0d03be171801e81d301b4021408b8116179c07f406d80da03a4120406d824603a4096806d08b228b421885a901fa22bc0778e7f02ba083c27a81890a3d03be096806d01d211642188a2d01fa22bc077815d05c903be074812d00da16a422c8431145a03f445780971f4e126c24e805306ba044c085818922d60f9c1078289097a03ba089c33902e228cc78782891dd503f6036845908620d741af85b1003a17bc9ed9263058e08ac146848f021603f404b8397089a08c45368113165e314207ec0fd0b1e05c4aa0412d81d2294a091c0e9048d03f6163950881d303f40918035001601bc074873d047e06f42e284691e6d03f609180fd006a002c03780e90e7a000c09683950c261004218842f275e272448b819e825b00d4005806f01d21cf48bd8123047e02dc00187370e7e251c15581e70866006c179869110420c5413384a30525048e005806f01d200d439e93af006a002c03780e90e7a04b417c823f01fa048c0f48157135e05ac284901882af0a8c00e803525320c3c188913f133a055c30985b12ad904b609180fd006a002c03780e90e7a000c176917f025a060473384271e6e07440c882fd13e9064680c83b909ca108c2a9901a830303a40968035001601bc39e812305da03f411f821f003a002c01181810b1a3cdc9c983ed0de206445c790b8832308fc10f8023006a077c91189fe83031cd439f801d03e2104c40185b1052624e4255412d88f610ca091c035001601bc074873d05e60aac09182150e09048e005803500de03a439e82f3054615cc07e808482232904378847c81fb002c07ac06f047e02dc001917081d3002c03780030c7e002c037823f045e000c0748b6f2a8103a6005806f000600d4074800b2a6503ce19e855681df3a34295818681d328341e682ba81a30b84803409f813e296a062ca8912be2a0205dc35d02c1013e65c8500803f28b400f8b5b017631340278c17156202fc19f8759018a562c3c1823b29b213ec2398bd517d220fc41d879b0fa221c43ec92a1180a01f45fc868b0716579499693c505aa1af4079806512b236ea062c0bb189a007c5ad833f15620b049c28c40803f02ec626804f182e2ac400f958b2b121e0c11d81c109f63a440628c050dc60ca443d8c40818b1cd439b92a922d24c3c2ad80350a1a140c2849519027e0e344a0401f809e305c0378039002a007a05dc04f0322305a027cc41156213cc027925916b5013e558804f032a23e4626404f818a013c2a5854d185a313405d8b5a818b087455840bb956206540e3855f22d606440678189182e0194077930d2b4502ae2c9825d042501b600580aa808317dc3c84025a43a010a00bc76d2769002e0128041002e00e42fd804309ba002c77085b1017614e4217806d0ab61bec062823b13ea378442340c58a72010c26e8bcd01d101b639a806d0a2605a205dc02500163b842d88039002e010c0628fcf1386010461080d1004a002c77085b1002e03147e785fb0df600e4a7b80390086308426e80bb04762f3447080e9983a035622780fc817708fc4fa821f1bc2008c4708300801700e400b8043018a002c2d880bb01aa00e44108c210a65035605d80390082002c2d883dd002e010c01280c51f9e270c35c944f01a310d4887831b06d6)))) (q (q (ReplayFast.packedGroup 6 0x22401694e51042032c03a402f811200b4a728821019600bc03ace1f00ea0cfc19981ad1aee540203ac02d1bc2256ca99402f8016022403a802d29ca208406583dd07c200bc12882b10152562c4a689f5000102a601694e51042032c03f802f1ef6094c005802d104200743728d7702820d643778341058a14d405483f1070200aa046c16f04a20ab203ac075011301b40464075815a160401694e51042032c03a8088815b002c046c135177102265c4880880ff241c14a407997e62c140b182d10619019605f818480a7035400f404982a2113c08c8b91151a23e45d84033898a23ba017d1a92a7e140a007c5cb0c762052006c0d70109002603085c7068900060298001001203a480f4009800240640298e970796003c80b800d203a0024024862b001a014c74b842b1dfa297c80a837d16c63f249d79012801f0034000901900a63a5c00780331eb200fc78f94df01c22db42c291ff203a132c1e7802f176609d2017d0210bf600bc80d4033801a000480c80531d2e04c43d5402f8e4e0e62007d013203a0024000901900a63a5c1dd81b5202a3bf452f862b16c50036000805307c2407477e80531d2e0df47e494a71f05002639980019dfa014c74b8009001a407c21885b1022a000400594de801b40740298e9706fa3f2431583cd14be0024006842b202a2d8c5649012801b00242fd8439203a014c74b837d1f921e845dc4009801e014c004801100160452004ce9714be407480983bd203e18ac5b18531202900064c681891eb2406c0368ffd025e2a3c7ac8401094e127424884a92022406480b9021005e16c400080eb0692003401a80f080033d642008efd00ca3f645dc8001094e12442549011202e4084017842d01d60d240cf40019eb201b47fe808908020024808800100f100267ac8ffd025e019480e8de1122a169c1aa8009006501e608a80350575018e0628b190479013e01d82608097054c08080bc801b01b403f806301fe003485c8b6d018e004c321804b009e495c131400d81fe018c03f8609003a1c44006871700da272403c82410292142203cd58924ae021403c832d1eb1018e03f80ff00da018c4e493690085018e00e806d0c121c4438b8193054202340d88a79134a018a046c01d00da02344b2952b0769023600e80ad05b6018a03fc07f2926115203fc00d019a01fc38887170ca201b426e89c928ce4e4c22983b10d06047c6a581450a0a0adc68882b5059e023208fc07f06dd04666988cd9059a2cb208aca5301fe03c62d8861308624f6c17288ae81173a54078900b1fae047c801808b200103f647280fc805f031c005802f00da0a2c51940c7805e01b41458892805f01b40528269005e1c140068084814b07b41358f5704e23fb2017c06d22c500060fd83cd018e00bc0b6812f00020292089c7f50399034e9bb8292807b00f408e4081854a2f22031cb3b0a0e401a02fc6b10f05016e27980d8808f28e44528299008e3caa008d4ef0021015e9cf8285140d00566e1805f038e286402f8dc3047632dc02b81a50356016c059817700c6281400a40639b86517c74780630a0619ec32c8cb9042e403a031c76d2b820d14ac386d480bf091c02b805f1b86302c120405f80da091c02b824104522ee202bc1c901a6370c067801d00be1db43b5835f010202f412c8495029a015c61e8de480af4c0433d83890226015c03186b90e5e28d2089c43b11220b1202fcdc30392033c0698113219e4c0408a806d05de017c24a828e822b5614089c51303920074036823701021d1405e8495029a142428183d1073a107421d8de519360e42040c4c70a05015e1d489e30a120ea4021803b0102015c4e440ff801601b40d040fd8566140a079c3d3008500e61c3803907cd0326151835d06be192a061c03d0695028e0058062806f11ec2d78204802349a4264803701924db442880fd1cee004403f80a30812030c76e40c9806e132403f80c9083e39da064c5b10ffa00dc07e8182806f1324934807f001e01b401b80ff01e6107c82c905d12ae0322079c06d001e49a4264807f006e03cc07fd15d01e23c2c7808eeb1e1e24340c640f380fe4a1c01b85b10ffa004493484090146410407e80f28147002c03681b502aa4f442f08de704f2028a01bc06d1df6107c2049009200600dc0aa40fda50e002c2d887fd002610a48ff84ff05fd03ce822903d092e3d7a064cf09005e003c81a85a50d62031c06440f192ce3bea068c0f906c502c611584b8815f3a5c740827d1d5102b633e92c70c82134a033c0671459006600c801102c9021e4f7850280cf284c1748a6c804716a40118378806302144de8f56804700c4056802300de35da011c0ad00620c2c056803107422efc01188d7195602144de832e804700c40438dab015a0e845df801f07521bfc59980231b62486498c883b035e019c6d28d950062007c00580ad004651841118225135a341c0ff81db19ba490c9ea80e71971019e98c883f10e220a43cd875f028e15040e083470232080494280af242a13b48cf82c300ce02c441940ad80620344037958b006201bc0568b331b62142480380ed85d2007a068cdb301a232ac59981c1006200e400580871b5614fc0768db12432348c41d882f01e20e34410817681e336ac6d98bbf0aca0f9493e40ed806203442b08caa81a31d64599803104d2) (q (ReplayFast.packedGroup 6 0x9e0058027005d00560168014805f00c4016800b005e0bec037801d06d601cc11d8a04806300b4005802f05f6072c06780b500de00741b5823b00da0e145dc402f801601b40198031039e00040174033808e00b4410803108fa002c0e5823b05de1092018c02d0016011c03680310efa11f417789d280631a94016800b00da3a5c018901d006618ac50a805300e60a5a029d0fd20e61694071401587c64be400a4047801e011c029800b00da2ee2029c02d29ca002c048813d019e072c11f841105e60dcc39f87350dd60afc0be8172808f00b4410800b00da1bc402393d5126e1ffa023c02d1042002c0739204805f00b44e483dd002b002c00a802e806726f41e04031805a3a5c1e6901c802b002c03782c10f5654040df8765292e1fb4421844f00222e7400a88cd247a54f200ac4550ade00540d68011001601bca8087ab0062354c65a8d4e80632e7400582c10ab20fb46a7808510aa242a00ac7ab025654f2008c0f50017004400f845b2a66015c008802d00860054005801f0ec6113c41094e509ba02fc0e5823b017a029c4478ac117a600cc1e88a67006248f4050883b11c6011a019c011005a539441081cb1d2202f405980b50476002c02183dd086e10ec1d680330cc256b429c80c10ed60c540294057802200b40218015003e113c26e888f181e496453340358a02010a018c0111696007c00a888f005a010c26e844f0ec6153491e883d0f4605e411a88ac802b00b40e380cf038e00440168043034a06ac05b80b31d22096ca998a1900160e840bb8ca1006200541ee83a5006a25bc10585d4806b45a428940319d22096ca9983a1005a071c50c80b718921cec29c8052802300b40218011038e00d401880cf197206ac6a64031802201640e3802d0062069405b80b5016613341c28a1928be04da018c031002100d600881c7005a063c0304031838e00b40674011802200b46ef806103aa0044018958b006a1a5c02b847d02223ad4083823480af00b44db8c5713e900d602b807880630044018800f042d00c6008806103aa00d401881cb005a08ec65b800f24a61eac9f783dd0f760e049938bbd08ea207201ac02d008635dc501886100c60c9c5f1825104dd00c650f8d3f00c623ac0f182f4802300b47478031006a002c016804300b600440a18401275e022a02dc031001600b45d5809500b600c40ea800b038a562c032824308a90196018802d1756002c48b8de0806304940168061006204d40724061805a3a3a02dc05b00160b1202dc02d1179015e17182cb05ae058a026c5b326f24ec4043404b81f60c8a024c227009215141228ca306ba1db4177842529ea0402024c2270a8a0914175835d06be08cca7a804a808b0124022802f00462c4c279900702ce013402b803100b601ac6b9405b805e0124589804d00ae00c45d180230eb24e14a2b832b022e092a02bc0450eda00bc289404d809200bc0118b1309e6401c0228d1700b6242c2a58ba31ae61da406b899480932c4c0248b13008a00bc3b6804d1ae6015c646867100e101365898023009a2e8c07b854d038204ac41e87a3229233f40308c8d00fa3334168801e80c32c4c02bc2dd003d0136022802f2b0a2c4c024c0ef1a2d01166b88b1301da00bc5898d691a0100be0228d73162600bc03682c10046013417886710091013658981c1004613cc0228d73005e01b41608d710a121d7c1a88d1700b646dc48584e10a7214ec3f48ba31ace1c9c6b6843f1bce333423a8056808b2c4c01782c1004613cc0e0942f0a9620fc06c879b00de0bc41758a591ae2007c66680692bc900be6468b13005e0d4468b804d008a35ca026c06d0582008c024c7270a72016a022c02306624c2a017cb13005e0d4468b402f991a00bc5d1804500da0c641988cfd1ae64bec073810c808b06fc3288023191a03e416083530fd21f34140402f991a0ce40118c8d01f6057c1e0402b80da29ac007c02d005e009c007800b1d1e2022007c027005e00b40078375058a00ac024828b052a16ccaae80451aee562c3724049805e009c007802b058a00b41ba8bb929ca2084065803f2aba01140e5823b29f605ba015c2c5005a0dd4aad802b07860124817402b858a00b41ba80bf1cf201249cd802b1fa50126016837504363bd477f81f500c900ae3d8902e801f009c017802d1042539400e8bb9058a377400f8045039608ecac580cf011a05bc156852510c6116c05a8257005604fc1c0800e808b00b40218873005a53940f98bf2804f01840368bb9005a012401794e51042032c0f089d300e6007c17c823f09a23a441158045086e10e41bf83810a72009c02684dd0da21b3c1e888c5044227e4915404d80da2ee401694e51042032c286804d0d2a41dcadd82750106034a013c01d28ca081c01388990b92264c1e8804d20a90116036802d06ea2ee4a728821019600748f693fd2a4a2c0c1f686fb050a248c213839120e63d64022850c80c301b40168375009207844e98092809301b4017802d29ca208406582eb03ee00b45c1954114d2007a017c02f009201b40e74049809204d401680430a12002c5dc4049805a00bc2e38061068a010a017c02d1042022401780ad00ea002c02480a8815b072c11d8424815321841624049805a539441080cb011201d4005802f2b162534162864700920cfc6f08bf280eb) (ReplayFast.packedGroup 6 0xec01b84ee802700ec0698063012a001400d808505a6004c98081cc80270b4c9c6801301be038406d804307ba16cc06a89d50002561c0f8401b8076034c002801d0036036c02383f903d5011e14389a117c5010e157917e803b00ec0698063000a0074084803f1772089c6f6401d820a03145bc805d07ba015c867945f003900ee0728289007100de04584f3016500d69b182c8804f01541138019070900360068027001a0bc402b400d8002001449b893100ae0d74006836d033a2ee2006c001000a015c3a4850f03b2024a000c0470092010c0318057006e19c4023804901ea563c9729371001a022c06b87690d4a1b1ca8887250eb601bc01a824f000201dc5f38b490a823ed201ace03006a012c01d4001849e378c000950a8093003406b867101161b3c04980b301b23d5c16e8082808f012402383b126be00dc045867101ae01340378a4f010a480a026c049008e1b1410a935f006e0efa024c67101fe00dca88867101fe00dc334866f0ed2012465880c30099012606b86710092021421980b9011601bc527848a809319bc33480370ce2246407f92ac806f00dc045867101ae02147ac95dd010a3d6422f8078806f00dc023c6690cde05fc029403b89be13cc57840378e26022c33880d70ed2030421983b10d2a021401b90071eae093c07d8034806f1c4c3b480c10d2a022c33880d7006e093c19c8034806f00dc2ac867101ae021438983b10dee09dc7b140378e261da433880d7010a030434a83b101163e1c01b824f007623b4232804708be32ba01dc0851f5601e422f95dc806f09dc19c8f63006b137c2798a90801b19c4006402d84da5502015c0051901009e002894c804b0124a694023800a552a010c00523b1005e002876b237900560db813a801f15b40394005800a02d40124005804a033c068806d006e00142d894df05290016012802101e2009c067803715b61374015806d2662116c22e8023000a49643298015002e003a013c02b1b8a033c0228ad5067e00ac14f8025006e1374010806d0bf6117c0dd922b1efa00b40138653002e027a012c0f9019e0084012812903560344036803500b200ec9ed860f01de010a01dc06d0b5e023c01d8294806b033c01280d100da00d42d795ed014500d60d581a327b6275c3074025805601b40128021019e034403680352b763f3c14a4035804200d426580f9019e01b402b80710d7216bc0768676806b033c07c802100560344036812109aa3f3c074940b052900ae067806d0056053c5b485af006a028c06580be806b00d4068402b80a6033c35c80d10056015c867938f00f6028c078407b80da032c021402b8042034403180cd019e00ac79b807b28e2029c05a81890d72040c08292230f1e1a3a05ac0cf004213fc01b80ca80f716bc010806d00f6028a01ad0cf00ad00ae9ed85b118a9008606880cf0d72033c01a8021006e02d2010c06d019e00d401b85031262008402b90cf0aca22ac0668803096a00ac4fb956c8057015c3b684610055027604690cf262500d601a80fc80e31b640514035819e018c79b802100ae033403685af0cee01c48678565006a03cc21a403581c60f62010c06d00ae043c068806d004203c401a40218042027479b948d06de0144913802a813b1ae40aa85b11dc2501a018cb87013a00c2010c0e7019a156435c80b70042482c23f806d01d600dc02140eb80da0a4406840e7811a02de06685591e6e10c405b80e7291a03c2073c0e9016f03342ac855b0d72039c8ff8f37086210bc03685030a0200dc45589310a6e06640ac811b06de2e4c02b8be106c102d6036829480430334217928d0ab23cdc03680130042006c05a80b70b5e1cfc068886f11a9039e37d815b23fe03ac29940d180c6033c35c93bb01263cdc07380ff020e028404580b301a24e341a2836e820f033c35c93bb0145033e03680ce82031d7431640ff81ea03f603686d90706018207ac06d01ea03fc38240f980da03d602180f180da014405f40ef8a2e014a076c76d062d03ae066842f1b6d033622a80ff0c250136a8880cc8093035c963401d803a0132000c0010091039e000811481cb00040d340e3800203c206cc001063d035600e80fc81a70004535409f8002027a033c00100cd033e00081a0804b000401240cd803a14ba065c00105fd031e00087f6818b00746f240bf800231f205bc01d1f2502d600e8b3c8167000450940ad80022602054c0010385029e00e827a8143000427a409580021162049c00114650246000810a811b000471a408b800216a2044c00113cd021e00e89548107000451640798002240a03ac001232101ce00e88d280e3007440f406f803a226a035c001296501a60008bc480cb00041f340638002294a030c00114d9016e00e818a80b300742cf40578002091a029c0010481011e0008a3c80670004514403180022922017c001148d00b60008a54804f0004525401580022932008c0011449003e0008a7c80170004521400594fe000600280110001001600081c7001601b4016831b22e2208405b800f002a0bec7378569000a2cfc2818b592b8e542a00ac001038e0c6c005801505de05a200ac00b0002003c0169171016e20840e382f3084a28140394001802a009c023800f005e11f4000402f801e002c2d9823b06be0eaa00ac027008e0054005800f276d))) (q (ReplayFast.packedGroup 5 0xb400a826901060bdc6f18023003e0f8a011d54113e602bc50481f904fa3d4200bd541158a2a5c1388016803f000409c400b819208b4117800a802b005403140179d0207e47a840158012020c049805705e214340f092190ba20182009cdbf001a4fa2000c23900022412008c309060e030405e822b00d60472007c0090069001e00383a68013002402b400b86be02ea004c00b0a060044006808b0eda002c0098005005a00243a4801f0ace15945c680152a4a546c00b820708fe10ac3648087001e103c041401f8012022c0058013003e0bc40428093013211fc0ec401f8022002400980530eda0d840cc8931062a001410380870056003e042807f1a190026008800d0eda002c009802d003a1b3c36283610332066c0f98017003e3d2c18987410046021400780090b91007e2b29175004e02c40294017a5325494a8d80b12b5900460058503001a004c26e80a901160284a17854b107a1e8c433801f0166005c0088451176d005e19f8016803f161c227845f005d005e0bc80f7229200c200ac0050aca2e34ad6951a8017004c04880b3037613fc00984dd002e0184045875f01ee1534446883f10821e6c438885f0716002c22f8033011217442cc80150d82086c39881008017007c2a1800a802f00b4a2483e90125004e0028bb900c600a486781c9002e00ec9d880130e76026a009c063002600ee00e80290076001417589d3010500ee014801d000a0e448678005058a00b4747805f03c100a60028bb900a608ac11480630126072400b802906be05849db84a1271a00ec6d184ff084e01041bb403b800a2ee40298229039200a401d8502805300145dc80530452072401682c52b0a085c2858502802f02540028017005100d69bf8034807700b428582f6806b01a404f800d006e202405c8005104600b603a80051771008e14580a50125002604880a101060cfc016917f001201f42b28023011500ae13c82950125009e002837b0e52374c49d829880471bfc04980850cf637fa010c1ab010100761cf8097004201441eb80950046007400c808b0fde044c01a402380a2013c21d402180a2009c5dc401d873e014404b8057018e022c0108057003a05d4013837a80430274032401d8a26036200bc00500ae1dac00b801d00462014233401d80ae517c00e80210dd600ec006802b18ea0a24957403b800a4ab4a88876b039206cc0c3403795b21804022403580ce03647ab401d812a156438e93fd1771006e0a5824d0436376a009c03b00c6020c0098289046e00d41f09545006e378a009c01b0076034c002801311ca12d40a680571772433ca2f81c9044e2cc4266401b8106) (q (ReplayFast.packedGroup 3 0xd7c1ae8269094207f419282f7054a004413282a9045602aa000c00306be0d7400a8269000e00e400e8cb1011a00f40d1800b000216cc26a80131c064f4c056808a80172e840fe84f08007000c0034009811a0084a6182a700224fea003c00f07c6015c004801504d20d741af800b004a00042d9805b003e16340d48023002e4c0401f877701ba001c1f0401784d2004c00b8082804708bc029401f8cfa003433f400b84d20d741b6800b00464e3401f881904e6020a005c35d04d2002c250803f06b60c0c1f040098012007a011c0230105007e00f84450029007e016801504d2007c0068083002e008c10683e2803f) (ReplayFast.packedGroup 2 0x300da0002001c083005a001400d400180d200040228003001a14246b08bdc8007000400a8ad9006e0cec80f400180060d7c1ae801504d2001c01c801d00022ee400c808d00160024007808b08f2122cae795250421003e1348039003a380c17b813913120252005c08d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35184 : (runProg 6 (evenMask 217) (s35184,get4 s35184 0) p35184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h103 h104 h106 h112 h116 h120
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R (R Z7229 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u22 Z1025 22),Z4708,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1924,(R (R Z5250 u84 84) u103 103),Z1924,Z1924⟩,⟨(R u22 Z2768 22),Z6168,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3875,Z7424,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1314 u18 18),(R (R Z4904 u76 76) u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2134 u106 106),(R Z5539 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3017 u106 106),(R (R Z6731 u18 18) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z484,Z4186,Z7736,Z484⟩,⟨Z1456,(R Z5006 u76 76),Z1456,Z1456⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5679,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3194,(R (R (R Z6908 u18 18) u70 70) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4470,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1751,Z5129,Z1751,Z1751⟩,⟨(R u113 Z2525 113),(R (R Z5799 u106 106) u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,Z7108,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3706,(R (R (R Z7247 u18 18) u82 82) u94 94),(R u65 Z28 65)⟩,⟨(R Z1151 u24 24),(R Z4761 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z1940 40),(R (R Z5270 u84 84) u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2820 63),(R (R Z6228 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u22 Z264 22),(R Z4018 u103 103),(R (R Z7640 u94 94) u116 116),(R u22 Z264 22)⟩,⟨Z1366,(R (R Z4925 u76 76) u84 84),Z1366,Z1366⟩,⟨Z2151,(R (R Z5563 u103 103) u120 120),Z2151,Z2151⟩,⟨(R u127 Z3063 127),(R (R Z6759 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4232 u84 84),Z7761,(R u79 Z550 79)⟩,⟨(R u22 Z1505 22),(R (R Z5026 u76 76) u120 120),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2327,Z5720,Z2327,Z2327⟩,⟨(R Z3225 u94 94),(R Z6980 u70 70),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4542 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u103 103),Z5151,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2541,(R Z5837 u103 103),Z2541,Z2541⟩,⟨Z3451,Z7143,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3761,(R (R (R Z7269 u18 18) u82 82) u116 116),(R (R Z87 u70 70) u82 82)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z4827,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨(R u40 Z1983 40),(R (R (R Z5295 u84 84) u106 106) u120 120),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2946 113),Z6540,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z354,(R (R Z4090 u76 76) u103 103),Z7666,Z354⟩,⟨Z1394,(R Z4966 u76 76),Z1394,Z1394⟩,⟨Z2218,(R Z5605 u120 120),Z2218,Z2218⟩,⟨Z3096,(R Z6829 u94 94),Z3096,Z3096⟩⟩,⟨⟨Z591,(R Z4344 u106 106),Z7810,Z591⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5054 u76 76) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2352 48),(R Z5751 u120 120),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3254 127),(R Z7022 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4604,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1830 40),(R Z5176 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2633 113),Z5930,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,(R Z7171 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R (R (R Z7291 u18 18) u82 82) u116 116),(R u65 Z130 65)⟩,⟨Z1283,Z4870,Z1283,Z1283⟩,⟨(R u40 Z2053 40),(R Z5492 u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2988,Z6628,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R Z7700 u94 94),(R u65 Z441 65)⟩,⟨Z1410,(R (R Z4984 u76 76) u106 106),Z1410,Z1410⟩,⟨Z2245,(R Z5650 u120 120),Z2245,Z2245⟩,⟨(R u63 Z3127 63),Z6873,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z676,(R Z4410 u120 120),Z676,Z676⟩,⟨(R Z1655 u94 94),Z5092,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5772 u106 106),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3271 63),(R (R Z7047 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z940,(R Z4650 u106 106),Z940,Z940⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5226 u84 84),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2707 49),(R Z6072 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,(R (R Z7196 u18 18) u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R (R Z7234 u18 18) u82 82),(R u1 Z9 1)⟩,⟨Z1065,(R Z4733 u76 76),Z1065,Z1065⟩,⟨(R u40 Z1928 40),(R Z5257 u84 84),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2787,(R (R Z6184 u18 18) u82 82),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z200 1),Z3880,Z7485,(R u1 Z200 1)⟩,⟨Z1330,(R Z4910 u76 76),Z1330,Z1330⟩,⟨Z2139,(R Z5543 u103 103),Z2139,Z2139⟩,⟨(R u63 Z3024 63),Z6744,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4198 u84 84),Z7742,(R (R Z507 u76 76) u106 106)⟩,⟨Z1491,(R Z5011 u76 76),Z1491,Z1491⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5692 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3199,(R (R (R Z6913 u18 18) u70 70) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4482 u103 103),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1760 u106 106),Z5136,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2529 113),Z5805,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z7118 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R (R Z7252 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),(R Z4771 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1944,(R (R Z5277 u84 84) u103 103),Z1944,Z1944⟩,⟨(R (R Z2855 u103 103) u120 120),Z6302,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4050 u76 76),Z7646,(R u15 Z308 15)⟩,⟨Z1375,(R (R (R Z4929 u76 76) u84 84) u103 103),Z1375,Z1375⟩,⟨Z2155,(R Z5567 u106 106),Z2155,Z2155⟩,⟨Z3079,(R (R Z6763 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4244 u84 84) u120 120),(R Z7767 u116 116),(R u79 Z557 79)⟩,⟨(R u22 Z1509 22),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2339,(R (R Z5725 u103 103) u106 106),Z2339,Z2339⟩,⟨(R Z3229 u94 94),(R Z6993 u70 70),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4558 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,(R Z5158 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2546 49),(R Z5842 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z7151,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R (R Z7279 u18 18) u82 82),(R u1 Z100 1)⟩,⟨Z1235,(R Z4846 u120 120),Z1235,Z1235⟩,⟨(R u40 Z2033 40),(R Z5302 u84 84),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2955 113),Z6568,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4100 u76 76),Z7678,(R u40 Z368 40)⟩,⟨Z1398,(R Z4970 u76 76),Z1398,Z1398⟩,⟨Z2225,(R Z5609 u103 103),Z2225,Z2225⟩,⟨Z3107,(R (R Z6836 u94 94) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z634 15),(R Z4360 u120 120),Z7833,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5059 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 Z2359 48),(R Z5758 u120 120),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3258 127),(R Z7029 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4622 u103 103) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1835 40),Z5186,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2645 u116 116),(R (R Z5964 u18 18) u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3560,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z158,Z3848,Z7338,Z158⟩,⟨Z1288,(R Z4878 u103 103),Z1288,Z1288⟩,⟨Z2095,Z5512,Z2095,Z2095⟩,⟨Z2992,Z6672,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),Z4146,(R Z7718 u94 94),(R u65 Z450 65)⟩,⟨Z1414,(R Z4990 u76 76),Z1414,Z1414⟩,⟨(R u48 Z2249 48),Z5654,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3140 63),(R Z6882 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z686,Z4424,Z686,Z686⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5104,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5777,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z961,(R (R Z4661 u106 106) u120 120),Z961,Z961⟩,⟨Z1893,(R (R Z5232 u84 84) u120 120),Z1893,Z1893⟩,⟨(R u113 Z2727 113),(R Z6096 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3616,(R (R Z7200 u18 18) u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R (R (R Z7238 u18 18) u82 82) u94 94),(R u65 Z20 65)⟩,⟨(R Z1074 u86 86),(R Z4742 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1932,(R (R Z5261 u84 84) u106 106),Z1932,Z1932⟩,⟨(R (R Z2802 u86 86) u120 120),(R (R Z6196 u18 18) u82 82),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R Z7587 u94 94),(R u65 Z232 65)⟩,⟨(R Z1338 u82 82),(R Z4915 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2143,(R Z5551 u103 103),Z2143,Z2143⟩,⟨(R u127 Z3045 127),(R (R Z6749 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4208 u84 84),Z7747,(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1495 u94 94),(R Z5015 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2302,Z5708,Z2302,Z2302⟩,⟨Z3208,(R Z6927 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z731 15),Z4496,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5140 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2533 113),(R (R Z5817 u103 103) u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z7128,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R (R Z7256 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),(R Z4778 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1967,(R Z5284 u84 84),Z1967,Z1967⟩,⟨(R u49 Z2914 49),Z6420,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4068 u76 76),Z7650,(R u15 Z320 15)⟩,⟨Z1382,(R (R (R Z4934 u76 76) u84 84) u120 120),Z1382,Z1382⟩,⟨Z2191,(R Z5578 u120 120),Z2191,Z2191⟩,⟨Z3086,(R Z6818 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z580,(R Z4252 u84 84),Z7787,Z580⟩,⟨Z1513,(R (R Z5037 u76 76) u106 106),Z1513,Z1513⟩,⟨Z2343,(R Z5731 u103 103),Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R Z6999 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4568,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1822,(R (R Z5165 u103 103) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2573 113),(R (R Z5850 u106 106) u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,Z7161,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R Z7283 u18 18) u82 82),(R u65 Z115 65)⟩,⟨Z1262,Z4859,Z1262,Z1262⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5422,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨Z406,(R Z4116 u76 76),Z7684,Z406⟩,⟨Z1402,(R (R Z4976 u76 76) u120 120),Z1402,Z1402⟩,⟨Z2235,(R Z5618 u106 106),Z2235,Z2235⟩,⟨Z3116,Z6843,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z648 79),Z4370,Z7839,(R u79 Z648 79)⟩,⟨Z1606,(R Z5063 u84 84),Z1606,Z1606⟩,⟨(R u48 Z2363 48),(R Z5762 u103 103),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3263 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4630 u103 103),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1846,(R Z5212 u84 84),Z1846,Z1846⟩,⟨Z2665,Z6028,Z2665,Z2665⟩,⟨Z3575,(R (R (R Z7185 u18 18) u82 82) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z165,Z3860,(R (R Z7350 u94 94) u116 116),Z165⟩,⟨Z1294,(R Z4883 u106 106),Z1294,Z1294⟩,⟨Z2108,Z5521,Z2108,Z2108⟩,⟨Z3004,Z6696,Z3004,Z3004⟩⟩,⟨⟨Z460,(R Z4162 u106 106),(R (R Z7724 u94 94) u116 116),Z460⟩,⟨Z1433,(R Z4996 u76 76),Z1433,Z1433⟩,⟨(R u48 Z2254 48),(R Z5660 u120 120),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3154 127),(R Z6896 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z691,(R Z4444 u106 106),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5110,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z5786 u120 120),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3317,Z7067,Z3317,Z3317⟩⟩,⟨⟨(R Z967 u84 84),(R Z4666 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1906,(R Z5237 u84 84),Z1906,Z1906⟩,⟨(R u113 Z2738 113),Z6120,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R (R Z7217 u18 18) u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R (R (R Z7243 u18 18) u82 82) u94 94),(R u65 Z24 65)⟩,⟨(R u22 Z1086 22),(R (R Z4748 u76 76) u120 120),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u40 Z1936 40),(R Z5266 u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2806,(R (R Z6216 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3980,(R Z7634 u94 94),(R u65 Z239 65)⟩,⟨Z1343,(R Z4920 u76 76),Z1343,Z1343⟩,⟨Z2147,(R Z5556 u120 120),Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R (R Z6754 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4222 u84 84) u103 103),Z7757,(R u15 Z519 15)⟩,⟨Z1501,(R (R Z5021 u76 76) u103 103),Z1501,Z1501⟩,⟨Z2313,Z5715,Z2313,Z2313⟩,⟨Z3215,(R Z6974 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z742 79),Z4512,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,Z5147,Z1789,Z1789⟩,⟨(R u113 Z2537 113),(R (R Z5822 u103 103) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,(R Z7134 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R (R Z7263 u18 18) u82 82),(R u1 Z44 1)⟩,⟨Z1181,(R Z4818 u103 103),Z1181,Z1181⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z5290 u84 84) u103 103),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u49 Z2930 49),Z6464,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4080 u76 76),(R Z7657 u116 116),(R u79 Z340 79)⟩,⟨Z1389,(R Z4953 u76 76),Z1389,Z1389⟩,⟨(R Z2211 u47 47),Z5598,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3092,Z6825,Z3092,Z3092⟩⟩,⟨⟨Z587,Z4322,Z7804,Z587⟩,⟨(R u22 Z1517 22),(R (R Z5044 u76 76) u120 120),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2348,(R Z5736 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R Z7010 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4584,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1826,(R Z5170 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2597 49),(R Z5872 u120 120),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3515,Z7166,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R (R (R Z7287 u18 18) u82 82) u116 116),(R u65 Z126 65)⟩,⟨Z1268,(R Z4865 u120 120),Z1268,Z1268⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5470 u120 120),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2981,Z6608,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z426 1),Z4130,(R Z7692 u94 94),(R u1 Z426 1)⟩,⟨Z1406,(R Z4980 u76 76),Z1406,Z1406⟩,⟨Z2240,(R Z5631 u103 103),Z2240,Z2240⟩,⟨(R Z3121 u116 116),Z6851,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4390 u103 103),(R Z7846 u116 116),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R Z5068 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2382,(R Z5767 u103 103),Z2382,Z2382⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4642 u103 103),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5222 u84 84),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2670,(R Z6056 u70 70),Z2670,Z2670⟩,⟨Z3589,(R (R (R Z7191 u18 18) u82 82) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z180,Z3866,Z7387,Z180⟩,⟨Z1301,(R Z4888 u106 106),Z1301,Z1301⟩,⟨Z2128,Z5532,Z2128,Z2128⟩,⟨Z3013,(R Z6719 u70 70),Z3013,Z3013⟩⟩,⟨⟨Z475,Z4172,(R Z7729 u94 94),Z475⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5002 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u48 Z2260 48),(R Z5664 u103 103),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3165 127),(R (R (R Z6904 u18 18) u70 70) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z696,(R Z4460 u120 120),Z696,Z696⟩,⟨Z1735,(R Z5120 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2514 49),(R (R Z5793 u103 103) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,Z7097,Z3321,Z3321⟩⟩,⟨⟨Z980,(R Z4684 u120 120),Z980,Z980⟩,⟨(R Z1919 u103 103),(R (R Z5244 u84 84) u120 120),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u113 Z2745 113),Z6140,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,(R (R Z7225 u18 18) u82 82),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R (R Z7230 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u22 Z1026 22),(R Z4724 u120 120),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u40 Z1925 40),(R (R Z5251 u84 84) u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u22 Z2769 22),(R (R Z6170 u18 18) u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3876,Z7428,(R (R Z192 u76 76) u84 84)⟩,⟨Z1317,(R Z4906 u76 76),Z1317,Z1317⟩,⟨Z2135,Z5540,Z2135,Z2135⟩,⟨Z3018,(R Z6737 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z491,Z4188,Z7737,Z491⟩,⟨Z1470,(R Z5007 u76 76),Z1470,Z1470⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z5680 u103 103) u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3195,(R (R (R Z6909 u18 18) u70 70) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R Z719 u70 70),Z4476,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1754,(R Z5130 u103 103),Z1754,Z1754⟩,⟨(R u113 Z2526 113),(R Z5800 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R (R Z7248 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),Z4763,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1941,(R (R Z5274 u84 84) u120 120),Z1941,Z1941⟩,⟨(R u63 Z2826 63),(R (R Z6232 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4024 u106 106),(R Z7642 u94 94),(R u22 Z267 22)⟩,⟨Z1369,(R (R Z4926 u76 76) u84 84),Z1369,Z1369⟩,⟨Z2152,(R Z5564 u103 103),Z2152,Z2152⟩,⟨Z3068,(R (R Z6760 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),(R Z4234 u84 84),Z7762,(R u79 Z551 79)⟩,⟨Z1506,(R Z5027 u76 76),Z1506,Z1506⟩,⟨Z2328,(R Z5722 u120 120),Z2328,Z2328⟩,⟨(R Z3226 u94 94),(R Z6981 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4544 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u103 103),(R Z5154 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2542 49),(R Z5838 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,Z7144,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R (R Z7270 u18 18) u82 82),Z88⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z4835 u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u40 Z1984 40),(R (R Z5296 u84 84) u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2947 113),Z6548,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4092 u76 76) u103 103),Z7673,(R u40 Z357 40)⟩,⟨Z1395,(R Z4967 u76 76),Z1395,Z1395⟩,⟨Z2219,Z5606,Z2219,Z2219⟩,⟨Z3097,(R Z6830 u94 94),Z3097,Z3097⟩⟩,⟨⟨Z618,Z4348,Z7811,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5055 u76 76) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2354,Z5752,Z2354,Z2354⟩,⟨(R u127 Z3255 127),(R Z7026 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4610 u120 120),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1831 40),(R Z5177 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2634 113),Z5960,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,(R (R Z7173 u18 18) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3832,(R (R Z7292 u18 18) u82 82),Z139⟩,⟨Z1285,(R Z4873 u120 120),Z1285,Z1285⟩,⟨Z2083,(R Z5506 u120 120),Z2083,Z2083⟩,⟨Z2989,Z6656,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),Z4140,(R (R Z7702 u94 94) u116 116),(R u65 Z446 65)⟩,⟨Z1411,(R Z4985 u76 76),Z1411,Z1411⟩,⟨Z2246,(R Z5651 u120 120),Z2246,Z2246⟩,⟨(R u63 Z3128 63),(R Z6875 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z678,Z4418,Z678,Z678⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5773 u106 106),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7048 u18 18) u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z941,(R Z4652 u106 106),Z941,Z941⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5227 u84 84) u103 103),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2712 49),(R Z6080 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3613,(R (R Z7197 u18 18) u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R (R (R Z7235 u18 18) u82 82) u116 116),(R u1 Z12 1)⟩,⟨(R Z1070 u86 86),(R Z4737 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1929,(R Z5258 u84 84),Z1929,Z1929⟩,⟨Z2796,(R (R Z6186 u18 18) u82 82),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z201 1),Z3881,(R Z7567 u94 94),(R u1 Z201 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4911 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2140,(R Z5544 u106 106),Z2140,Z2140⟩,⟨(R u63 Z3025 63),Z6746,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4200 u84 84),Z7743,(R (R Z508 u76 76) u106 106)⟩,⟨Z1492,(R Z5012 u76 76),Z1492,Z1492⟩,⟨Z2295,(R Z5705 u120 120),Z2295,Z2295⟩,⟨Z3200,(R (R (R (R Z6914 u18 18) u70 70) u82 82) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4484 u103 103),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1761,Z5137,Z1761,Z1761⟩,⟨(R u113 Z2530 113),Z5810,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z7122 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R Z7253 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),(R Z4775 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1955,(R (R Z5278 u84 84) u106 106),Z1955,Z1955⟩,⟨(R u40 Z2871 40),Z6332,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4052 u76 76),Z7647,(R u15 Z315 15)⟩,⟨Z1376,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1376,Z1376⟩,⟨Z2156,(R (R Z5569 u106 106) u120 120),Z2156,Z2156⟩,⟨Z3080,(R Z6768 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R Z562 u76 76),(R Z4246 u84 84),Z7770,(R Z562 u76 76)⟩,⟨Z1510,(R (R Z5034 u76 76) u103 103),Z1510,Z1510⟩,⟨Z2340,(R Z5727 u103 103),Z2340,Z2340⟩,⟨(R u63 Z3233 63),(R Z6995 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4560 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1819 40),Z5160,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2547 49),(R (R Z5844 u106 106) u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z7158,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R (R (R Z7280 u18 18) u82 82) u116 116),(R u1 Z101 1)⟩,⟨Z1236,Z4849,Z1236,Z1236⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z5310 u84 84) u120 120),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u113 Z2956 113),Z6572,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4104 u76 76),(R Z7679 u116 116),(R u88 Z385 88)⟩,⟨Z1399,(R (R Z4971 u76 76) u103 103),Z1399,Z1399⟩,⟨Z2229,Z5611,Z2229,Z2229⟩,⟨Z3109,(R Z6837 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z645 79),Z4362,(R Z7834 u116 116),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5060 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2360 48),Z5759,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3259 127),(R Z7030 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4623 u103 103) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1836 40),(R Z5190 u120 120),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2654,Z6000,Z2654,Z2654⟩,⟨Z3561,(R (R Z7178 u18 18) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z159,Z3849,Z7341,Z159⟩,⟨Z1289,(R (R Z4880 u103 103) u120 120),Z1289,Z1289⟩,⟨Z2096,(R Z5514 u106 106),Z2096,Z2096⟩,⟨Z2995,Z6676,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z452 65),Z4152,(R Z7719 u94 94),(R u65 Z452 65)⟩,⟨Z1421,(R Z4991 u76 76),Z1421,Z1421⟩,⟨Z2251,(R Z5655 u103 103),Z2251,Z2251⟩,⟨(R u127 Z3151 127),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z688,Z4428,Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5105,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5778,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4662 u106 106) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,(R Z5234 u84 84),Z1894,Z1894⟩,⟨(R u113 Z2731 113),(R Z6100 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3617,(R (R Z7201 u18 18) u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R (R (R Z7239 u18 18) u82 82) u94 94),(R u65 Z21 65)⟩,⟨Z1075,(R (R Z4743 u76 76) u103 103),Z1075,Z1075⟩,⟨Z1933,(R Z5262 u84 84),Z1933,Z1933⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R Z6200 u18 18) u82 82),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,Z7622,(R u65 Z233 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4916 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2144,(R Z5552 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R (R Z6751 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,(R Z4210 u84 84),Z7754,Z512⟩,⟨(R Z1496 u94 94),(R (R Z5018 u76 76) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2303,(R Z5709 u103 103),Z2303,Z2303⟩,⟨Z3209,(R Z6965 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),(R Z4502 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1786,(R Z5141 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2534 113),(R (R Z5818 u103 103) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,Z7131,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R (R Z7260 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z1167,(R (R Z4781 u84 84) u120 120),Z1167,Z1167⟩,⟨(R Z1971 u104 104),(R (R (R Z5285 u84 84) u103 103) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2920 49),Z6448,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4072 u76 76),Z7651,(R u79 Z328 79)⟩,⟨Z1383,(R (R Z4935 u76 76) u84 84),Z1383,Z1383⟩,⟨Z2203,Z5580,Z2203,Z2203⟩,⟨Z3087,Z6819,Z3087,Z3087⟩⟩,⟨⟨Z581,Z4314,(R Z7788 u116 116),Z581⟩,⟨(R u22 Z1514 22),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2344,(R Z5732 u106 106),Z2344,Z2344⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7000 u70 70),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4572,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1823 40),(R Z5166 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2575 113),(R (R Z5851 u106 106) u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,Z7162,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,(R (R (R Z7284 u18 18) u82 82) u116 116),(R u65 Z116 65)⟩,⟨Z1264,(R Z4860 u103 103),Z1264,Z1264⟩,⟨(R u40 Z2040 40),(R Z5424 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2977,Z6596,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),(R Z4120 u76 76),(R Z7685 u116 116),(R u1 Z414 1)⟩,⟨Z1403,(R Z4977 u76 76),Z1403,Z1403⟩,⟨Z2236,(R (R Z5625 u103 103) u106 106),Z2236,Z2236⟩,⟨(R Z3118 u116 116),Z6844,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z656 79),Z4372,(R Z7841 u116 116),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),(R Z5064 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 Z2364 48),(R Z5763 u103 103),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,(R (R Z7038 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4632 u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1848,(R (R Z5214 u84 84) u103 103),Z1848,Z1848⟩,⟨Z2666,(R Z6032 u70 70),Z2666,Z2666⟩,⟨Z3577,(R (R Z7186 u18 18) u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z166,Z3861,(R Z7351 u94 94),Z166⟩,⟨Z1295,(R Z4884 u106 106),Z1295,Z1295⟩,⟨Z2121,(R Z5525 u106 106),Z2121,Z2121⟩,⟨Z3006,Z6712,Z3006,Z3006⟩⟩,⟨⟨Z470,(R Z4164 u106 106),(R Z7725 u94 94),Z470⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z4999 u76 76) u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u48 Z2255 48),Z5661,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3162 127),(R Z6900 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,Z4448,Z693,Z693⟩,⟨Z1712,(R Z5112 u120 120),Z1712,Z1712⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z5787 u120 120),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3318,Z7069,Z3318,Z3318⟩⟩,⟨⟨Z969,(R Z4668 u106 106),Z969,Z969⟩,⟨Z1907,(R Z5238 u84 84),Z1907,Z1907⟩,⟨(R u113 Z2739 113),(R Z6128 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R (R Z7218 u18 18) u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R (R (R Z7244 u18 18) u82 82) u94 94),(R u65 Z25 65)⟩,⟨(R u22 Z1096 22),(R Z4749 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u40 Z1937 40),(R Z5267 u84 84),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2811 63),(R (R Z6220 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z244 u70 70),(R Z3984 u84 84),(R Z7635 u94 94),(R Z244 u70 70)⟩,⟨Z1356,(R (R Z4922 u76 76) u84 84),Z1356,Z1356⟩,⟨Z2148,Z5558,Z2148,Z2148⟩,⟨(R u127 Z3057 127),(R (R Z6755 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4224 u84 84) u103 103),Z7758,(R u15 Z524 15)⟩,⟨(R u22 Z1502 22),(R (R Z5022 u76 76) u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2318 u47 47),Z5716,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3217,(R Z6977 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z743 79),(R Z4522 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,Z5148,Z1799,Z1799⟩,⟨(R u113 Z2538 113),(R (R Z5825 u103 103) u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z7135,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R (R Z7264 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R u88 Z1216 88),(R Z4819 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z5291 u84 84) u103 103),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u49 Z2932 49),Z6474,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4084 u76 76),Z7659,(R u79 Z343 79)⟩,⟨Z1390,(R Z4954 u76 76),Z1390,Z1390⟩,⟨(R Z2212 u47 47),Z5599,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3093,(R Z6826 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z588,Z4324,Z7807,Z588⟩,⟨(R u22 Z1518 22),(R Z5045 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u48 Z2349 48),(R Z5737 u106 106),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3251 127),(R Z7011 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4590 u103 103),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1827,(R Z5171 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2598 49),Z5882,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3528,Z7168,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R (R Z7288 u18 18) u82 82),(R u65 Z127 65)⟩,⟨Z1273,Z4866,Z1273,Z1273⟩,⟨(R u48 (R u40 Z2047 40) 48),(R (R Z5481 u103 103) u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2984,Z6612,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z434 65),Z4132,(R Z7693 u94 94),(R u65 Z434 65)⟩,⟨Z1407,(R Z4981 u76 76),Z1407,Z1407⟩,⟨Z2241,(R Z5633 u106 106),Z2241,Z2241⟩,⟨(R Z3122 u116 116),(R Z6853 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4392 u103 103),(R Z7847 u116 116),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R (R Z5070 u84 84) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2383,(R Z5768 u106 106),Z2383,Z2383⟩,⟨(R u63 Z3268 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z917,(R Z4644 u103 103),Z917,Z917⟩,⟨(R Z1866 u104 104),(R Z5223 u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2671,(R (R Z6060 u70 70) u94 94),Z2671,Z2671⟩,⟨Z3591,(R (R Z7192 u18 18) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3868,Z7388,(R (R Z188 u76 76) u84 84)⟩,⟨Z1304,Z4897,Z1304,Z1304⟩,⟨(R Z2130 u106 106),Z5533,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3014 u106 106),(R (R Z6720 u70 70) u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z478,(R Z4178 u120 120),(R (R Z7730 u94 94) u116 116),Z478⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5003 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u48 Z2261 48),(R Z5665 u106 106),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3166 127),(R (R (R Z6905 u18 18) u70 70) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,Z4464,Z697,Z697⟩,⟨Z1736,(R Z5124 u120 120),Z1736,Z1736⟩,⟨(R u49 Z2518 49),(R Z5794 u103 103),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3323,Z7101,Z3323,Z3323⟩⟩,⟨⟨Z990,Z4692,Z990,Z990⟩,⟨(R Z1920 u103 103),(R Z5245 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2753,Z6148,Z2753,Z2753⟩,⟨Z3641,(R (R Z7226 u18 18) u82 82),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R (R Z7232 u18 18) u82 82),(R u1 Z6 1)⟩,⟨Z1063,(R Z4726 u120 120),Z1063,Z1063⟩,⟨(R u40 Z1926 40),(R (R Z5255 u84 84) u120 120),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u22 Z2773 22),(R (R Z6172 u18 18) u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3878,(R Z7431 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1318,(R Z4907 u76 76),Z1318,Z1318⟩,⟨Z2137,Z5541,Z2137,Z2137⟩,⟨(R u63 Z3019 63),Z6738,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z502,(R Z4194 u84 84),(R Z7738 u116 116),Z502⟩,⟨Z1471,(R (R Z5009 u76 76) u120 120),Z1471,Z1471⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5685 u103 103),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3196,(R (R (R Z6911 u18 18) u70 70) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z720 u94 94),Z4478,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1757,(R Z5131 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2527 113),(R Z5801 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z7116,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R (R Z7249 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),(R Z4765 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1942,(R Z5275 u84 84),Z1942,Z1942⟩,⟨(R u127 Z2847 127),Z6264,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z269,(R Z4038 u120 120),Z7643,Z269⟩,⟨Z1370,(R (R Z4927 u76 76) u84 84),Z1370,Z1370⟩,⟨Z2153,(R Z5565 u103 103),Z2153,Z2153⟩,⟨Z3071,(R (R (R Z6761 u18 18) u82 82) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),(R Z4236 u84 84),Z7764,(R u79 Z555 79)⟩,⟨Z1507,(R (R (R Z5029 u76 76) u103 103) u106 106),Z1507,Z1507⟩,⟨Z2329,Z5723,Z2329,Z2329⟩,⟨(R Z3227 u94 94),(R (R Z6987 u70 70) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4548,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,Z5156,Z1815,Z1815⟩,⟨(R u49 Z2543 49),(R (R Z5840 u106 106) u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,Z7146,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R (R Z7271 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),Z4836,(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R Z2003 u47 47),(R (R Z5297 u84 84) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u113 Z2952 113),Z6552,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,(R (R Z4096 u76 76) u106 106),Z7674,Z364⟩,⟨Z1396,(R Z4968 u76 76),Z1396,Z1396⟩,⟨Z2223,Z5607,Z2223,Z2223⟩,⟨Z3100,(R Z6834 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z621 15),Z4352,Z7813,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5056 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2355,(R Z5753 u103 103),Z2355,Z2355⟩,⟨(R u127 Z3256 127),(R Z7027 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4612 u120 120),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1832,(R Z5180 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2635 113),(R (R Z5961 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R Z7175 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3842,(R Z7296 u94 94),Z141⟩,⟨Z1286,(R (R Z4876 u103 103) u106 106),Z1286,Z1286⟩,⟨Z2084,Z5510,Z2084,Z2084⟩,⟨Z2990,Z6660,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),Z4142,(R Z7707 u94 94),(R u65 Z447 65)⟩,⟨Z1412,(R (R Z4988 u76 76) u120 120),Z1412,Z1412⟩,⟨(R u48 Z2247 48),Z5652,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3136 63),Z6876,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z681,Z4420,Z681,Z681⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5100,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5774,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R (R Z7049 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z943,(R Z4654 u106 106),Z943,Z943⟩,⟨Z1871,(R (R Z5228 u84 84) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2717 49),(R Z6084 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3614,(R (R Z7198 u18 18) u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R (R Z7236 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R Z1071 u86 86),(R Z4738 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1930,(R Z5259 u84 84),Z1930,Z1930⟩,⟨(R Z2800 u120 120),(R (R Z6188 u18 18) u82 82),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R Z7583 u94 94),(R u1 Z206 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z4913 u76 76) u103 103),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2141,(R Z5548 u120 120),Z2141,Z2141⟩,⟨(R u63 Z3030 63),Z6747,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4204 u84 84),Z7744,(R (R Z509 u76 76) u106 106)⟩,⟨Z1493,(R (R Z5013 u76 76) u103 103),Z1493,Z1493⟩,⟨Z2300,(R Z5706 u120 120),Z2300,Z2300⟩,⟨Z3201,(R (R (R Z6915 u18 18) u70 70) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),(R Z4488 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1762 u106 106),Z5138,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2531 113),(R Z5814 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R Z7123 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R (R (R Z7254 u18 18) u82 82) u116 116),Z35⟩,⟨(R u88 Z1161 88),(R (R Z4776 u84 84) u103 103),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1956,(R (R Z5282 u84 84) u120 120),Z1956,Z1956⟩,⟨(R Z2881 u24 24),Z6404,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4056 u76 76) u84 84),Z7648,(R u15 Z317 15)⟩,⟨Z1377,(R (R Z4931 u76 76) u84 84),Z1377,Z1377⟩,⟨Z2157,(R Z5571 u106 106),Z2157,Z2157⟩,⟨Z3082,Z6783,Z3082,Z3082⟩⟩,⟨⟨Z567,(R Z4248 u84 84),Z7775,Z567⟩,⟨(R u22 Z1511 22),(R (R Z5035 u76 76) u103 103),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2341,(R (R Z5729 u103 103) u120 120),Z2341,Z2341⟩,⟨(R u63 Z3237 63),(R Z6996 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4564 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1820,(R Z5162 u120 120),Z1820,Z1820⟩,⟨(R u49 Z2549 49),(R Z5845 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,Z7159,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,(R (R Z7281 u18 18) u82 82),(R u1 Z103 1)⟩,⟨Z1259,(R Z4856 u120 120),Z1259,Z1259⟩,⟨(R u40 Z2037 40),(R (R Z5311 u84 84) u120 120),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2958 113),Z6580,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4110 u76 76) u120 120),Z7680,(R u88 Z396 88)⟩,⟨Z1400,(R (R Z4972 u76 76) u106 106),Z1400,Z1400⟩,⟨Z2230,(R Z5614 u120 120),Z2230,Z2230⟩,⟨Z3110,Z6839,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),Z4366,Z7835,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5061 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2361 48),Z5760,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3260 127),(R Z7032 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z811,(R (R Z4624 u103 103) u106 106),Z811,Z811⟩,⟨(R u40 Z1837 40),(R Z5191 u120 120),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2660,Z6008,Z2660,Z2660⟩,⟨Z3566,(R (R Z7183 u18 18) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z163,Z3854,(R Z7348 u94 94),Z163⟩,⟨Z1291,(R Z4881 u103 103),Z1291,Z1291⟩,⟨Z2104,Z5515,Z2104,Z2104⟩,⟨Z2998,Z6684,Z2998,Z2998⟩⟩,⟨⟨Z455,(R Z4158 u103 103),(R Z7722 u94 94),Z455⟩,⟨Z1424,(R Z4992 u76 76),Z1424,Z1424⟩,⟨Z2252,(R Z5656 u106 106),Z2252,Z2252⟩,⟨(R u127 Z3152 127),(R Z6891 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,Z4436,Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5106,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z5780 u120 120),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3297 127),Z7058,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4663 u106 106) u120 120),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1896,(R Z5235 u84 84),Z1896,Z1896⟩,⟨(R u113 Z2732 113),(R (R Z6104 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3618,(R (R Z7215 u18 18) u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R (R (R Z7240 u18 18) u82 82) u94 94),(R u65 Z22 65)⟩,⟨(R u22 Z1084 22),(R (R Z4744 u76 76) u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1934,(R Z5263 u84 84),Z1934,Z1934⟩,⟨(R Z2804 u86 86),(R (R Z6204 u18 18) u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3943 u103 103),Z7629,(R u65 Z237 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z4918 u76 76) u120 120),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2145,Z5553,Z2145,Z2145⟩,⟨(R u127 Z3050 127),(R (R Z6752 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4212 u84 84),Z7755,(R u15 Z517 15)⟩,⟨(R Z1497 u94 94),(R Z5019 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2304,(R Z5710 u106 106),Z2304,Z2304⟩,⟨Z3211,(R Z6970 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z738 15),Z4506,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1787,(R Z5145 u120 120),Z1787,Z1787⟩,⟨(R u113 Z2535 113),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,Z7132,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R (R Z7261 u18 18) u82 82),(R u1 Z40 1)⟩,⟨Z1168,Z4816,Z1168,Z1168⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5287 u84 84) u103 103),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u49 Z2921 49),(R Z6450 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4074 u76 76),Z7655,(R u79 Z331 79)⟩,⟨Z1387,(R (R Z4936 u76 76) u84 84),Z1387,Z1387⟩,⟨Z2204,(R Z5584 u120 120),Z2204,Z2204⟩,⟨Z3088,Z6823,Z3088,Z3088⟩⟩,⟨⟨Z585,Z4318,Z7793,Z585⟩,⟨(R u22 Z1515 22),(R (R Z5040 u76 76) u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2345,(R Z5733 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z7004 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z758,(R Z4578 u120 120),Z758,Z758⟩,⟨(R u40 Z1824 40),(R Z5167 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z5852 u106 106),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3505,Z7163,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R (R Z7285 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z1265,(R Z4861 u106 106),Z1265,Z1265⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5447 u106 106),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2978,Z6597,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),(R Z4122 u84 84),(R Z7689 u94 94),(R u1 Z415 1)⟩,⟨Z1404,(R Z4978 u76 76),Z1404,Z1404⟩,⟨Z2237,(R (R Z5629 u103 103) u120 120),Z2237,Z2237⟩,⟨(R Z3119 u116 116),(R Z6845 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z657 79),Z4374,(R Z7843 u116 116),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),(R (R Z5065 u84 84) u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2367,(R (R Z5765 u103 103) u120 120),Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R (R Z7040 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4638 u103 103) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1853,(R (R Z5219 u84 84) u120 120),Z1853,Z1853⟩,⟨Z2667,(R (R (R Z6036 u18 18) u70 70) u82 82),Z2667,Z2667⟩,⟨Z3578,(R (R Z7187 u18 18) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z167,Z3863,Z7356,Z167⟩,⟨Z1298,(R (R Z4886 u106 106) u120 120),Z1298,Z1298⟩,⟨Z2122,(R Z5529 u120 120),Z2122,Z2122⟩,⟨Z3009,(R Z6713 u70 70),Z3009,Z3009⟩⟩,⟨⟨Z471,Z4168,(R Z7726 u94 94),Z471⟩,⟨(R Z1443 u76 76),(R Z5000 u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2258,Z5662,Z2258,Z2258⟩,⟨(R u127 Z3163 127),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,Z4452,Z694,Z694⟩,⟨Z1733,Z5114,Z1733,Z1733⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z5789 u103 103) u106 106),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3319,Z7095,Z3319,Z3319⟩⟩,⟨⟨Z978,(R Z4672 u106 106),Z978,Z978⟩,⟨Z1917,(R (R Z5239 u84 84) u103 103),Z1917,Z1917⟩,⟨(R u113 Z2743 113),Z6132,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R (R Z7222 u18 18) u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R (R (R (R Z7245 u18 18) u82 82) u94 94) u116 116),(R u65 Z26 65)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z4754,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨(R u40 Z1938 40),(R Z5268 u84 84),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2814 63),(R (R (R Z6224 u18 18) u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u22 Z261 22),Z4000,(R Z7637 u94 94),(R u22 Z261 22)⟩,⟨Z1362,(R (R Z4923 u76 76) u84 84),Z1362,Z1362⟩,⟨Z2149,(R (R Z5559 u103 103) u106 106),Z2149,Z2149⟩,⟨(R u127 Z3061 127),(R (R Z6756 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4226 u84 84) u106 106),Z7759,(R u15 Z525 15)⟩,⟨Z1503,(R Z5023 u76 76),Z1503,Z1503⟩,⟨(R Z2319 u47 47),(R Z5717 u103 103),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3220,(R Z6978 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z744 79),(R Z4524 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,(R Z5149 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2539 113),(R (R Z5835 u103 103) u120 120),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3437,Z7136,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R (R Z7266 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4820,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 Z1978 40),(R (R Z5292 u84 84) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2940 113),Z6476,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4086 u76 76),Z7662,(R Z349 u103 103)⟩,⟨Z1392,(R Z4960 u76 76),Z1392,Z1392⟩,⟨(R Z2214 u47 47),(R Z5600 u103 103),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3094,Z6827,Z3094,Z3094⟩⟩,⟨⟨Z589,(R Z4340 u103 103),Z7808,Z589⟩,⟨Z1519,(R Z5046 u76 76),Z1519,Z1519⟩,⟨(R u48 Z2350 48),(R Z5744 u120 120),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3252 127),(R Z7012 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4592 u103 103),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,(R Z5173 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2610 49),(R (R Z5886 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,Z7169,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R (R Z7289 u18 18) u82 82),(R u65 Z128 65)⟩,⟨Z1274,(R Z4868 u103 103),Z1274,Z1274⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5489 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2986,Z6616,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z437 65),Z4134,(R (R Z7694 u94 94) u116 116),(R u65 Z437 65)⟩,⟨Z1408,(R Z4982 u76 76),Z1408,Z1408⟩,⟨Z2242,(R (R Z5635 u106 106) u120 120),Z2242,Z2242⟩,⟨(R Z3123 u116 116),Z6857,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z669,Z4400,Z669,Z669⟩,⟨(R u88 Z1649 88),(R Z5071 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2384,(R Z5769 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R (R Z7044 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z922,(R Z4646 u103 103),Z922,Z922⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5224 u84 84),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2700,(R Z6064 u70 70),Z2700,Z2700⟩,⟨Z3594,(R (R Z7193 u18 18) u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3873,Z7390,(R Z189 u76 76)⟩,⟨Z1307,(R Z4901 u120 120),Z1307,Z1307⟩,⟨(R Z2131 u106 106),(R Z5534 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3015 u106 106),(R Z6727 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z481,(R Z4180 u120 120),(R Z7732 u94 94),Z481⟩,⟨Z1447,(R (R Z5004 u76 76) u103 103),Z1447,Z1447⟩,⟨Z2266,(R Z5669 u120 120),Z2266,Z2266⟩,⟨Z3175,(R (R (R (R Z6906 u18 18) u70 70) u82 82) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z704,Z4466,Z704,Z704⟩,⟨Z1737,Z5127,Z1737,Z1737⟩,⟨(R u49 Z2520 49),(R Z5796 u106 106),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3324,Z7106,Z3324,Z3324⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z4698 u120 120),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1922,(R Z5246 u84 84),Z1922,Z1922⟩,⟨(R u22 Z2757 22),Z6152,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3642,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R (R Z7233 u18 18) u82 82),(R u1 Z8 1)⟩,⟨Z1064,(R Z4728 u120 120),Z1064,Z1064⟩,⟨(R u40 Z1927 40),(R Z5256 u84 84),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2774,(R (R Z6176 u18 18) u82 82),Z2774,Z2774⟩⟩,⟨⟨Z194,Z3879,Z7479,Z194⟩,⟨Z1324,(R Z4909 u76 76),Z1324,Z1324⟩,⟨Z2138,Z5542,Z2138,Z2138⟩,⟨(R u63 Z3023 63),Z6742,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4196 u84 84),Z7740,(R Z506 u76 76)⟩,⟨Z1490,(R Z5010 u76 76),Z1490,Z1490⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5690 u106 106) u120 120),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3198,(R (R (R Z6912 u18 18) u70 70) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4480,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1759 u106 106),(R Z5135 u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2528 113),(R Z5804 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,Z7117,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R (R Z7251 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u88 Z1156 88),(R Z4770 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1943,(R Z5276 u84 84),Z1943,Z1943⟩,⟨(R u127 Z2850 127),Z6280,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z4048,Z7644,Z300⟩,⟨Z1371,(R (R Z4928 u76 76) u84 84),Z1371,Z1371⟩,⟨Z2154,(R Z5566 u106 106),Z2154,Z2154⟩,⟨Z3073,(R (R Z6762 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4242 u84 84) u120 120),Z7765,(R u79 Z556 79)⟩,⟨(R u22 Z1508 22),(R (R Z5030 u76 76) u103 103),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2330,Z5724,Z2330,Z2330⟩,⟨(R Z3228 u94 94),(R (R Z6988 u70 70) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4550,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1817 u103 103),(R Z5157 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2544 49),(R Z5841 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z7147,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R (R Z7278 u18 18) u82 82),(R u1 Z92 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R Z4841 u103 103),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5301 u84 84),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u113 Z2953 113),Z6564,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4098 u76 76),Z7677,(R u40 Z366 40)⟩,⟨Z1397,(R Z4969 u76 76),Z1397,Z1397⟩,⟨Z2224,Z5608,Z2224,Z2224⟩,⟨Z3101,(R Z6835 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z622 15),(R Z4358 u120 120),Z7814,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5058 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2358,(R Z5754 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R (R Z7028 u70 70) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4620,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1834,(R Z5184 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2636 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,(R (R Z7176 u18 18) u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z149,Z3847,(R Z7332 u94 94),Z149⟩,⟨Z1287,(R Z4877 u103 103),Z1287,Z1287⟩,⟨Z2093,Z5511,Z2093,Z2093⟩,⟨Z2991,Z6668,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),Z4144,(R Z7708 u94 94),(R u65 Z449 65)⟩,⟨Z1413,(R Z4989 u76 76),Z1413,Z1413⟩,⟨(R u48 Z2248 48),Z5653,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3138 63),Z6880,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z682,Z4422,Z682,Z682⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5103,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z5776 u120 120),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7050 u18 18) u82 82) u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z960,(R Z4656 u106 106),Z960,Z960⟩,⟨Z1885,(R Z5230 u84 84),Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R Z6088 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R (R (R Z7199 u18 18) u82 82) u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R (R Z7237 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R Z1072 u86 86),(R Z4740 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1931,(R (R Z5260 u84 84) u103 103),Z1931,Z1931⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R (R Z6192 u18 18) u82 82) u94 94),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R Z7586 u94 94),(R u1 Z213 1)⟩,⟨(R Z1337 u94 94),(R (R Z4914 u76 76) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2142,Z5550,Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R (R Z6748 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4206 u84 84),Z7746,(R Z510 u106 106)⟩,⟨(R Z1494 u94 94),(R (R Z5014 u76 76) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2301,Z5707,Z2301,Z2301⟩,⟨Z3203,(R (R (R Z6916 u18 18) u70 70) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z727 15),Z4492,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1763 u106 106),Z5139,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2532 113),Z5816,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R Z7127 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R (R Z7255 u18 18) u82 82),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R (R Z4777 u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1958,(R Z5283 u84 84),Z1958,Z1958⟩,⟨Z2912,Z6416,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z318 15),(R Z4062 u76 76),(R Z7649 u116 116),(R u15 Z318 15)⟩,⟨Z1381,(R (R Z4932 u76 76) u84 84),Z1381,Z1381⟩,⟨Z2189,(R Z5574 u120 120),Z2189,Z2189⟩,⟨Z3085,Z6784,Z3085,Z3085⟩⟩,⟨⟨Z579,(R Z4250 u84 84),Z7786,Z579⟩,⟨Z1512,(R (R Z5036 u76 76) u106 106),Z1512,Z1512⟩,⟨Z2342,(R Z5730 u103 103),Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z6997 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4565,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1821,Z5164,Z1821,Z1821⟩,⟨(R u113 Z2572 113),(R Z5846 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,(R Z7160 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R (R Z7282 u18 18) u82 82),(R u1 Z104 1)⟩,⟨Z1260,Z4857,Z1260,Z1260⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5312 u84 84),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2961,Z6584,Z2961,Z2961⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4112 u76 76) u120 120),Z7681,(R (R Z401 u70 70) u104 104)⟩,⟨Z1401,(R Z4973 u76 76),Z1401,Z1401⟩,⟨Z2231,Z5615,Z2231,Z2231⟩,⟨Z3113,Z6842,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z647 79),Z4368,Z7836,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5062 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2362 48),(R (R Z5761 u103 103) u106 106),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3261 127),(R (R Z7034 u70 70) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4628 u103 103),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1838,Z5192,Z1838,Z1838⟩,⟨Z2664,Z6016,Z2664,Z2664⟩,⟨Z3572,(R (R Z7184 u18 18) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3858,(R Z7349 u94 94),Z164⟩,⟨Z1292,(R Z4882 u103 103),Z1292,Z1292⟩,⟨Z2107,Z5519,Z2107,Z2107⟩,⟨Z3002,Z6688,Z3002,Z3002⟩⟩,⟨⟨Z459,(R Z4160 u103 103),(R Z7723 u94 94),Z459⟩,⟨Z1427,(R (R Z4995 u76 76) u106 106),Z1427,Z1427⟩,⟨(R u48 Z2253 48),Z5658,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3153 127),(R Z6895 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,(R Z4440 u103 103),Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5108 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z5782,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7062,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4664 u106 106) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,(R Z5236 u84 84),Z1905,Z1905⟩,⟨(R u113 Z2733 113),Z6108,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3619,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R (R (R Z7242 u18 18) u82 82) u94 94),(R u65 Z23 65)⟩,⟨(R u22 Z1085 22),(R Z4745 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u40 Z1935 40),(R (R Z5265 u84 84) u120 120),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6212 u18 18) u82 82),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3976 u76 76),(R Z7633 u94 94),(R u65 Z238 65)⟩,⟨Z1341,(R Z4919 u76 76),Z1341,Z1341⟩,⟨Z2146,Z5554,Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4216 u84 84),(R Z7756 u116 116),(R u15 Z518 15)⟩,⟨Z1499,(R Z5020 u76 76),Z1499,Z1499⟩,⟨Z2312,(R Z5714 u120 120),Z2312,Z2312⟩,⟨Z3214,(R Z6972 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4510,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1788,Z5146,Z1788,Z1788⟩,⟨(R u113 Z2536 113),(R (R Z5821 u103 103) u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,Z7133,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3745,(R (R (R Z7262 u18 18) u82 82) u116 116),(R u1 Z42 1)⟩,⟨Z1171,Z4817,Z1171,Z1171⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R (R Z5289 u84 84) u103 103) u120 120),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u49 Z2927 49),Z6456,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4076 u76 76),Z7656,(R u79 Z334 79)⟩,⟨Z1388,(R Z4952 u76 76),Z1388,Z1388⟩,⟨(R Z2210 u47 47),(R Z5591 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3091,Z6824,Z3091,Z3091⟩⟩,⟨⟨Z586,Z4320,Z7803,Z586⟩,⟨Z1516,(R (R Z5041 u76 76) u106 106),Z1516,Z1516⟩,⟨Z2347,(R (R Z5735 u106 106) u120 120),Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z7007 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4580 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1825 40),(R (R Z5169 u103 103) u120 120),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2596 49),(R Z5860 u120 120),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3510,Z7165,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R (R Z7286 u18 18) u82 82),(R u65 Z118 65)⟩,⟨Z1267,Z4863,Z1267,Z1267⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5464,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2979,Z6600,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z424 1),(R Z4124 u84 84),(R Z7691 u94 94),(R u1 Z424 1)⟩,⟨Z1405,(R Z4979 u76 76),Z1405,Z1405⟩,⟨Z2238,(R Z5630 u103 103),Z2238,Z2238⟩,⟨Z3120,Z6847,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z658 79),Z4384,Z7845,(R u79 Z658 79)⟩,⟨Z1629,(R (R Z5066 u84 84) u106 106),Z1629,Z1629⟩,⟨Z2373,(R Z5766 u103 103),Z2373,Z2373⟩,⟨(R u63 Z3266 63),(R (R Z7041 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4640 u103 103) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1859,(R Z5220 u84 84),Z1859,Z1859⟩,⟨Z2668,(R Z6054 u70 70),Z2668,Z2668⟩,⟨Z3579,(R (R Z7190 u18 18) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z174,Z3864,Z7361,Z174⟩,⟨Z1300,(R Z4887 u106 106),Z1300,Z1300⟩,⟨Z2125,Z5531,Z2125,Z2125⟩,⟨(R Z3012 u106 106),(R (R (R Z6714 u18 18) u70 70) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z472,Z4170,(R (R Z7727 u94 94) u116 116),Z472⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5001 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u48 Z2259 48),Z5663,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3164 127),(R (R (R Z6902 u18 18) u70 70) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R Z4458 u120 120),Z695,Z695⟩,⟨Z1734,Z5117,Z1734,Z1734⟩,⟨(R u49 Z2509 49),(R Z5791 u103 103),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z7096 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z979,Z4676,Z979,Z979⟩,⟨(R Z1918 u103 103),(R (R Z5240 u84 84) u106 106),(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R u113 Z2744 113),Z6136,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,(R (R (R Z7224 u18 18) u82 82) u116 116),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3704,(R (R (R Z7246 u18 18) u82 82) u94 94),(R u65 Z27 65)⟩,⟨Z1129,(R Z4760 u103 103),Z1129,Z1129⟩,⟨(R u40 Z1939 40),(R (R Z5269 u84 84) u103 103),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u63 Z2815 63),(R (R Z6225 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z263 22),Z4002,(R Z7639 u94 94),(R u22 Z263 22)⟩,⟨Z1364,(R (R Z4924 u76 76) u84 84),Z1364,Z1364⟩,⟨Z2150,(R Z5561 u103 103),Z2150,Z2150⟩,⟨(R u127 Z3062 127),(R (R Z6758 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4228 u84 84) u106 106),(R Z7760 u116 116),(R u15 Z531 15)⟩,⟨Z1504,(R Z5024 u76 76),Z1504,Z1504⟩,⟨Z2326,(R Z5718 u106 106),Z2326,Z2326⟩,⟨Z3224,(R (R Z6979 u70 70) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z745 79),(R Z4528 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1812 u103 103),(R Z5150 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2540 113),(R (R Z5836 u103 103) u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3439,Z7139,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R (R Z7267 u18 18) u82 82),(R u65 Z70 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R Z4823 u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨(R u40 Z1980 40),(R (R Z5293 u84 84) u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2943 113),(R Z6512 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,(R Z4088 u76 76),Z7665,Z353⟩,⟨Z1393,(R (R Z4963 u76 76) u120 120),Z1393,Z1393⟩,⟨Z2217,(R Z5601 u106 106),Z2217,Z2217⟩,⟨Z3095,Z6828,Z3095,Z3095⟩⟩,⟨⟨Z590,(R Z4342 u106 106),(R Z7809 u116 116),Z590⟩,⟨(R u22 Z1520 22),(R Z5050 u76 76),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u48 Z2351 48),(R Z5750 u120 120),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3253 127),(R Z7014 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4596 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1829 40),(R (R Z5175 u106 106) u120 120),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2632 113),Z5922,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,(R Z7170 u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R (R (R Z7290 u18 18) u82 82) u116 116),(R u65 Z129 65)⟩,⟨Z1282,(R Z4869 u106 106),Z1282,Z1282⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5491 u106 106) u120 120),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2987,Z6625,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),Z4136,(R Z7696 u94 94),(R u65 Z440 65)⟩,⟨Z1409,(R (R Z4983 u76 76) u103 103),Z1409,Z1409⟩,⟨(R u48 Z2243 48),(R Z5640 u120 120),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3124,Z6870,Z3124,Z3124⟩⟩,⟨⟨Z671,Z4404,Z671,Z671⟩,⟨(R u88 Z1650 88),(R Z5072 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2394,(R (R Z5771 u106 106) u120 120),Z2394,Z2394⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7045 u18 18) u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z925,(R Z4648 u103 103),Z925,Z925⟩,⟨(R Z1868 u116 116),(R Z5225 u84 84),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2706 49),(R Z6068 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R (R Z7194 u18 18) u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3874,(R Z7423 u94 94),(R Z190 u84 84)⟩,⟨(R Z1309 u18 18),(R Z4902 u120 120),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2133 u106 106),(R Z5535 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3016 u106 106),(R Z6729 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z483,Z4182,Z7735,Z483⟩,⟨Z1452,(R (R Z5005 u76 76) u106 106),Z1452,Z1452⟩,⟨Z2276,Z5671,Z2276,Z2276⟩,⟨Z3177,(R (R (R Z6907 u18 18) u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z710,Z4468,Z710,Z710⟩,⟨Z1750,Z5128,Z1750,Z1750⟩,⟨(R u49 Z2524 49),(R Z5797 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7107 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z1023,(R Z4700 u120 120),Z1023,Z1023⟩,⟨(R Z1923 u103 103),(R Z5247 u84 84),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u22 Z2766 22),Z6156,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3644,(R (R Z7228 u18 18) u82 82),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35184 ok35184)
