import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s28505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362632278) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 1008923970718318644) (lf 57727649128487) (lf 57727649128487)) (node (lf 63227623530515) (lf 882798990016725000) (lf 63227623530515) (lf 63227623530515)) (node (lf 134706416615636) (lf 891802893152731172) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1946296333) (lf 783705508321542160) (lf 1946296333) (lf 1946296333)) (node (lf 102816619585683) (lf 12818645000) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961290) (lf 6125057699778824273932) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248952545) (lf 1098976173398310960) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838659603) (lf 119858042454056) (lf 5838659603) (lf 5838659603)) (node (lf 67623924949035) (lf 1098968476817285156) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925351) (lf 90169885982756) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 945853785262669874) (lf 3359031) (lf 3359031))) (node (node (lf 1269903) (lf 12214829110) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 1098987173548294214) (lf 1728707) (lf 1728707)) (node (lf 8389533805) (lf 1062958373643583558) (lf 8389533805) (lf 8389533805)) (node (lf 3260777) (lf 8707854105766852788298) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1335443) (lf 10939760692) (lf 1335443) (lf 1335443)) (node (lf 12349415590) (lf 8265105220901695832128) (lf 12349415590) (lf 12349415590)) (node (lf 8929206032956583854226) (lf 891810587452260360) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121032761) (lf 1062940778772693030) (lf 8121032761) (lf 8121032761))) (node (node (lf 11745239183) (lf 1080943083460100112) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299813) (lf 909804096918732812) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555816989) (lf 8707628891700623392780) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293449) (lf 107759119401008) (lf 3293449) (lf 3293449))) (node (node (lf 6107389979) (lf 8265006128515753967656) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 108864469516336) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 93468421324842) (lf 7852564517) (lf 7852564517)) (node (lf 3195205) (lf 8707773031077955321912) (lf 3195205) (lf 3195205))) (node (node (lf 6510092321) (lf 116562057658446) (lf 6510092321) (lf 6510092321)) (node (lf 14430036103) (lf 120953259155548) (lf 14430036103) (lf 14430036103)) (node (lf 16175194319) (lf 6789149506826970382372) (lf 16175194319) (lf 16175194319)) (lf 3342709))) (node (node (node (lf 1105927) (lf 1080987066810892384) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 8265123246295321624660) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 945859281344233480) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329235005) (lf 8707854085975643488294) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10035172900632860393480) (lf 116558702215196) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 105015307042866) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890978005) (lf 9002812825677532119052) (lf 123709890978005) (lf 123709890978005)) (node (lf 3440925) (lf 1098993765584617520) (lf 3440925) (lf 3440925))) (node (node (lf 10478164998020239958028) (lf 1008898683561574440) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 105565801365660) (lf 1062954527366152242) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040911015) (lf 891810592686915634) (lf 16040911015) (lf 16040911015)) (node (lf 3490127) (lf 909830485801779260) (lf 3490127) (lf 3490127))) (node (node (lf 1351717) (lf 14362280022) (lf 1351717) (lf 1351717)) (node (lf 7315628107) (lf 882782497342062600) (lf 7315628107) (lf 7315628107)) (node (lf 13577380161132188991536) (lf 945846087204601892) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3408255))) (node (node (node (lf 2885787659) (lf 756683910557270032) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446959) (lf 131949717815408) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116066455) (lf 1098999263142838280) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056431) (lf 8707709972986590625834) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 837755300919853084) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 860278799299035172) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 882782499758440460) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7453367409167124955186) (lf 3227943) (lf 3227943))) (node (node (lf 8117288054694580748428) (lf 12482723892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288176160) (lf 909834889686761540) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742795) (lf 882808890990297148) (lf 7315742795) (lf 7315742795)) (node (lf 3342685) (lf 9002956971651933814852) (lf 3342685) (lf 3342685))) (node (node (lf 96218610196615) (lf 8265105211006091182126) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040714443) (lf 747687700647411720) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 7231952429390097743908) (lf 16309182643) (lf 16309182643)) (lf 1080953531236483100)))) (node (node (node (node (lf 155659) (lf 15033720928) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 7822284278442500816950) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020455122562727954) (lf 97859890708488) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 9002920925262728740900) (lf 8121147447) (lf 8121147447))) (node (node (lf 702640716170477700) (lf 8043708236831480463376) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089971177395601554) (lf 129749620613128) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439131) (lf 7231862344203410636812) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 101162049536048) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 11275305000) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 860288695038050342) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 882795696850763812) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 1062947375842918450) (lf 3359035) (lf 3359035))) (node (node (lf 1564815) (lf 123157785346106) (lf 1564815) (lf 1564815)) (node (lf 14295801989) (lf 111063493050442) (lf 14295801989) (lf 14295801989)) (node (lf 131957302051044) (lf 1062960572666839114) (lf 131957302051044) (lf 131957302051044)) (node (lf 3244397) (lf 990907373722501202) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2483101701) (lf 1080966176089964602) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 1080969472007602240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5704933445) (lf 97863514603528) (lf 5704933445) (lf 5704933445)) (node (lf 8389615723) (lf 9002812839971183280166) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745222791) (lf 7084306414808068325404) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 105012756545548) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 891789696731316236) (lf 68725718605853) (lf 68725718605853)) (node (lf 3375377) (lf 945864778902454320) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 927833890537193512) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 134153237332016) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676901) (lf 103364025614384) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 9003002001051137835064) (lf 3162439) (lf 3162439))) (node (node (lf 12953329809) (lf 131955220676686) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 134153237332072) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 747687705076613156) (lf 16040911055) (lf 16040911055)) (lf 3424633))) (node (node (node (lf 4765048839) (lf 10939760760) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 8265123247394833252438) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330671253) (lf 1098981670956531720) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658288700) (lf 9003074048749571244070) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805715085) (lf 131951865233436) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 107762072412228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135155924) (lf 828739304229896204) (lf 123160135155924) (lf 123160135155924)) (node (lf 3408159) (lf 129749620686896) (lf 3408159) (lf 3408159))) (node (node (lf 121506572230797) (lf 11677368366) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 891817741928415288) (lf 516155) (lf 516155)) (node (lf 1108016365720617126) (lf 97866467835954) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277139) (lf 8707854098070271393852) (lf 3277139) (lf 3277139))) (node (node (lf 10773348927598900822020) (lf 14630715482) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6241689613) (lf 1098955282677071880) (lf 6241689613) (lf 6241689613)) (node (lf 1990771) (lf 1098968476816900132) (lf 1990771) (lf 1990771)) (lf 3539327))) (node (node (node (lf 5033517067) (lf 102264245534736) (lf 5033517067) (lf 5033517067)) (node (lf 62125695639569) (lf 105014366601224) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568553853078) (lf 738671712144752652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1958111) (lf 8707755008982864412714) (lf 1958111) (lf 1958111))) (node (node (lf 14161436819) (lf 981870488995971100) (lf 14161436819) (lf 14161436819)) (node (lf 8120705081) (lf 801730900001177636) (lf 8120705081) (lf 8120705081)) (node (lf 1153045214564941984) (lf 8117477196528920117260) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195179) (lf 8707746006181656166450) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615890572) (lf 14630469684) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 107759119622212) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846266603) (lf 990895282047385660) (lf 16846266603) (lf 16846266603)) (node (lf 3440993) (lf 1062957271447568452) (lf 3440993) (lf 3440993))) (node (node (lf 127005875364007) (lf 1008901982096457774) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 882795691481792520) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 64329148440629) (lf 7231970443788607258660) (lf 64329148440629) (lf 64329148440629)) (lf 1008898681950724136)))) (node (node (node (node (lf 1138821) (lf 16107462768) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 864793391358541882) (lf 31339370061833) (lf 31339370061833)) (node (lf 118211795902611) (lf 108856349163528) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 1062939679261524004) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771370446980) (lf 954842294161932304) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339638579237) (lf 81373256474636) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029675210) (lf 8707601870102859120652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 909830483788398640) (lf 3260675) (lf 3260675))) (node (node (lf 270345) (lf 954855485616848936) (lf 270345) (lf 270345)) (node (lf 138001394393259) (lf 1098983323579875366) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 1098968478964940836) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 8707709980683172020280) (lf 3375425) (lf 3375425))) (node (node (lf 2214830097) (lf 113262583201856) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 1098989367538212938) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 1098993767732379730) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 1098999263142936668) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630814725) (lf 105564056027200) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715851) (lf 8043744299713359953998) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327135158341) (lf 909828284765110280) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315739) (lf 8117414160427787976742) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 8855193845887406506012) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1098955282677751820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 76972793659404) (lf 8389402717) (lf 8389402717)) (node (lf 3522833) (lf 1098987168514752560) (lf 3522833) (lf 3522833))) (node (node (lf 14698111115) (lf 954855488033030184) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311925) (lf 882803388063408178) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099008066820014244) (lf 115458653700144) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342663) (lf 7453367414664683094076) (lf 3342663) (lf 3342663))) (node (node (lf 303139) (lf 119860995244116) (lf 303139) (lf 303139)) (node (lf 1053962173398212802) (lf 81373255794696) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 765702103586127908) (lf 1974385) (lf 1974385)) (lf 3375485))) (node (node (node (lf 13355901063) (lf 8855139796094808195088) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 1008923972597448790) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990909030104334484) (lf 1062957271447273480) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007735) (lf 1098971775351783466) (lf 1007735) (lf 1007735))) (node (node (lf 5570224147) (lf 837755296490618908) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136309) (lf 115461539922002) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 7305757406889440149516) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 7231952437086679138354) (lf 3178789) (lf 3178789))) (node (node (lf 103914654638221) (lf 113261375242286) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 105015709335608) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 882806691967041592) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211609) (lf 9003074060844199149628) (lf 3211609) (lf 3211609))) (node (node (lf 1026913085091496068) (lf 15033401440) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1495254456089526284) (lf 97866467393544) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16577896691) (lf 7305712384087305895972) (lf 16577896691) (lf 16577896691)) (lf 89619861766160))) (node (node (node (lf 13624254603) (lf 117657408552976) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 97862910623752) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 794711) (lf 846758103201841164) (lf 794711) (lf 794711)) (node (lf 8658067569) (lf 1062942977796407338) (lf 8658067569) (lf 8658067569))) (node (node (lf 85771907383428) (lf 95668786282536) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897448) (lf 891802892548751396) (lf 105565532897448) (lf 105565532897448)) (node (lf 942183) (lf 945832894541742092) (lf 942183) (lf 942183)) (node (lf 3506479) (lf 8117459203021131530290) (lf 3506479) (lf 3506479))) (node (node (lf 221207) (lf 1015860) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 909835982755938374) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 909834886801080388) (lf 16040943787) (lf 16040943787)) (node (lf 3539297) (lf 945864780378947654) (lf 3539297) (lf 3539297))) (node (node (lf 8486322021408760414342) (lf 100063611633716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16175079631) (lf 1098968476816801800) (lf 16175079631) (lf 16175079631)) (node (lf 68727329300533) (lf 8707709969688055742500) (lf 68727329300533) (lf 68727329300533)) (lf 11678277678)))) (node (node (node (node (lf 1204359) (lf 1335416) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 927847084408291392) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410953375891) (lf 6979715080) (lf 120410953375891) (lf 120410953375891)) (node (lf 1112522164304265398) (lf 801731996492890150) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5301739535) (lf 8855419019271705673744) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412517) (lf 846753702135431180) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956382669815962) (lf 8707610877302113878028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 1062952873400696880) (lf 3326211) (lf 3326211))) (node (node (lf 3959660571) (lf 819747499211669544) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 909820589593149482) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 1098969578476568614) (lf 7852630117) (lf 7852630117)) (node (lf 3506497) (lf 882806689014251576) (lf 3506497) (lf 3506497))) (node (node (lf 532513) (lf 123158187999296) (lf 532513) (lf 532513)) (node (lf 98531217821735768159698950) (lf 1062964968028889170) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 129752305074280) (lf 7584210991) (lf 7584210991)) (lf 3506545))) (node (node (node (lf 11074183301) (lf 116559172304980) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578863022218) (lf 8265123242996786741326) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045637) (lf 1098979471933243400) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846119099) (lf 8707745999584586399782) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143082815497) (lf 100066027552796) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107859607) (lf 91269397995558) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 7231925394598193938444) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 1098989367538040880) (lf 3424537) (lf 3424537))) (node (node (lf 10478164982626875817996) (lf 8265123222106065813544) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115557187741) (lf 909824987639660594) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274535) (lf 134150351650864) (lf 7047274535) (lf 7047274535)) (node (lf 3359055) (lf 9002893916859104002108) (lf 3359055) (lf 3359055))) (node (node (lf 1351843) (lf 14228095060) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 76969035268104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 846766893926055972) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506557))) (node (node (node (lf 1140924421) (lf 7895963147455695224848) (lf 1140924421) (lf 1140924421)) (node (lf 35737416622121) (lf 1008926171620704346) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 111057654333448) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 7231952432688632627242) (lf 2105591) (lf 2105591))) (node (node (lf 10134659219) (lf 1080949679992504348) (lf 10134659219) (lf 10134659219)) (node (lf 3825655849) (lf 12819005544) (lf 3825655849) (lf 3825655849)) (node (lf 1843423) (lf 8707709956493916209164) (lf 1843423) (lf 1843423)) (node (lf 3309861) (lf 846774593460338738) (lf 3309861) (lf 3309861))) (node (node (lf 121506572181645) (lf 131953073193006) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222010417) (lf 909830485197799484) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282196226605860044840) (lf 990893083024130104) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391835) (lf 8707773037675025088580) (lf 3391835) (lf 3391835))) (node (node (lf 88858040197222780681601030) (lf 819750793317351470) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322848423038629232654) (lf 120956211920904) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880275) (lf 801730900605157412) (lf 16577880275) (lf 16577880275)) (lf 89619862323216))) (node (node (node (lf 13624369291) (lf 9664659472) (lf 13624369291) (lf 13624369291)) (node (lf 30240126951443) (lf 115461539381256) (lf 30240126951443) (lf 30240126951443)) (node (lf 991329) (lf 990873291277959180) (lf 991329) (lf 991329)) (node (lf 8658034753) (lf 882803388063301680) (lf 8658034753) (lf 8658034753))) (node (node (lf 954848892909928580) (lf 105564391079976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886417576) (lf 105014367158308) (lf 12886417576) (lf 12886417576)) (node (lf 1925349) (lf 9003001976861882023948) (lf 1925349) (lf 1925349)) (node (lf 3309873) (lf 909824988243640370) (lf 3309873) (lf 3309873))) (node (node (lf 1319063) (lf 119858981978166) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 990900776048754758) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 1062957274131955780) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342691) (lf 1098987168515031110) (lf 3342691) (lf 3342691))) (node (node (lf 31338833174565) (lf 1008911876090232884) (lf 31338833174565) (lf 31338833174565)) (node (lf 1843345) (lf 91266444738568) (lf 1843345) (lf 1843345)) (node (lf 112434676543674628493180980) (lf 882795693897973796) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 12886237248))))) (node (node (node (node (node (lf 155653) (lf 14362894422) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 1008926169741606964) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222141603906) (lf 891806189405683720) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 134706416615636) (lf 8117477209723059650596) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 9887580933094851559428) (lf 927820693310439440) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 6980100104) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 738667307924226060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248952513) (lf 882806686598234160) (lf 17248952513) (lf 17248952513))) (node (node (lf 5838921751) (lf 123156577386536) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949019) (lf 860280998456541222) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990887) (lf 801730903557947428) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 9002956961756329164850) (lf 3424567) (lf 3424567))) (node (node (lf 1564827) (lf 105565599039546) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 1098987168514957382) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 1098987170662613062) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309929) (lf 1062960569982451786) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7158066364012550996100) (lf 1080963977066709046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12349415588) (lf 963875881427320896) (lf 12349415588) (lf 12349415588)) (node (lf 8929206034056095482002) (lf 909824986230177800) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 6936777503711955402790) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892722831) (lf 79173159682064) (lf 13892722831) (lf 13892722831)) (node (lf 11363464596172608782372) (lf 945832893937762316) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6241869909) (lf 801717702841729036) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 1062957271447273520) (lf 3326217) (lf 3326217))) (node (node (lf 10537361555) (lf 864783495485456424) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 115461539381296) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778560549) (lf 1062942980480794666) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 8117513249515194957880) (lf 3260741) (lf 3260741))) (node (node (lf 10805813393) (lf 117661569302606) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 1062970465587028060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 6936723459416915230756) (lf 16175194287) (lf 16175194287)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 123156242038880) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 981901275321548884) (lf 61026049810471) (lf 61026049810471)) (node (lf 117112149942421) (lf 990895278289027080) (lf 117112149942421) (lf 117112149942421)) (node (lf 68726792364093) (lf 9003001991155533185062) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10035244966473436872716) (lf 117658213859356) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 9076653869361651925158) (lf 97866467762226) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 7231952416195958210572) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490077) (lf 120953259130928) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 1008898683830009896) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685099164) (lf 1062947375842844722) (lf 12685099164) (lf 12685099164)) (node (lf 16577781959) (lf 909824991196430386) (lf 16577781959) (lf 16577781959)) (node (lf 3539279) (lf 8707773033276978577468) (lf 3539279) (lf 3539279))) (node (node (lf 10773348927599102173218) (lf 14362312790) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6241738765) (lf 909804095508938760) (lf 6241738765) (lf 6241738765)) (node (lf 16175194349) (lf 990882084149395492) (lf 16175194349) (lf 16175194349)) (lf 3441023))) (node (node (node (lf 5033271307) (lf 95667175669776) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688721) (lf 76972189384712) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108007568553951430) (lf 129749620686856) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056383) (lf 882798992432857130) (lf 2056383) (lf 2056383))) (node (node (lf 14161207443) (lf 864776898684125212) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 747687704472633380) (lf 66524279119913) (lf 66524279119913)) (node (lf 12987084341976450695200) (lf 8707745985290935238668) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3309863) (lf 7748515314347014651954) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615939732) (lf 12885426228) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268019740704) (lf 909834883244310596) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 891816090245054524) (lf 7315742763) (lf 7315742763)) (node (lf 3318163) (lf 990899677141106756) (lf 3318163) (lf 3318163))) (node (node (lf 100616656707719) (lf 8855401021365870575662) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197967) (lf 90163174998024) (lf 13893197967) (lf 13893197967)) (node (lf 9224480056519836713138) (lf 828752498369429540) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89620667662364)))) (node (node (node (node (lf 286739) (lf 15033172035) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 864791192066850870) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020456222074355730) (lf 101158828245000) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 9002956954059747770404) (lf 7986798647) (lf 7986798647))) (node (node (lf 702640716170477700) (lf 927820696129224720) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376418857106) (lf 134153237331976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139083) (lf 7453223273088327909388) (lf 138003542139083) (lf 138003542139083)) (node (lf 3187075) (lf 1062950674377408560) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 819747494782468136) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 860290894061338662) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 891802896105521188) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 1098976173398753330) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140627507527822) (lf 131953878499386) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15369543813) (lf 111057654505546) (lf 15369543813) (lf 15369543813)) (node (lf 16108069098) (lf 1098989369685868618) (lf 16108069098) (lf 16108069098)) (node (lf 3342701) (lf 9003002015344788996178) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630585349) (lf 102265521111098) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 105561438748736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852433491) (lf 1062947375842476040) (lf 7852433491) (lf 7852433491)) (node (lf 8389615707) (lf 8707691956389057855526) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 7600815248872875294748) (lf 13892706439) (lf 13892706439)) (node (lf 93694038668630720082395158) (lf 76972794044428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321749) (lf 909804095509233676) (lf 6510321749) (lf 6510321749)) (node (lf 3408145) (lf 990900775847247920) (lf 3408145) (lf 3408145))) (node (node (lf 12550627475) (lf 7896161319033439420456) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 134148203995184) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 107762072191024) (lf 16443547845) (lf 16443547845)) (node (lf 3211591) (lf 1062950674377801784) (lf 3211591) (lf 3211591))) (node (node (lf 15100813457) (lf 13825409102) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 134148204068959) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 8707610890496253411364) (lf 16040911023) (lf 16040911023)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 6198808649475800924176) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 981902374564741206) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206549) (lf 909834881834975240) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672121417788) (lf 846770192460939306) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87970662170764) (lf 10469965852) (lf 87970662170764) (lf 87970662170764)) (node (lf 1515577) (lf 108864470155334) (lf 1515577) (lf 1515577)) (node (lf 123160135155868) (lf 8707691942095406694412) (lf 123160135155868) (lf 123160135155868)) (node (lf 3440927) (lf 134148204068912) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730843) (lf 100067235512366) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 909832140437930040) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 1062947378527305778) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293523) (lf 9003002003250161090620) (lf 3293523) (lf 3293523))) (node (node (lf 125905424130181) (lf 14630748250) (lf 125905424130181) (lf 125905424130181)) (node (lf 7315431437) (lf 90169885884424) (lf 7315431437) (lf 7315431437)) (node (lf 7852679251) (lf 6789203550022498926628) (lf 7852679251) (lf 7852679251)) (lf 734172510832263184))) (node (node (node (lf 9597722763) (lf 105562780467216) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446929) (lf 90166329114632) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798001593970114710) (lf 81373256089612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1958079) (lf 8707773023381373927466) (lf 1958079) (lf 1958079))) (node (node (lf 7748434236364146507923) (lf 1008892086491807772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 828752497765449764) (lf 8120639529) (lf 8120639529)) (node (lf 843877) (lf 909804097522712588) (lf 843877) (lf 843877)) (node (lf 3244331) (lf 9002893911361545863218) (lf 3244331) (lf 3244331))) (node (node (lf 270363) (lf 15033172020) (lf 270363) (lf 270363)) (node (lf 1153027620231151800) (lf 1062957277017636932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726091) (lf 103364025974844) (lf 15906726091) (lf 15906726091)) (node (lf 3473761) (lf 1098986069003403332) (lf 3473761) (lf 3473761))) (node (node (lf 6715398561535624495238) (lf 1080959576402952238) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1843407) (lf 990882084149297160) (lf 1843407) (lf 1843407)) (node (lf 68727597867093) (lf 7453331372673524531236) (lf 68727597867093) (lf 68727597867093)) (lf 1080956280485314600)))) (node (node (node (node (lf 1204357) (lf 16107044931) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 8265069188806141919290) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605361361107) (lf 111055640854536) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 1098968476817358884) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771571798148) (lf 8265105194513416765456) (lf 85771571798148) (lf 85771571798148)) (node (lf 64325255864371) (lf 738667311078342668) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 9002749775282748817420) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3285391) (lf 945859281344233520) (lf 3285391) (lf 3285391))) (node (node (lf 466953) (lf 1008898681950601256) (lf 466953) (lf 466953)) (node (lf 102816351084699) (lf 860285396771553322) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 846767999343362086) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 9002857885863061717048) (lf 3408193) (lf 3408193))) (node (node (lf 4362346525) (lf 116561118134336) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 990907373118521426) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211051) (lf 120956212019292) (lf 7584211051) (lf 7584211051)) (node (lf 3441009) (lf 9003074078436385194076) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000375941) (lf 954876381639639118) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 8265105228598277226574) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241820741) (lf 990893079265738760) (lf 6241820741) (lf 6241820741)) (node (lf 16846315707) (lf 846767996390572070) (lf 16846315707) (lf 16846315707))) (node (node (lf 9346855575561) (lf 756690507627036700) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 105014367518756) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 1062926485121531916) (lf 6510321693) (lf 6510321693)) (node (lf 3391763) (lf 990902974870536240) (lf 3391763) (lf 3391763))) (node (node (lf 14698373275) (lf 954855488301465640) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 882803389875388466) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 120956211920944) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 8117450201319434911804) (lf 3162443) (lf 3162443))) (node (node (lf 319523) (lf 123159530176596) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 738667307118723080) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913457) (lf 8707628904894762926116) (lf 62129856913457) (lf 62129856913457)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 92368640737296) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 1080981566367072342) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364884) (lf 1098986069003108360) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007727) (lf 7231925411090868355114) (lf 1007727) (lf 1007727))) (node (node (lf 5570256915) (lf 864776894657495068) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558569) (lf 115458653806674) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 7453331359479384997900) (lf 778331) (lf 778331)) (node (lf 3195173) (lf 9002839868166017318962) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682637) (lf 116559910174766) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 1098983324787834936) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820840) (lf 891813891221798968) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277145) (lf 891820485338775620) (lf 3277145) (lf 3277145))) (node (node (lf 125355399856260) (lf 16107110512) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495254456089477132) (lf 101165002326024) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16846332147) (lf 7453286336677250744356) (lf 16846332147) (lf 16846332147)) (lf 837759150552727568))) (node (node (node (lf 11476787339) (lf 119856431841296) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333628944) (lf 107758515421192) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 991319) (lf 882786900220870668) (lf 991319) (lf 991319)) (node (lf 8658067553) (lf 9003074050948594499626) (lf 8658067553) (lf 8658067553))) (node (node (lf 954848892909928580) (lf 11274715176) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886417590) (lf 909817291058266148) (lf 12886417590) (lf 12886417590)) (node (lf 942187) (lf 8707809035685718540300) (lf 942187) (lf 942187)) (node (lf 3178801) (lf 891810589734125618) (lf 3178801) (lf 3178801))) (node (node (lf 221199) (lf 105565330604086) (lf 221199) (lf 221199)) (node (lf 565315) (lf 945864786217418822) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 945863683820109892) (lf 16846250187) (lf 16846250187)) (node (lf 3162467) (lf 990900776652734534) (lf 3162467) (lf 3162467))) (node (node (lf 8486322024707295297670) (lf 1080966172666970164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101190289) (lf 91262686642184) (lf 15101190289) (lf 15101190289)) (node (lf 68727329169461) (lf 9002857874867945439268) (lf 68727329169461) (lf 68727329169461)) (lf 1335348)))) (node (node (node (node (lf 1335431) (lf 983107) (lf 1335431) (lf 1335431)) (node (lf 101166412513444) (lf 8855392024062220468288) (lf 101166412513444) (lf 101166412513444)) (node (lf 8929206034056162730178) (lf 129749620228104) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121131113) (lf 846767993437683750) (lf 8121131113) (lf 8121131113))) (node (node (lf 5301985295) (lf 981863891926204432) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286629) (lf 882810539720867852) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810525) (lf 9002758782482003574796) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 1098981670956531760) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 7822284270745919422504) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 1098983323848310826) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 801734202092830762) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 8707746009480191049784) (lf 3522881) (lf 3522881))) (node (node (lf 794657) (lf 131954281152576) (lf 794657) (lf 794657)) (node (lf 14430101703) (lf 1098993770618060882) (lf 14430101703) (lf 14430101703)) (node (lf 7449731119) (lf 134150351650920) (lf 7449731119) (lf 7449731119)) (lf 3539313))) (node (node (node (lf 13221666949) (lf 1008923975214694486) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 1008919574282502222) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785989) (lf 882808885621522440) (lf 121510330785989) (lf 121510330785989)) (node (lf 1130536563082215610) (lf 9002893904764476096550) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 26939175837705) (lf 102265050841116) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669479) (lf 105014770171946) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556701) (lf 8117369110137863028748) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490073) (lf 990907372917112880) (lf 3490073) (lf 3490073))) (node (node (lf 10478164998020239958042) (lf 8855419032465845207080) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 105565801365660) (lf 945860937054306354) (lf 105565801365660) (lf 105565801365660)) (node (lf 7449927751) (lf 828760197903614002) (lf 7449927751) (lf 7449927751)) (node (lf 3408207) (lf 7453376421863937851452) (lf 3408207) (lf 3408207))) (node (node (lf 1368227) (lf 119861129461846) (lf 1368227) (lf 1368227)) (node (lf 6241738821) (lf 801717702841434120) (lf 6241738821) (lf 6241738821)) (node (lf 13577312605488510992432) (lf 882795691481890852) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539325))) (node (node (node (lf 2751602697) (lf 8043537100045640073232) (lf 2751602697) (lf 2751602697)) (node (lf 26941189333009) (lf 119855089909850) (lf 26941189333009) (lf 26941189333009)) (node (lf 5839151175) (lf 1062960569982205960) (lf 5839151175) (lf 5839151175)) (node (lf 2105583) (lf 8707691958588081111082) (lf 2105583) (lf 2105583))) (node (node (lf 10403094675) (lf 85770228891676) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 9932963935) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 9002857861673805905932) (lf 1827035) (lf 1827035)) (node (lf 3326245) (lf 8707709977384637136946) (lf 3326245) (lf 3326245))) (node (node (lf 121508719730837) (lf 11677925422) (lf 121508719730837) (lf 121508719730837)) (node (lf 96716463925156082222497824) (lf 945859282216828988) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13282196226605860028456) (lf 101165002719288) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490139) (lf 9002920942854914785348) (lf 3490139) (lf 3490139))) (node (node (lf 88859811084653856798556166) (lf 864786794020339758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339945998) (lf 9932963848) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 8707664933691781955620) (lf 16577880243) (lf 16577880243)) (lf 10940022812))) (node (node (node (lf 13624500363) (lf 9664692240) (lf 13624500363) (lf 13624500363)) (node (lf 63225610018867) (lf 115455096930312) (lf 63225610018867) (lf 63225610018867)) (node (lf 1549304248956272724) (lf 81373256548364) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8657969249) (lf 891810587452260400) (lf 8657969249) (lf 8657969249))) (node (node (lf 116558702747780) (lf 113260972589096) (lf 116558702747780) (lf 116558702747780)) (node (lf 1531963) (lf 90166933577764) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 1062926485121990668) (lf 1990885) (lf 1990885)) (node (lf 3326257) (lf 8707773027779420438578) (lf 3326257) (lf 3326257))) (node (node (lf 1319055) (lf 123157516910646) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 108864469794886) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 1098986071150985284) (lf 1941613) (lf 1941613)) (node (lf 3178857) (lf 9003074066341757288518) (lf 3178857) (lf 3178857))) (node (node (lf 22542605918217) (lf 105561169854516) (lf 22542605918217) (lf 22542605918217)) (node (lf 1974417) (lf 1062940778772611080) (lf 1974417) (lf 1974417)) (node (lf 134706416615636) (lf 8707745998485074772004) (lf 134706416615636) (lf 134706416615636)) (lf 12885450816))))) (node (node (node (node (node (lf 90119) (lf 14631067738) (lf 90119) (lf 90119)) (node (lf 31339370061861) (lf 123153624596532) (lf 31339370061861) (lf 31339370061861)) (node (lf 102157552558725185994768402) (lf 93465468026888) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443539668) (lf 909817291662245924) (lf 16443539668) (lf 16443539668))) (node (node (lf 86321394720907) (lf 1080943082922737680) (lf 86321394720907) (lf 86321394720907)) (node (lf 837769598262853778) (lf 129749620350984) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439179) (lf 6789140486433576091660) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248821441) (lf 909828284765110320) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159251) (lf 131952670539816) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 105014500917286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990891) (lf 828752501322219556) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 990889781536456754) (lf 3506487) (lf 3506487))) (node (node (lf 1237135) (lf 113262180548666) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 945866985240674378) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957302051044) (lf 990902978628780106) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342697) (lf 1098989367538286666) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1089541) (lf 100066497855542) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 981890279936835648) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1744981) (lf 945853783786012680) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 7231925408891845099558) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 92369446043676) (lf 11745222795) (lf 11745222795)) (node (lf 11363716799950966136882) (lf 990868890211549196) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389369947) (lf 828739301008605196) (lf 8389369947) (lf 8389369947)) (node (lf 3195149) (lf 1098986069003108400) (lf 3195149) (lf 3195149))) (node (node (lf 10537361547) (lf 864783495753891880) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 12818645040) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443613413) (lf 97866467393584) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 990893080071340088) (lf 3293509) (lf 3293509))) (node (node (lf 12953329821) (lf 119860592590926) (lf 12953329821) (lf 12953329821)) (node (lf 1630405) (lf 1098999263142862940) (lf 1630405) (lf 1630405)) (node (lf 16040943823) (lf 7231871364596804927524) (lf 16040943823) (lf 16040943823)) (lf 3375481))) (node (node (node (lf 2617319431) (lf 123156242071648) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 8855446078252865290324) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319253) (lf 103361072824328) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672658419804) (lf 1062940778773151782) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035244966473436872712) (lf 119857237147676) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9076653869361651925142) (lf 105015709696056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733455517) (lf 7453313345080875483148) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522845) (lf 1062970465587003440) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186389) (lf 1080956277599633448) (lf 103914386186389) (lf 103914386186389)) (node (lf 12886450332) (lf 1098983324385181746) (lf 12886450332) (lf 12886450332)) (node (lf 16577781927) (lf 945853788215459890) (lf 16577781927) (lf 16577781927)) (node (lf 3162451) (lf 9002920938456868274236) (lf 3162451) (lf 3162451))) (node (node (lf 10773348921001831055364) (lf 123159932829786) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315480589) (lf 76972793364488) (lf 7315480589) (lf 7315480589)) (node (lf 17248952557) (lf 90166933192740) (lf 17248952557) (lf 17248952557)) (lf 3473791))) (node (node (node (lf 5033287691) (lf 9664102416) (lf 5033287691) (lf 5033287691)) (node (lf 35737416572945) (lf 12819005448) (lf 35737416572945) (lf 35737416572945)) (node (lf 999917328870719638) (lf 134148204068872) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023663) (lf 8707746001783609655338) (lf 2023663) (lf 2023663))) (node (node (lf 12013756563) (lf 8265096193911231774748) (lf 12013756563) (lf 12013756563)) (node (lf 8120639541) (lf 860280998322323492) (lf 8120639541) (lf 8120639541)) (node (lf 17248821469) (lf 9002893890470824935436) (lf 17248821469) (lf 17248821469)) (node (lf 3326247) (lf 8117450195821876772914) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615939724) (lf 13825065012) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 945863680263340100) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181262891) (lf 909830488754569276) (lf 7181262891) (lf 7181262891)) (node (lf 3375457) (lf 8707854102468317904964) (lf 3375457) (lf 3375457))) (node (node (lf 127005875314855) (lf 963865985822670894) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040714439) (lf 828752495148040200) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 8707691955289546227748) (lf 2007157) (lf 2007157)) (lf 11275624488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033983072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 954863184614424630) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953392339) (lf 103358119936008) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 990882084955062308) (lf 7986667575) (lf 7986667575))) (node (node (lf 79174300680324) (lf 8265096187314162008080) (lf 79174300680324) (lf 79174300680324)) (node (lf 8929061901273685835922) (lf 134148203995144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 8117306059743079727116) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 1098979471933243440) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 864783491727261736) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 105014501376038) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 90169886441508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277117) (lf 9003074055346641010738) (lf 3277117) (lf 3277117))) (node (node (lf 1318945) (lf 12483231802) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 1062960575552520266) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906717924) (lf 990907376675291218) (lf 15906717924) (lf 15906717924)) (node (lf 3285391) (lf 1062964968028962898) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 1080969474624847936) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 8265096221399022469198) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995625029) (lf 1098976173398310920) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 7231970444888118886438) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 8043537106642709839900) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855654) (lf 1062926485121654796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057749) (lf 945832893065068556) (lf 68725987057749) (lf 68725987057749)) (node (lf 3457297) (lf 108858631045168) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 8265096200508301541416) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 860288695843356722) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 108861583835184) (lf 16443547813) (lf 16443547813)) (node (lf 3260743) (lf 1098979471933636664) (lf 3260743) (lf 3260743))) (node (node (lf 15101075617) (lf 13825441870) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 1099008064269221996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 6567806592340562624548) (lf 16040714415) (lf 16040714415)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 8855446079352376918102) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 990899676335603720) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792886373586534460) (lf 882798990016774186) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1204243) (lf 10469998620) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 108861584040006) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510666338460) (lf 9002839847275296391180) (lf 121510666338460) (lf 121510666338460)) (node (lf 3490079) (lf 1099008059235991600) (lf 3490079) (lf 3490079))) (node (node (lf 88521223348365) (lf 102266258800686) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 945860937456959544) (lf 516143) (lf 516143)) (node (lf 66528037642341) (lf 1098976175546335282) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342675) (lf 1062952873401057340) (lf 3342675) (lf 3342675))) (node (node (lf 92370051022980) (lf 131956428636256) (lf 92370051022980) (lf 92370051022980)) (node (lf 7315628045) (lf 91269397528584) (lf 7315628045) (lf 7315628045)) (node (lf 7852679219) (lf 6936777502612443775012) (lf 7852679219) (lf 7852679219)) (lf 10939924496))) (node (node (node (lf 10403029131) (lf 113259361976336) (lf 10403029131) (lf 10403029131)) (node (lf 11215908654132681310224) (lf 105014769303560) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 712789) (lf 801722106928054284) (lf 712789) (lf 712789)) (node (lf 9445859000902036996286) (lf 8707809052178392956970) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 117108525670547) (lf 1008892086760243228) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719529) (lf 882795693293994020) (lf 106115288719529) (lf 106115288719529)) (node (lf 942181) (lf 8707773006888699510796) (lf 942181) (lf 942181)) (node (lf 3326251) (lf 7453376416366379712562) (lf 3326251) (lf 3326251))) (node (node (lf 270351) (lf 16107044916) (lf 270351) (lf 270351)) (node (lf 9445602264933595545760) (lf 1062957271447494724) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726059) (lf 1062952876085444668) (lf 15906726059) (lf 15906726059)) (node (lf 3490145) (lf 9003074065242245660740) (lf 3490145) (lf 3490145))) (node (node (lf 8486322024707362447522) (lf 864791188308672564) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1974479) (lf 90166933094408) (lf 1974479) (lf 1974479)) (node (lf 68727597867061) (lf 8117414159328276348964) (lf 68727597867061) (lf 68727597867061)) (lf 92369916461096)))) (node (node (node (node (lf 1335429) (lf 16107724912) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 8265123232001670463546) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410819158163) (lf 115454224236552) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 9003074047650059616292) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 963849493148254224) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 765688908842614796) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675162) (lf 747674507178983436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 990895278289027120) (lf 3293443) (lf 3293443))) (node (node (lf 1261038684136980488) (lf 92367298658344) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 138001260109995) (lf 882810541734133802) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 91269398069286) (lf 7047258181) (lf 7047258181)) (node (lf 3440961) (lf 7453367412465659838520) (lf 3440961) (lf 3440961))) (node (node (lf 6509830173) (lf 117660629778496) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 115461539561554) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211047) (lf 1062970468271489116) (lf 7584211047) (lf 7584211047)) (node (lf 3457393) (lf 1099008059235991656) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074117765) (lf 113260637421646) (lf 11074117765) (lf 11074117765)) (node (lf 1053944579064422562) (lf 963883578008715342) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852499029) (lf 101162049536008) (lf 7852499029) (lf 7852499029)) (node (lf 16846250203) (lf 8707709970787567370278) (lf 16846250203) (lf 16846250203))) (node (node (lf 26939175854093) (lf 95667980976156) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957911) (lf 90169886367780) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 1098955282677366796) (lf 68725987057693) (lf 68725987057693)) (node (lf 3375385) (lf 111057654333488) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 8265105207707556298792) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 1004410480989077554) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986815079) (lf 9932963888) (lf 7986815079) (lf 7986815079)) (node (lf 3342667) (lf 882808888037507132) (lf 3342667) (lf 3342667))) (node (node (lf 352291) (lf 131955623329876) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 747674506507681800) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695729) (lf 801730896981262372) (lf 62129722695729) (lf 62129722695729)) (lf 3416479))) (node (node (node (lf 891803995751956615) (lf 756683905725431824) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1071961176664227982) (lf 117656066654294) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098995421161226388) (lf 108858631045128) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 115457138689183988937637950) (lf 8707664936990316838954) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570453523) (lf 927827290380206108) (lf 5570453523) (lf 5570453523)) (node (lf 4362543159) (lf 120959098060892) (lf 4362543159) (lf 4362543159)) (node (lf 778327) (lf 8117414146134136815628) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 7453331380370105925682) (lf 3227941) (lf 3227941))) (node (node (lf 121508719763613) (lf 119858445107246) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 882810542942093372) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 909828289731313720) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293529) (lf 8117477227315245695044) (lf 3293529) (lf 3293529))) (node (node (lf 1368103) (lf 16107143280) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 103364025614344) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 7748434241857140441124) (lf 16443662547) (lf 16443662547)) (lf 864780748316999696))) (node (node (node (lf 13624270987) (lf 123154966773776) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 108864469516296) (lf 1466419) (lf 1466419)) (node (lf 794709) (lf 891794099475628044) (lf 794709) (lf 794709)) (node (lf 8658067521) (lf 828760191729549360) (lf 8658067521) (lf 8658067521))) (node (node (lf 116558702747794) (lf 100066832859176) (lf 116558702747794) (lf 116558702747794)) (node (lf 12416630952) (lf 945846088077295652) (lf 12416630952) (lf 12416630952)) (node (lf 106994141370981130044981282) (lf 990868890815528972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 9002902918560800620594) (lf 3211569) (lf 3211569))) (node (node (lf 86441664369572614215221262) (lf 113261912113206) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 945864779774967878) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 990899680093896772) (lf 16846250155) (lf 16846250155)) (node (lf 3195235) (lf 9003002008747719229510) (lf 3195235) (lf 3195235))) (node (node (lf 1384489) (lf 102262903357492) (lf 1384489) (lf 1384489)) (node (lf 16174932113) (lf 846767993437601800) (lf 16174932113) (lf 16174932113)) (node (lf 112434676557187077582389332) (lf 7453367401470543560740) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 1597560) (lf 1204363) (lf 1204363)) (node (lf 101166412513444) (lf 954868682172563520) (lf 101166412513444) (lf 101166412513444)) (node (lf 8043744303020015894674) (lf 134148203610120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306077753) (lf 882796790993518630) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956875) (lf 1008885489422041104) (lf 9731956875) (lf 9731956875)) (node (lf 64325524332597) (lf 882782499154460684) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510321755) (lf 6789167508031340363788) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 909834881834975280) (lf 3178761) (lf 3178761))) (node (node (lf 3959644179) (lf 7896071247040891846696) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 103360468844592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 828755799857102890) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 891813888269008952) (lf 3547567) (lf 3547567))) (node (node (lf 4362346513) (lf 12885884992) (lf 4362346513) (lf 4362346513)) (node (lf 13893165191) (lf 1098993765584724050) (lf 13893165191) (lf 13893165191)) (node (lf 16175194347) (lf 1099008061383540844) (lf 16175194347) (lf 16175194347)) (lf 3178869))) (node (node (node (lf 13221798021) (lf 117658683899990) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 113258020143182) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 891816085010481160) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329366109) (lf 891803992664358950) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 26940249612301) (lf 105563585773596) (lf 26940249612301) (lf 26940249612301)) (node (lf 100617327796375) (lf 12819005488) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 801717706465624076) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 115455700910128) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280076) (lf 981877086065737768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12886450362) (lf 105015306682418) (lf 12886450362) (lf 12886450362)) (node (lf 6912794663) (lf 846774596413128754) (lf 6912794663) (lf 6912794663)) (node (lf 3440975) (lf 891816087292264508) (lf 3440975) (lf 3440975))) (node (node (lf 1400995) (lf 123159664394326) (lf 1400995) (lf 1400995)) (node (lf 7315480645) (lf 828739301008310280) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323242032) (lf 891802890870849572) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3359103))) (node (node (node (lf 9740061023700435124228) (lf 8264898028930557345808) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695688745) (lf 1080987063925211232) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116164807) (lf 120953259130888) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105535) (lf 7231970447087142141994) (lf 2105535) (lf 2105535))) (node (node (lf 12013707411) (lf 7084387479601361141788) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 129752305074271) (lf 4362543157) (lf 4362543157)) (node (lf 1827031) (lf 7453367388276404027404) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 9002857882564526833714) (lf 3162407) (lf 3162407))) (node (node (lf 121508719730829) (lf 11677958190) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241712) (lf 103361073111100) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 1062950677062189112) (lf 1925227) (lf 1925227)) (node (lf 3539291) (lf 8117513256112264724548) (lf 3539291) (lf 3539291))) (node (node (lf 88859811120682653817520134) (lf 8265069182209072152622) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339913230) (lf 129752305074184) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 9002812838871671652388) (lf 16846315731) (lf 16846315731)) (lf 89620667072540))) (node (node (node (lf 7453250302387237781643) (lf 8264925050528321617936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439150206995) (lf 120959097602056) (lf 32439150206995) (lf 32439150206995)) (node (lf 1794139) (lf 1062930885316018188) (lf 1794139) (lf 1794139)) (node (lf 8657969217) (lf 97863514603568) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 1062939679261450276) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 1098955282677825548) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 9002920932959310135346) (lf 3375413) (lf 3375413))) (node (node (lf 1564833) (lf 131953610063926) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 108858631249990) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 990900779605524550) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211625) (lf 945866979402203210) (lf 3211625) (lf 3211625))) (node (node (lf 57727112241189) (lf 1008922871206674484) (lf 57727112241189) (lf 57727112241189)) (node (lf 131956429406352) (lf 1098969576328445960) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443654372) (lf 9002893903664964468772) (lf 16443654372) (lf 16443654372)) (lf 13087801408))))) (node (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 131949717749812) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438002440724053245970) (lf 1062942977795899400) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 8707773020082839044132) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720901) (lf 8265006115321614434320) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620322978) (lf 129755190755336) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139091) (lf 6936714439023520940044) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303352131776) (lf 990893079265738800) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 14429642899) (lf 11275272232) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 860285396503117862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 846766899831734308) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 9003001997752602951730) (lf 3522871) (lf 3522871))) (node (node (lf 1564823) (lf 116560715481146) (lf 1564823) (lf 1564823)) (node (lf 15369674949) (lf 990902975072010314) (lf 15369674949) (lf 15369674949)) (node (lf 131957302051044) (lf 111060607369290) (lf 131957302051044) (lf 131957302051044)) (node (lf 3178861) (lf 9003074068540780544074) (lf 3178861) (lf 3178861)))) (node (node (node (lf 872488965) (lf 100066497888310) (lf 872488965) (lf 872488965)) (node (lf 10994736881380318601250) (lf 1008911877701107776) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241820755) (lf 990889780730806280) (lf 6241820755) (lf 6241820755)) (node (lf 8389615731) (lf 8707664934791293583398) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706443) (lf 756690502795198492) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950966136868) (lf 76972793782284) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241869853) (lf 882782497342357516) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 909835981346619440) (lf 3293453) (lf 3293453))) (node (node (lf 12550643867) (lf 7822347321140702724136) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 6980100144) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676933) (lf 101165002326064) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 8707854095871248138296) (lf 3342661) (lf 3342661))) (node (node (lf 15100813469) (lf 123159127523406) (lf 15100813469) (lf 15100813469)) (node (lf 1622212) (lf 129749620686943) (lf 1622212) (lf 1622212)) (node (lf 16040943791) (lf 7453232293481722200100) (lf 16040943791) (lf 16040943791)) (lf 3408249))) (node (node (node (lf 4764803079) (lf 131952335061104) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 1008922873085821012) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 1062952873400696840) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658419772) (lf 1098969576328986662) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9731956877) (lf 123155772080156) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 101165002645560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890928797) (lf 8117396131735627300876) (lf 123709890928797) (lf 123709890928797)) (node (lf 3359007) (lf 1098999263142838320) (lf 3359007) (lf 3359007))) (node (node (lf 103914386186381) (lf 1080956277868068904) (lf 103914386186381) (lf 103914386186381)) (node (lf 532543) (lf 1098976173398679602) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 990889784489246770) (lf 15503777959) (lf 15503777959)) (node (lf 3195219) (lf 990895279094595644) (lf 3195219) (lf 3195219))) (node (node (lf 88255274414891845003001860) (lf 131956025983066) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315628101) (lf 1062926485121237000) (lf 7315628101) (lf 7315628101)) (node (lf 140753663541484) (lf 1062939679261065252) (lf 140753663541484) (lf 140753663541484)) (lf 3506559))) (node (node (node (lf 2885902347) (lf 100065222246416) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446953) (lf 9932890120) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951382) (lf 1099008059235991560) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023615) (lf 9002893906963499352106) (lf 2023615) (lf 2023615))) (node (node (lf 14161240211) (lf 954848891231698972) (lf 14161240211) (lf 14161240211)) (node (lf 4362543145) (lf 860285396368900132) (lf 4362543145) (lf 4362543145)) (node (lf 15101304993) (lf 891789699013197836) (lf 15101304993) (lf 15101304993)) (node (lf 3162411) (lf 882803390479368242) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 14227767348) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728441) (lf 990899676537126980) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040960235) (lf 945859285773598780) (lf 16040960235) (lf 16040960235)) (node (lf 3408225) (lf 9003002007648207601732) (lf 3408225) (lf 3408225))) (node (node (lf 100617059360903) (lf 8855446057362144362542) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714383) (lf 846766893925957640) (lf 16040714383) (lf 16040714383)) (node (lf 68727329415221) (lf 9002839860469435924516) (lf 68727329415221) (lf 68727329415221)) (lf 1008898681950502947)))) (node (node (node (node (lf 1106053) (lf 16107044899) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 864793391090106426) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092925651) (lf 107756703318024) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 9003001990056021557284) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771571798154) (lf 954842293893496848) (lf 85771571798154) (lf 85771571798154)) (node (lf 33538930286643) (lf 105013293711372) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407855819) (lf 738667311682322444) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 882808885621522480) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 927833887449972776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399583387) (lf 1062954526560845862) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 1062939681945911332) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 846777891995222072) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 12483264570) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 1062960569982378058) (lf 1630279) (lf 1630279)) (node (lf 16108069092) (lf 115458653880402) (lf 16108069092) (lf 16108069092)) (node (lf 3375473) (lf 1062970465587101788) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630618117) (lf 105564055994432) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 954876379022393422) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 882806686598234120) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255135803) (lf 7453331373773036159014) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600842263877932630150) (lf 8264898035527627112476) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 1062926485121916940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 990868890009862156) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490065) (lf 1062958370958917680) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 8855392010868080934952) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 846774592856358962) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369543845) (lf 111060607123504) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 9003074058645175894072) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (node (lf 129207314768011) (lf 1099008059235991647) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 8117333094534983532580) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 7600761199080276983824) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 1008923972329013334) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653364932) (lf 107759119400968) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056879) (lf 1062942977795948586) (lf 1056879) (lf 1056879))) (node (node (lf 3422740499) (lf 7600842270470639566876) (lf 3422740499) (lf 3422740499)) (node (lf 3825655861) (lf 111060607295562) (lf 3825655861) (lf 3825655861)) (node (lf 123160135106716) (lf 7231970430594467725324) (lf 123160135106716) (lf 123160135106716)) (node (lf 3522847) (lf 6936804531906789441586) (lf 3522847) (lf 3522847))) (node (node (lf 103914654638229) (lf 105564793733166) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581247) (lf 990896933730746424) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 846777894948012088) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178841) (lf 1098981670956892220) (lf 3178841) (lf 3178841))) (node (node (lf 125355601207458) (lf 15033368672) (lf 125355601207458) (lf 125355601207458)) (node (lf 1495254454881517580) (lf 9932505096) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7718199347) (lf 7231925407792333471780) (lf 7718199347) (lf 7718199347)) (lf 13087408144))) (node (node (node (lf 11476770955) (lf 116557896908816) (lf 11476770955) (lf 11476770955)) (node (lf 11216124835161333678120) (lf 105015306240008) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120967255) (lf 828743704692326412) (lf 8120967255) (lf 8120967255)) (node (lf 8658067577) (lf 8707854088174666743850) (lf 8658067577) (lf 8658067577))) (node (node (lf 117108525670533) (lf 85770229448732) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565532897448) (lf 891817740586237988) (lf 105565532897448) (lf 105565532897448)) (node (lf 876647) (lf 9002920912068589207564) (lf 876647) (lf 876647)) (node (lf 3359023) (lf 7748524321546269409330) (lf 3359023) (lf 3359023))) (node (node (lf 778273) (lf 983092) (lf 778273) (lf 778273)) (node (lf 1153027620231151776) (lf 1098986069003329604) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943819) (lf 1098981673104474172) (lf 16040943819) (lf 16040943819)) (node (lf 3514795) (lf 909835983359918150) (lf 3514795) (lf 3514795))) (node (node (lf 8486285992611741450374) (lf 954863182198259764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695889) (lf 1062939679260966920) (lf 1695889) (lf 1695889)) (node (lf 66528305913909) (lf 846766896878944292) (lf 66528305913909) (lf 66528305913909)) (lf 92369916493864)))) (node (node (node (node (lf 1138823) (lf 983075) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 102262903865402) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361377491) (lf 120952453464072) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 6936741474914936373286) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 8265123208911926280208) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299827) (lf 801717705861644300) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029609626) (lf 747674510937079820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 103361072824368) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 7084369471799921393704) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 882798991828877354) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 1062940781457539110) (lf 7047258149) (lf 7047258149)) (node (lf 3473729) (lf 8117450199120411656248) (lf 3473729) (lf 3473729))) (node (node (lf 270353) (lf 119859653066816) (lf 270353) (lf 270353)) (node (lf 12027736550504384708614) (lf 115455701016658) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211023) (lf 1098999265290518620) (lf 7584211023) (lf 7584211023)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 981901277938794580) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981793255562) (lf 963883578277150798) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852433477) (lf 1062950674377408520) (lf 7852433477) (lf 7852433477)) (node (lf 16846250171) (lf 882796793409601574) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175854089) (lf 10469408796) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669491) (lf 105014501736486) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369941) (lf 6936777489418304241676) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 1062960569982206000) (lf 3408153) (lf 3408153))) (node (node (lf 10478020867438799962124) (lf 8855401018067335692328) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11658900736126696718364) (lf 891817741525762098) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7047274567) (lf 129752305074224) (lf 7047274567) (lf 7047274567)) (node (lf 3391821) (lf 8707746011679214305340) (lf 3391821) (lf 3391821))) (node (node (lf 417827) (lf 14228062292) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 765688905285599240) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 70926084186161) (lf 828752495148138532) (lf 70926084186161) (lf 70926084186161)) (lf 3473789))) (node (node (node (lf 1140924423) (lf 7822176171160722800656) (lf 1140924423) (lf 1140924423)) (node (lf 8781505959233624260750) (lf 1008926171352268890) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653250196) (lf 990902974870536200) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105595) (lf 9002812842170206535722) (lf 2105595) (lf 2105595))) (node (node (lf 10109185075051814371347) (lf 981870486713958428) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 66524816023607) (lf 120956211945564) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 846753702739410956) (lf 778319) (lf 778319)) (node (lf 3260709) (lf 8117414167024857743410) (lf 3260709) (lf 3260709))) (node (node (lf 103914386137229) (lf 123156980039726) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 882808887433527356) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 945857086750343224) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359067) (lf 909834883848290372) (lf 3359067) (lf 3359067))) (node (node (lf 30239724216359) (lf 1015928) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339946054) (lf 107762072190984) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16443662515) (lf 8117369123332002562084) (lf 16443662515) (lf 16443662515)) (lf 1080953530431176720))) (node (node (node (lf 11476885643) (lf 131951059927056) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 108858027065352) (lf 32439284441139) (lf 32439284441139)) (node (lf 991317) (lf 909808497985142796) (lf 991317) (lf 991317)) (node (lf 8658034801) (lf 846774590507466800) (lf 8658034801) (lf 8658034801))) (node (node (lf 116558232961156) (lf 102265856147496) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897448) (lf 990882084351082532) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892581) (lf 8707854071681992327180) (lf 1892581) (lf 1892581)) (node (lf 3244337) (lf 8117477217419641045042) (lf 3244337) (lf 3244337))) (node (node (lf 1319067) (lf 116560447045686) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 990900782491205702) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 107762072485956) (lf 15772246187) (lf 15772246187)) (node (lf 3309923) (lf 1062958370959196230) (lf 3309923) (lf 3309923))) (node (node (lf 26940786663461) (lf 954868679756480564) (lf 26940786663461) (lf 26940786663461)) (node (lf 1974497) (lf 882796790993436680) (lf 1974497) (lf 1974497)) (node (lf 112434528969722038816768052) (lf 8117450188125295378468) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 12483584058)))) (node (node (node (node (lf 1335435) (lf 1335420) (lf 1335435) (lf 1335435)) (node (lf 11342758052) (lf 954868682440998976) (lf 11342758052) (lf 11342758052)) (node (lf 8929188018558074372242) (lf 882803388063301640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131065) (lf 91266444820518) (lf 8121131065) (lf 8121131065))) (node (node (lf 9731956871) (lf 1008885489690476560) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864357) (lf 891789698409218060) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057755) (lf 765688909446594572) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211529) (lf 990899676335603760) (lf 3211529) (lf 3211529))) (node (node (lf 3959644171) (lf 8043645199630836695080) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 107764957872176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 846770198366617642) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 8117477220718175928376) (lf 3178821) (lf 3178821))) (node (node (lf 6509830161) (lf 12885917760) (lf 6509830161) (lf 6509830161)) (node (lf 15503909063) (lf 120959097700444) (lf 15503909063) (lf 15503909063)) (node (lf 16175194343) (lf 747687701318516772) (lf 16175194343) (lf 16175194343)) (lf 3277173))) (node (node (node (lf 882795696851353733) (lf 1080983768276009050) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 26941189349415) (lf 8265105231896812109908) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785941) (lf 909830483788398600) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329366077) (lf 8707773021182350671910) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 26940249612297) (lf 113260167282716) (lf 26940249612297) (lf 26940249612297)) (node (lf 135801968418983) (lf 97866467500082) (lf 135801968418983) (lf 135801968418983)) (node (lf 105181121531399715726983196) (lf 8707664920497642422284) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3391773) (lf 1062964968028782640) (lf 3391773) (lf 3391773))) (node (node (lf 10478164998020038606860) (lf 8855446054063609479208) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105565801365660) (lf 97863514972210) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040911047) (lf 882803393432158258) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 8117477222917199183932) (lf 3457359) (lf 3457359))) (node (node (lf 1466531) (lf 131955757547606) (lf 1466531) (lf 1466531)) (node (lf 5033730061) (lf 846753699786227720) (lf 5033730061) (lf 5033730061)) (node (lf 13577380161132323209264) (lf 909817289648767012) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3383707))) (node (node (node (lf 1138699) (lf 8855193839290336739344) (lf 1138699) (lf 1138699)) (node (lf 35737416622097) (lf 123153624793184) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211661586583) (lf 1062970465587003400) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 8117414162626811232298) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 837755300651417628) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 134153237594228) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 8117450174931155845132) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 7305793456577180106802) (lf 3211559) (lf 3211559))) (node (node (lf 6936696433977169445004) (lf 12214255668) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288241696) (lf 891820484734795844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 1098979474081218616) (lf 8255283307) (lf 8255283307)) (node (lf 3178845) (lf 945863680867319876) (lf 3178845) (lf 3178845))) (node (node (lf 100617059377319) (lf 927837189072076846) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893198023) (lf 134150351650824) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 6936804524210208047140) (lf 16846315699) (lf 16846315699)) (lf 864780749122306076))) (node (node (node (lf 1155085) (lf 8855220860888101011472) (lf 1155085) (lf 1155085)) (node (lf 63225878454323) (lf 120952655151112) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133398278219) (lf 1098959682335047692) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657838145) (lf 1062947375842476080) (lf 8657838145) (lf 8657838145))) (node (node (lf 450583) (lf 117659019165736) (lf 450583) (lf 450583)) (node (lf 32439015923739) (lf 1098983323445657636) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876131) (lf 9003074034455920082956) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 8117513246216660074546) (lf 3424565) (lf 3424565))) (node (node (lf 1269911) (lf 12214796342) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 1062958370959122502) (lf 1663171) (lf 1663171)) (node (lf 8389501035) (lf 108861584113734) (lf 8389501035) (lf 8389501035)) (node (lf 3228009) (lf 990902975675990090) (lf 3228009) (lf 3228009))) (node (node (lf 26940786663433) (lf 116556554731572) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 846770192460890120) (lf 1728595) (lf 1728595)) (node (lf 16443654356) (lf 8117459195324550135844) (lf 16443654356) (lf 16443654356)) (lf 13825761358))))))
set_option maxRecDepth 524288 in
private def p28505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd54128425786aa095a0e6c1b90399073e0dc81ce87d3137c1f44233837a08ca11bc1bd046d08d60de82348923136c248438d86f60e321dcc37f07710ece1bf83b287630dfc1d84605837e1812161c35305850b1e1a982c685930d4c164441b8702106a18fc351063d0c661a88318862f0d4418b41f1837607c20f6c1bb03d907ce0dd81f2847306f411c4285837e0a12144c1bf0511108e1c08422883b0e0420e41eb837607aa235c4dd08d511a626e846888cf137423342c186a60b02162c35305893eae1a88faa851b06fc1464287837e0a1a145c1bf051508ee0de823a87470df41d143b586fe0ed21dbc37f076d10861c0842088c71374231446589ba11921b5c34f06d50db61a7836c86d30d3c1b444e989b213a224cc4db0931125626d84948927136c249449789b6125a7d0c37f1f41420e1be9082a0d306f483441d18a5a07427eec4dd1fb940260df90089fc70d4c7f14fbf80763efa84bc07f01951ae63d586b8a12b3eb41d3509381be03e2364c6c902e9424628185fc8e071eac381508f8096062a846c5a30b8d422e0d2836ea113149c1c6508780a60e9a842c66d049a062a841c0530a8e0e8a840c0a9014a008a1c2c373070941fe21584371ae5107e1c0841ea0fb046409d507b832a1dc409d86c58e3a1b1283cc59f0b3a14323d4c7ab0f51245e17582e905b6245a677c3bd079633ba7e7c52f1f9d107e2f080e9083d282e1d383df07450c6e1a8831a9247158c03084f504521de4376c70f0dd9246649182e705aa2462491c92305b2282a83bc03d071941d606f8420a0e715142a0866ca0e30e0406f841ea0df0e0420f506d8f061a863b186a0a0d7025c122431d86a20c72834c57700f608e2833c66f0bda192212ac35504a941961a781a506d1074e0dc852d03a5418e28a8556a0c306d40308224a0bf16ac2d3850ca0bb06d4030822a99bb0e9c1f283a286e31a141b849fb93f6337466f83bd19ed33764fd8cdd0776338a674c515070933761e089fb99da33a41e38cdc93e33ea44fd89ed05d227c24fdc2d505b627ea82dc03901e1416610a81ff192d415e5fd8c1b0402318a82ac6710c91414e70e82031d413d961e183bf1ec941460da80690455412e0dc904a8e4b1d8c392504f8a5a17f2826c0350399412e01a81d2a09314942fe4fcf807a3f3a823c3c707922f1a7d6c5471f59411634281ad06dd1e46338862b0b02129432585bd0f661ed43c850438cea0d7a820c4d10cf6138a81fc1a906dd40f628c80291fd540ee37386d0a07301a411450378b0227420e8c1b9007207426fecdfd0a4214747b64dfd9bf614646fe503581d2108a157c34b055d40ce34f8720a0630df402680ad074540be1598faca05b00d47e7502b80e20eca814c129024a0eca813c4dd0b1e008c091818aa04b1c44377c7bf0ddd408e3b380938f6a1afa047c08f0022024a0f7c1bb03dd408603883b49f5b06ec7d6501f8ae60ed41d8801f0c62143280ec34f06e1406e0b980c2a033046c241501780e20eda209c6310826125280ac4d10342405427187190edb1dbc3b6501583420d8a809c0331f96008a808c62f02420c1a807c3510c6e1674336500d89b2131c274500b89b60d4431c866ca01317840748288a00f02840b4c1a90195059e0b3817702d1401628b81c6a00714f40248396a00307ec7ffc1c51ffb0174369869f8f5e1a7a7fdc03301e1133623e84cc9ff300cc7fbc15701e13fd60ae80909fe7083c0e24ff18d161c7a7f7c20903893fb60d8802d03913fae0d88fe9854207223c4c7a30f113f9e0a3818a9fcb0a8431f85f89fc7185c08682c49fc313fc27d83090515142628484fb07193f7e2ef863905153f7630b810d08cd03ee0bd817904aa199416340f581f6004c07a4fdb80de02227ebc37f1fad3f667e580f09faf15dc03d83b49c6b3c4410c8e349fab18dc18c4fcb81b603640c5446188c2186236ecfcb0db9094e1aa82529fa7137c2d683e89f4f06fc7d34fd18ef6155a399ce9f07823a72372c52d1ed51a6e34d86e48e5f1d8c39747298f5a1cca345c68b0e513f3e0dc81d09f9b1ca47e5c7ad0ef53efe1bd8fbe8dcf1eb437346978e5e155c34b87828e930f0474f46938d261d223bec53707291a3e347877c9f93155c27885f48e571a3c3954fc7874a32a27e2c61b19693f0e2978fb68dbf1ebc36f4fc18a5e14a47b44fbf8a5611341c6424f86aa093a7dec6df0f5e1ba27ddcfb3191d3ee63d686dc8dd71e8c3754fb78372074a7dac5390aad3ece2978ce09f631dac356c7970d59163e083810b0045162e2c784f90b153ebe084810500450dbe1a7836e9f5b014c0f84fab867206941b74361868e0d82302c0dd051117fe30284fb0bfd3ea617282dd059e282a7d3c0dd0bae0a227d2c17902fe05927d1cfa31e2e0efc78f4fa387860f2478a4fa1824a04a41db4f9f9f3e3c841e58f149f3f0f141df8f1a9bcf0f2c7984dcd85660bca0e2c1b10389372e0dd8503050607ca66dc28f1b96379a65bccb7190e0a6466d4dcb9b9a37cc1488edc851f372c14e828f053637727cec65d0cae049c18d4dcd85260a7c6e64ecf9b720a6473b4de79d9e372e6f382970542372a6f3cde7052a3b4a767cddf1d9e0a647894f9b8096013c0c54f99806e0e32634c03301f12ec65d88027005231a25d8cbcb005a2ec27cbc1a106bd) (ReplayFast.packedGroup 6 0xa1a1b8c3710b020ce4822867112de273c258909920d61d9c315879f0c9a17cc2c589b7139213147a4437186e21ec424d84b1139e404634284e89f9315d411c47b18b0225bc7e4858b1d8a273c26385ff228a26da1b8c58112de0dc425884b7139e45044db4371869e19c48a3868506e22634894862d05da192c4bf87b104ee1c2480890d11391451e4c689cf0c5a41aa8a2c5f31d99450e297909aa2831a148064cf799ee21e289fc13b02e2045289cc18f0275436e0ca90da99ef274c3389139011e162c46585810102064463e80f5097a33dc0a086c309821ee44e4913d8c56192a89cd139119544ee13185bca27323ac0408191139e426489bc76701260502385c70b027544d614c8c1c91d712c425e88eaa267177c24a51318e7e1daa893c103224d44be06e8284a25b0434234512b84c6256a894c269120d449e26a83490c1a09dc3dec2af0e0f1c1c3de50b98ce642e2892c25503c2079c17a5123a1020952890c4711495447e13b8e76a23b02b412a511b8bae412288cc76509c5445e00c80f0a22b1b1c3a1511385da4074888c6590cb6442a887c6c502791c2e361870a8f77046431687bb02793f26339909920d61dac3298fc88d7f12d435f510d8d1e13d2884c1df04a2093c3329108a217077c12a9109830a0b1a883c40d1fb94276056909ca20b00dc84451038252130c0b2510181ba03da300c4f90a0a180287fc52d039d43f62948fb6a1f70d8409e86c30e3143e604c80c2a19b43341c25027810e409a092c123024a008a87bc7590e7543d609180ed02c543ce6578ca7077632aa878c3bf1d4543be1d590ed8b360f6a2edc5db0cd943ae0d290e98d060dba873c0391f6d43962ab90e38d1e1b4a870d0e107920f0c74e50e19d3e0efc75950df8c6e0c727f7c581012e16647f750dd82320c9409e50db896a19cc27150d98cc20c7286bc56d046943561b0864b21a71e7c38947778e821dda868c4c309d141ae33d906b2131433e12782550b4e08e2866c6db0e4d432e31783ab0905432604d83dca18f18e424c50c58932125c20684cea14f165c85350c384be025c85f50c18066022a85fc3612156030a85ec79b0b7942c62c08671097a046c31583ab0c9642c424150bb81261b223ddc64b0d8b1b143dd50b9a0d6138a80dd01b027942de29481cea16b04a424b50b38c56120a858c70f0f7142be0998639092d170633284688b77170432785baa15b19f41b050ab8d5e1c62854c0a104a5429e04c83da8b7f1e542df42e78cfe0b9a852c07101211e6e38d879aa147069c27442e785ce1c72850c4e30eda1e623aec6b10eb9427e2d18252a13b16b41295085a0fe34e27f5c0c51fd616fa83ec6930e4541ae32590438f3e1d9a81cc2031b89407e1a78370a0330d7c80ac7190eda138a366c6ed0d9940167458e8307963292800c0810b0219c40c88fef818616f47f5c6b10f353f96052824e9f931e542de4f978b4609427b2c0e90bc20a2a674c79f0c99282e1aa908492470dfc5054919836a248a48bc5250b091f262898fc88f8f00a480047c5a0fe35ea3e1c5211fc91f061a390148f7f0f147b247b5805633a23d9c34d20d51ebe48b89188f5b0d1c82147ab8aca40e23d1c4d3203103ee0be80fa8efb0dd43be47978a423faa3b7c1b120091d8e1bf901e8eb7145c7f74363868e0d8a113c1b5044d08ae0da822a845b06d41164229836a08a21d6c3770759138e26884e287230dd41c8439786ea0e5a158c34b056107760d981dc83b706cc0ed41d983660762122c34d04890ab61a582ac85570d2c155430586920c120e3c1b1038d070e0d881c2844b06d411241c98362072238ec3471f2d0d7e1a3835e86bb0d1c1ae435b868e0d6a203c379080d0e4e1ba8392872b0dd41ca439986ea0e62201c3790805102e1bc840a880b0de4202448389a6120a1edc4d707b5120626984808d8f1c74363471b8e3a1c6a383c71d0e0d1ac638e86b082eb1dbc0ba46c38ede1b0a3a0c76f0e811c3e3b7875a8d5f1dbc35746bb8ede1aea006c70f00191bee38786fa8db71c3c36d46a38e1e1a8a34ac7630d291d563b187548d4f1d8c353474b8ec61d2a3cac7970f291cfe3cb873e8dff1eac37f40d78f6a035a3cfc7b50f651d663da87588e6f1ed439b47738f7e1dca34cc7bf0d311d5e3df87568e731efc39c47098f7e1c22380c7bf0e011e363c6879e8ea71e343a9470d8f1a1c3237bc7a30ded1d463d787508deb1ebc37a46cf8f5a1b3a344c7ad0d111d163d687448cab1f1432a47bd8f9219523bcc7c10ca91dde3e386548eeb1f0c32a47738f7a195227ac77509e91b3e3b984f48d9b1de427a46cb8eee13d20bac6cd02e91b1e36781748d671b2c0ba46998d8e05d206bc6b301ad003634c800c8d2b1a5400646918d220032346c68d00191a26344800c8d7f065426884e30ece1ed435f907c9fd306c428c8fe8a13700ec224838c860f0d2418343d989ae0f621ebc4d707ad0f7626b83dc88130de4204508986f642221b8c1ad06e13e661bd8f98a0ef0dec83b5075870241d2817c547205d41360dc904ca133067c82050518aca4142814c37f205140ae1bf902aa06b178481a501786fe405a810c51d1fd940360d3900c9fbf06fc7ef501186924042801c37f204114261ba900289b700dc284441389b6104a7eac3511fa91b9629786e484a3)) (q (ReplayFast.packedGroup 6 0x22762e68b7b15f22e54014829908b610ac06a81c7234a101a3b7c02905321dba3bec53706ea1a2c367877d0aca158c1ea83b517191ebe5458a8714ea2a045348a6d14de158c1ba85370c3606c43c0c5cd0cbb44342ab45f78ac61b3a0c4c5370aae1e1436d8353069e00a43b78113053206222aecb7b15de2cdc5c080290b9a0a6430d85f705b21dba299c013071906261798b2c82fb0a448cf835106a60d541a78abb02fa07ac0f6918f008200642818533051a1ebc5968b490aba2d3459085cf031115762218ac4831310941cb872d0d262b1422189ed169905f61488189113a292c5328375157622740fa84250cc619740be8183008e29f456c8a8f15be14dc289861b0aae1dec345877d072e0f5422d8ad1162210ec56084e915aa06dc2e687810d9e125c2ae900294fb19740be8441088e4684274804703ea199c8cf818708d20d4c1a78ad915a214dc22d83970d161dec559862105e62b1253cc6930e59295e28b90e50edd292e148919f1595227655d8425233e198c32e817d03063efc84d8443092a13a453c889d16f62e045bb8b730a26186c2e58a4b03ea467c3d086db14ae2bbc10c81131691295e1a8835300521dbc14c912f166d1e0628985570f021e34525c5f50962129452b489d82fa197427481830cc61254333919f030e11a453e8b9f172a116c5258353069e227253ec0470cce07d48cf818708d20d4c1a7853714fa2e6c22d83970d161dec44e8ab386aa0d3c2ac89e51446098455e4a7d8a6e144c30d85570ef61a2c3be839707aa116c8ce8b85075611c452b4a7982fa197427481830cc61254333818708d229e20c4c29115662aec22181830cc6426c24a835306aa0d3c0c481eb03da005c28083b70f5e0bdc5a783c3169506267df8abb0886426c32e866702fa13a40c18663092a467c0c38469031229e653a8a81151629f453c861b08b6292e527849d149506260fa818896432d2422d8b4c957b293c5118a4b022619fc24e87c0831301fc8cf818902fa032c55e80bb16422c945918b290d2f011c29b845b0a26186c34b8396957b1974333817d09d2467c0c3846906a60d3c44a889d85e62d42449c47308f2224a44ac89508e22272559c291233e2b645658a65004e011c8d38113158a463c10c8ab3157a145c05d8ffea34f2b640fa820f1f9e2aca8d1c6d303892aee8cf835106a60d5483b838d001e00440098025007600dc0f581f303ea1404281823b151e199c0c3846920de0d441a9828d15960dd456c8a6515662aec5608ad10a2e011c0d8806101aa468c0e251a58e961b6259dc45920de2cea8d1c6950db1468633181830882111c24a519f86a60d545a9c54700a607ca5a8cb510c42187c5d44b5196a2186c5a9519d86a60d548cdc3b107664666280801703e5465e2b59016a32b005c045519387be3f5a8c8c5370721461e2429016a1af14ac2238f9896230d441a980e90bc20a32587c56b0b092c2e1a88355230d2c1e1a8835521ad2ade17e898e85230a4455b4b0386a20d3c19e4ae18a52412a4fac32513e90a468c8835306a244bc583829115c200e41aa834f1f6e13e42948235161e2c0c19e8b1106a22c2c14b863f05fa27d28c8c29115c2074e01c81d2a31b112c8c5c15901e9462600e80f691b70d4c1a782f291a7056463442918382087c14848d191a6234419388daa30f01bc11950638a6e011c1cb4b098a6e418a582c5cf13db035420349d9888a242e06f80f685230a448c38b0685e307242fb82d98f1a1b5a148c2f115c20d4c1a7829106a60b641a789ed12160d544ec42f1a3162adc588835106a60d3c89782f123122c1a4eccb0513b10b661a9834f05de0b62486c5d520e90b668c6834f16120b6416a890ca31f0d4c586c34f05dd0bc65888353069e2c344b782f10c3a2c228c6c353069e461c583918d15c2462c5889189852646228c6d187160e0d4c1a78291852246228c5c1d1156d46261778b08960b0964582518786a20d4c8978ab6a277166489d5185869218b43b951838e021c4285fc67d033a09ac85f5181837a06ec12845db8bbe176a325c62d0c9545fe0408191027945f62b68584a1db026c876517b8cb219942e35179826618e424a5177813a027c0115175a1560d8a8b9c1190c5a0c1a8b8c61505911836339849f09c5040e3068103056145be12a90cf0cb63eaa8b6c32d131545ae6f88c47040e3a623ddc4bd0f7545a67648c63040e38428b3c20b1b8945962918384a087410c32647bb865a1eea605cc0b22ca378c1038e88a2cb08541078db69817302c61a820917c9458e31690b894ab11e42388a54a02701bc0de9012a2c301bc048515f8c120b6c311515da06e27328adc0350445456616d80ff0c120ac28abd1571e56187c7ca51578c36188479751558e060aaa8a9c10d08d5454631590b89eab27ec3df8f5507963e02073c0e701c6062a8a7c581121145362c089d691d312c4259849d11d1452e206846291cf12c425984ab11cd452600780170121451e0cc83310cea0b741af514586a2049c0c55141824e0c72899c14f1f9544760c8867101023fba80dc1910d5e1b0c80d4fb19f62030a868c40d08cd04de08c83490322434409b80b501761acc35c8114a1a31b0435e86b90d3202dc08a47b18f6204b41424cf7808a07721b8ccf713a60dc44ce506b8b5a44723d8d0092266) (ReplayFast.packedGroup 6 0x85482b865b24ae099c2a7925322da267292bc65b121223cc198833524ad4966484925911ee05dc093836f248d4966193832d24af23e484588a4a4ab492c6b6525389f613e4330923b24720c7415980e50511494632d9240a49f08f412487ab1b654906892924113a949368e68c46a47713e427b923aa49700e40e652498346032a923c909114a0ccc47c524584ca266a921c24923c949064b68331066a266c7d588c8a24b27544c59125064e48fe845899a9627011438f87270e423ee4351868f162548f61318554a47709240f78017046d48e633083190636092491bc077046d48d61248234a2db0dbc845912504d206a44268869065a21ea892c8c922da2752348c1b70d211b361bb86cc815302a4892435b833a0d6a11dc5110475454624f9150a187067486146bf86561afa919c4372441293e23b8a4e9f63067c7d850ef805a0712865c09b21dd048609090caa4631a0c80e51678212459a7f9c0291fe52dde1018b76969300c45a45173865a45ca881c1a722051ed61b987b48f5706d43d5471d8cfe1c72486c445121942ae04c819d0f5a42ac060522f8ff209643f2522d867a48ae1a28127063d48a601b90a4a44f302c102821317d9489603092238ac608a2910c51f0709487e24283b694eb00e453a512d8c2e44b290bc4c5242d487630482aea43701bc0358252a433138c89883dca42f103490950438cf6160482190daa42b007400980c902a6022a909c1290929484633286610bc641e2907c66b0cca13740858469241b01340c5516783c60b1a812c211042e459a1adc25f06b640943d9520b8346027c0c552098872364a903cd410532360a79fcd490532366a421c5db0515137e26f80a3031520f641e847110853cc679883c7077a3cfa798cf3307823cc2527c47508da293a84cc277054916962d2850c9f63098c04b8fb121311f0633f87c0a40b02642cb83dca02306b4808520380de08e2900c1a506d947fe0ca813aa3fb067c30650dd83264372299c26b10e91076299841c960b116c58251fb8bae2d4288cc773223147e62eb85fc800300041c251f7871e0e9a8fac72f0db13f0e01e8fc2a3e7037407c51f18a563e623b7c20f0edd47be4b4896b094222da8f6c3fb011d47ae7dc869ca3d3141427d858ca3cf06d411f87aaa3cb01bc11b51e382ae31a28f0c6a30e61477e1598286a3bb14bc82551db8c3617d267bc79d19ed17de0da85110bed4766144831e8aa744342a9457d83ea3f3a2a8c57d0aa1475e11f8b40a3ab007407851d3856607aa3e3c0450f8d4746481847111fd473e06e80f08eb700b43ad50778a5e41da8e6c539008a080c0ed4ff38a2e3fca8e5c517038947262b68238a38f175c22585faa22b44541ed51c38a2a083c2ab469186ee470c06a8690a38b00ec84451c388fe10228e0c5d7237f037414551bd85663e9a5a5c523169546ee2eb8602a373012429e8394946b11e451a46918d261a42299c4fb0a6529b627b8a6ca36f149c84d51ad84d646b28dad0d30c8d46ce296904aa3630c2419e51af86120cea8d6c67d0b2e06742dfc5bf06c546ae33e835c8b7f16fc38b51a9a1a619228d3c2a905e9469629290490a0a16328d0c44b0bfd467606f8422940311e42398a00a333175c827518f81ba416a81ac38120692c4e2aa8b1300b9459629490e6a1e718e4099831ca1ab19d431590d4a1c34384879515398d634bc1df8d2a9b9706ec0dc821c8477085411d48958566372c14448939126225287dc04903b5439630487bca19b2f4414c8bca94f329e4201505d8c3611ea828c56d0b1940ce2b583b499ef17d42c08550975b15dc1db4b9b842a37225cac4c90252133a5c6c4c9099e04a424c4b858a6e011c1ca4b818ac641725bdc2b303e12dde29c8cf696e714dc2ab4b5185660a225a7c07900f60c725a6c61722a52d2e01881c8969300b40148bc09683076c1388b3d8dee1b8259dc03301f22cde00e8090965b07dc0e24b29890a41d2592c03122c92c8e0c990fa881303542e78408964325844b18325116d2c6e2b5858c9627098c0ed4b11864e258a57fc67906c52be624283b295df01540114ae78d361c9a572cfb903b52b66009801d01192b5600b808c95a3004c565c01d01152b1624c84ca95830d441a9912e957b14dc2aa4abb8baa41ba559c031219a0712547c02b070a40cc02e489d80622272545c72f0d951b362b286cd20a12a1e4328a819292097c4b14a6d8a021632148c35106a60d5411a9199046505f60be8a6d05211ace38186b294fb23c412f88f894eb056c0794a6f8ad6400a2fdc5250bf529b68cf83a694d3140c0f64a658b0a292e28285fc93db003c00c80f6913b43340e347af86a20d4c1aa877d850e0a14281855d803207ca0c4c537008e00a40c4428d8db6071211dc5b50aa906260e286d10da61a2c347839708e6155a0bec291233e0d441a9835502fa13dc28784f909f614bc295852703da07cc0fa8041002e006411d828d0f5e0e1c0c48b8117522d1457f8bad16360dd429b81b70052158c0e286d10d161b3c1cb85cf08b241bc5cd418986a20d4c14683550476062459b8ae7167a2c4c5a083750a6e06c40148563038a1b4434586cf072e172c59d418986a20d4c14681870cce06dc2e6846920de22740c4855d08562dca0c4c61b06a20d5411d85370312155c572877d0ef5))) (q (q (ReplayFast.packedGroup 6 0x14c44cf826112ba09ac43d80a10cc2087c1248c9b019639540d1831d119a0c944c74c9b806e326a920c65b2482196c81f923f8c7e384a91ccab71bdd40fe4848de104ce40fc4cf4df19be221ac13388529fb711e443a4df184d209ac47c4ab7956e494455b8df10396160464d90451e23275c730c47913a1326e4b8865b1c7e267c130826b065e326c43d88cd0142068c69180ca956f37c40e582190cb63d3c6228e6106de05ec0d48f110b0221ec13180bb12ba335c55b824e9cc33d3c7308f1193aa25b42f689d29cc314bc79a8df10432072c45d826104d6160443d895d19b23f6c55bc4f9156d37c629784f91cc2377c788925704ce37c28b6c12706353c4679a8f11120a0ef412c8f4112b216b48018fdb8796335a788c267229d398632d836f0352398492b916d24a63c4431f8de113a93c4672381ff18c939869258d6a9c5716046f0c90904d221ea6efc99b117716044cf424b84263d3445d824b0cb60dac7958359221922ee2968e108497084c7a688bb049638426d0c95d064e253266cc0a1049d32662f689628497092c7ca4ab79a46480a125cc630396086427d866b0cc219a432d9251193238fc55b826104d6326c66c824b1b4225c443d832f052e23346cc8f09024e068c30282b50315368619888651a46398266cc31d0302093a64dc9490662257264cc65b06de422c0d48c991fb633ec05d887b109a0cd44324c9982f605dc72286610cb6093c738831d047e33644a6832b12b92ade4cf89630bda267245dc2131c22154e9258d98843b39140ff8c628427154c10985b50cb60dac27c899b117614ac2968c9b1bbe37846d0821d224a25b455b8249046e01ec0378c989be325b419889d49b4314b432d836b1336326c6ef89050402368491d9125156e25b264dc2dd12d92d3e12f8958917716d432d836b133627544e992510b6a1b864b685ed05be3c4a109c65b0aa60dac1098df11bca0d64310899c8427196c1b584f90a5e14b41098e2b24a238fc5a782210cb6198471f86e104c222ec1988f10917719844b88949066609248a088b68dc319844b1899f133a0cd42f688bd1c6a490c8a042138cb614b41b586e11176326c1099235a2ae241a886d15713393c46197895d119a09248a04e3f99b238be71783310646263a717c9830656267a715cf511e221874669c99d05ba25ba109c201042638aa64dc52d0cb61b84330923b063a49641098215186d22ee89288bb0a9e099c4ce48bb91f2242419388f68dc33d44788861d0426241a2a9cc9b0aa61b822bfccd3077a333a2a9c5b509f2154c2bf852b24a222ea6f4cc991bea0f146444c9987960ef46454ab78cc2196c18e914102ee23241b7832f133515fe2bf84f90a62275492f863f169e38241e28c931932087a2bfc4f90cb615fc2959125117737a41e583bd190e496c6f5457f8cb6449492f45538b6a203c40981f509f2143c297852d043249444b689d50afe154c45d8b4f0a1e16d4409880f13aa15fc2a98e3f1175154e79c8e2d0bce17b429c8552917715fc1de8e2f187e3d1429c85e7221a08ea375c6eb1e6d1b8664d86e111762adc10f4e4188e60e5a68bc06f01192ade27d84f909ee198491c82b30512006409581f304920c7245dc6e1043e37c427d84f90cb648d46d991df1bb60bf466c8ab706620cd44c1908b1175338e45a826111793266330803724863692370c4f90a5e14b410c81cb0dc2326468b8b4f1a46338c6288c5b077e2f1a671c1cb0a5e14b410c86e124a2326468b8d2309f22d3c27d8e41247e3db46718f59052e009c05d80631dd235e430280dd05522ddc82d86e3026a1a9c041523f808a13ec71a8297247e0efc65f8c7d0c0a03741548b7701ee1b8c21287250f6948fe0fa850f19da02ec54791e78be617bc4eb4e4189f213dc4b88e4110ca39847f2c3ef0b5d398680380a112c6032c19981a3116d39560bb818101953906058826304d625244b185ad208a0ff271acf6d1f0e0efc67f4d2389f613e433086691b4a01bc11b8091011a092c09380c91c69345e32d84fb19b238fc68b8e411a4639541df8f6d052e3ba48df8d789cab33fc14b8cbf237e31f2720cc67052e30ac8df8bdc9c7f13e427b83e120d238e62d78fe50769348e27d84f92406496c68b8e391ce60a5c72a91bf1a4538e611f91e71f7a473268bcf87052e3bec8df8d889933198432d84fb09f219a47248e391a2e2d3c71f83bf077632647208da500de08dc048824b024e054c71ac31b228a389e15a8da781c20a226d2c31d228204bc0484d1799b20a5c71391bf1a2d33664b88961064e0cb44b1908b116d1b860e5852f03ea0b2c79b8e35188e13e43708e611b4a2d3c7a183bf19b201bc11b808d047a02c48f54da5a40641a4375ccd9077e3d0a370c23f249a47ac37080b101761bac66c87ab011a01c47a14c9b993649742da8905040208545f392610a5613e432d896d1b4e262c9298da49b4f0ca4191923f119136966d283bd169e369a930c9d50c7e2fc292fcdf30c36274a92ecc9b24ba08545f751eb805601148e691eb00b92d3e33083e1169e0ed292ecc9b24ae37c292ac1a302bd326e32d852d0a5e49542da925d24ae275489282010c7e494c71d83cb209a326a92ed2550b6a241410a924b17a9496e1f09002a4ab196c925925524ae080492d912524a6345a92dd25524ae) (ReplayFast.packedGroup 6 0x19e41a385b5101e204c2c8825f033a25641af85ad03be1c6438889a912fa1d0426b86090abe1dca2a9c5531336407c94545538cf206641af87150dfe186c153429388e626fa140c24b0b6a14b429782130a1e25b414981f50432072c577835706ca274c14080b1247e09cc37d87850aa63f945fe85390aa9154e2da835704e61bec3c286f90e4a25b47f285b509f2143c2a987b50aaa0f1c21285391c86462c68c42818b6a25b4296852f0d9e2d042da8fe505012d064b68fe515962f7a367c5b510ee25b4296852f01761b3c7f284f909ee339467783e11fae38e2367c35712da14b429784f909ee3f9456586cf047a0f962d783e5074d1b3e13786f31f72473468c455f8abe02642da83dd0a6e08ec3bd877f0d9e1e24313858295df092c2da82130526266c4e981cb043213e427b866515de49948d7928e95df0b2c19085b50a5e274c33c819906be1c643a0859110ee097c4ac85ad135202648fb83dc8aa738ec29c8045168208f411f91e51ccd0a4e2da852d0a5e2414826821513a6186c140cbc90796314a125c21304960a04795829313a60b944b6429385023cac29686650cb63e5427e84fb09f213dc2a981cb15de4a1472282931e12366406e91bf22ee0a247f0830b1fee459c88480230b5e0f8403e4e4592de0ba44b14aef8a5a3e54332865b0aa63cac27d8aef1c8a40740bc8fc1058e4a240ef82e524ed3f067e082931e1218146cc4fc192de0b6c4af4e45a50249f416f926c95df196c577901d034a023a577d26f1f290a062a981cb25220a041b29295247d0a0694885530396086427e84f909ee19947228e55247e05e40bd81a3067646bc17985af05920a041f083e5061201f45774e45a522154c63182191c8a01147e080b103ea143c54784251b32055c07a5295818e3664949c66b0cd2055c7ec52918aa6318c10c8e45008a072c0fa852d1f2a3f04287929119f602ec43288790bde2a3a948cacb1b314a06432826b12c53266437826b1325263e27b866124762dec18f424b931e092c296915713a5092e4c782130496326491f81a903460d1291fd23f24e706140654c998426263c1258c990396086494089d309f213dc939928f8b5e4a361f9928b88f22732940c213131e092c64c81cb0432084c932c4fd09f213dc33492670b5e028c9324f6da0da0172125c9d31eda14b464c821912da14bc940852d0a5e13e427b85af047a3f941254f6d93a625b492c8f6d1fcb17b44ea4c99a496241410a8bdc931f084c4c7865b19324a1429784f909ee4a2c9468fe50442395432d92850a5e13ec27c86610b5a028412481df019627c40d18ccb06760c7c1448f9f003a0ed2946c1cd24a600442a788f911e60b7c1f78ccb076a3e7a945c65b19324a1427d84f909ee413411092611fc94a160d4901ca4a726741338906993314bc2968c9924a64a1480f822125120ff41f08e350c3a3e7c665528990f225bc93f81df12fe0b3c61b80bb19954a1e2d683fca50b14b48ab927ca50717b4797527d933a498e1358878a4a7494c4838df1203e443623c8902993314b432d926306420d1492b815119323cbc886826b10ca0b7c43c5263a03a0544047526183be497e12486610cd2196c332833d068a049c0a8925f1415263e10984f909ee498c1b29261131e401c06583e70b5d263e4c78365043214b429784f909ee49f42d7927f2503186c1f08e34a4ff44ac43c527d8a5a14bc11e824b0c3649ee1ab832106e149e64ae826310f549de4a4826310c90dc64eb837110f14986109926306ca0d5c930898f0396086493ac4f909ee3f94939c4f919b2480c0378339012149c64b389b90bda26da930c98f03960c8456592591eda49c4930887aa4e314b42978f6d24e225c44eb85ef08ae26e2938c3710bda17ac22b89669597055c56580f0a4c7084c4c782190a5a14bc27c84f70cca498c9388fe5235f336405080cb05e605e40d191af059149c692e823d049649be936826b10ca49ac43c526d92c62674935c5ed24ad49a605d8c7ca4c7084c4c781cb043213e427b926324ce3f92932c33d068a0214932526789fa13e43348cd90142480c037809124cb05448a28faf05e5498e1909257068a05740a88f6d19333264930c8650bda21e264cc26b19320dc27b6c52d0a5e13e47b68f930776496c7c3525f9b4e0c7a92ed25d04c60984435525d929e09ac431525982ba023a92bc99f248309ac43d4f819322265c25283ab1f01263e27b904d039a003c17c8365248207bc370898ea48314b482682f9200e494c9208de0a4a709a42a78878a48323cc48388530bda415e67f80bb18cd263e27c84f70b5e23c413188530146032a370c21520ad092e7b68e4919fe319c10080bb23d5084e32d82130496263c1b586e12482266c6f783591bc54936086924383be0b1a920cdef0cb6263c1b58de306b222ea71fc2e512c51b8632d836b0a5a38fc4cd89d513a61b841ac863f1e591b8629686e09c7f196c1b586612482160481f899f04c225c471f895d065e23348a08249044149061b58f0f0b02267c64dc9d705be25c24c7c98f0a5a14ac64d8df8a47309a44264c9b89f248e464d523f89f213dc3358e550196137c05085aea473496c1de8e0499370f2c6474ab788f2231a4c7cab72472263c91f89d4931f2adc91c898f208a48fc788498f956e48e49208e130c7e)) (q (ReplayFast.packedGroup 6 0x29120ecc18103b2093a8c1c13302520d0a7dec30b051536b623c896e836f35dc9048d9a8367366c2da8d9c823f06cc0db811f1b59376e23c89d29b5b088c32d89051b5a266c942887700b6489a6d6c90504ca21dc187c30f13a50d6e89389be84270c24164411f836e06cc109835b06ca0d5c8c181f505da087c4be89d303aa4564382830f12fa03fc1a584fb09ee19ac3348877032e047c4ac81f3012e003c00b804f0096062c08b8fbd02ea2a4c05d8a6a823f25f41a5896d0cc208f42d6824d049209bc4d482790de6135c04c86e702ea045c18f898b04ee047c6ed92231b59462e0079194a307274c187890513a625b443b805b17de460c2958be908f227347f283cb1765460e2988bf1070e17bc4da435b842606cc0db82f9043e274c0ea899b05960c8427c84f70b220bcc0ef85af12b20d6c9468876861f0fe494541b7836606dc1874e2b91e6099c4b1433b85ca23ca187c30f0cb64a1480f8223250e38aa187c33b04460c3c78cc8f905ba23ca0dbc1b3042606dc78c512990ea09a44814ff7a25a36ce6d9847908e626f26d9c9cf1b6311c44e04b3d84c63f6a4a5c8fd07cf09a443741b786ca0d5c27c84f7167a07d410f81b7016248fc1f785af24b608f4124826d0de61b9c1f385b51b621eac70243e7a49e381a0dbcb3d043e0bb41b284fb09f2143c27b927b1fee16bc0f9927712960f9c1f0800f002e09e411b808d036e16d470283c5191d06de7088ddb1b66381c2a581b704f609dc3664ff7967a087c0fa8357047a09247fb85b517da36c48948c8f0176489413691678dea1ba2894cacb1a193fde27d82ed06ca087c1268279049216b411e81f506ae2fbc6ed8db307fa3f9464880bb10ca219c13682770de61b9c8304fe5811e05748084b3d967a38aa7dec147011138ae27c84f70b5e0fbc6d5cfe504ba09a44314b3d86ca0d5c11e8e2b167a16d45f68da903fe453a59ece1117de36ac3708539008a2cf40588fbc9c5713e43358669049a3fdc2da8e2b247e496c70283bd1bf20e2c7d982f50572062a7fbc23d09f238445f78215225202c491f826d24b63fdc37951299c2208544298fbd817632446878acb80662b2a397c5811199076e7de81da8dc71b8c3978508967b076c59e826ca2130ae40f84fe590a6098c4784f19842606cc17c8f19043e13e427b83ef0b5e077c7f24ff79c0e1b9c9274fe589f60d1492f8e389f830f141ed4fb380da051c0484f19a4ba16b47d985b507fa196c1a28f191a193ece92e85ad07fa196c1a28d0f1e33056c851494b9296098c4334e67931e26725e4d15923060d7a4c7c26112b50cee6f285b51bc50c3e108922685031a2c1cb41d9861e01dc86741b384260a040d981d9067623d680f8553a516274a19dc52d06ca274c2a981cb067625b47f2923f0a5a031c9498d9a867725b443b833b12da3f945658d9a8aa714b44b6836513a62414826923f10ee016c125cfe518c907660d982810a5a266c4b681d913a60b7c7f28f2c83b306cc109824b050214b429782f90432072c4e9899b03b2499491f81ab2515076643b825f12b216b44b681d906773f9467e80bb18c9076627c8acb1ccd06ce140824b0a5a14bc109865b0cca06cc19d901f203a4a140bc81a50aa6072c47a898f05ca3c6404781d8931f11e44b548f592de49fc47a82cf248625fa47acf191ab62b2c0ec4553839a413440780390aa62f244c7885305c6356a19dc1b304960a04296852f042623d419d8fb287cb076478c433b87ca0b9478c81d905ca3cb42f6833b11763916130895c87cb39144b18f1904c20f944a44fb3839a413401c855305ca356a47ac52f24a62674130895b12de267416e8f1907cb076419dc4fb24c20882151c97304ce23d20ecc3cb199106ce125828104260a8c0ec81b284f319ac3348289050e0c2c070818a83b30cec0e5821906ca49d491f41b38676072c29781b3189e3f045658bda83670d9419d82ed24f6072c10c81f509f213dc40983e5036616bc23c81d907d621d20ecc26307d6255a0d9c23d0b5a06cc2c0887a836714b427d84f90176015c02c8cfd1f66325c63d8373246606cc302871f197a3ee40ec83bd04f233ac3448fe180be0ed21f2c52f09f213dc56583e50a5e13e42d68e679aee0ef48018d86902716044b842a38426092c140833b03960864296852f09f213dc1518c4f1fc2204c45d82611f82499c7334fe1a4de31927e0c3cb178938ee0ad80f485470a8c109824b05020cec10c81cb1c7613e427b86651176098493291af1ccf16bc1f986e588f2255a2dbc47913310a8e109852d04960a0419d8219039638ec37285b70545390e037824e85470b2c190866505e6390c135819906be1c5437f82a304ea0b24086847310e1390e43580bb1c8649b467e4e43959649ac6cd46e58cca4a044b182610dca252271dc33b03960864409927c9c73068c91f48138cca2674130895b0dcb499c8d7433ba09a0cec1b286e510252f265a08c648dcb41342a9923f0dca2d062f68de08dcb14b43728aef879633f24c7c269017633f42f6890890270d9491f880fa25221e219dc1cd0026003c82686651be20bbc72a923f02f2068c19d898f05923f8466c86cf8d9e098413388f08d9f23e412e894e8aa723cc133825d04d2258c4a4900710c90a06125821306420a042da89d312da0b942da85528abf) (ReplayFast.packedGroup 6 0x443c89e40e383660fe40d589cd0366047c071820502062754339816d1192065432d81a906de0c8403f913682db196c0d4836f09fa13e427b866b0b223eac0428087028e262c4b6816d0c5a16bc26f8faf0b1e0d6c4be42a38382092e8668bde8357038c12e8103023e081c0fb8209036613dc2c881ab054622d44ae824b12ad0a8e32d81a906de0c84942807f0b220a8c1e889d10cf6065425984e30ece024c09f43d189f216b480184f70cc20f4426784cb23061264947843f17990f4627c90030642079c1e889a7216227121e8c4b518b90a8e46388cd0e5e19ec25885b90f321db40cd84e283cf460c24b41ab8cb606a41b78085028e05740ab816d12ba4a644ab416d8352196c94280a1251e45ba081c11f01c608140e08c0b01c606cc081899b04b2256494b81b30206038c4cd825912b202840b681ab023e07dc102807f0cd6198433489d503ce23240c983330f5a1c5438c87030d8612f486e813d131605c408b831b031609d415a82ab12f9079e08180e3133609644ac85ad036602840b681ab023e081c0e084fd09f219ac3348085010e400c0f384c7029226d40c5858f08da26fa0f3c0870cb6079c691912483cf45ac61f83c11885040e0b6811f01c6081c0fb81b304ce1b3c0819275117a0c8436785ad132206ac27b899f06821604858899702664a3c5fd41038cb640fc0d9811f01c608240b682670356081c0fb82050382040c45e82670d9e16b44c884f903ce0cb44c1925b0b022fec62d923b075643cc4cb41e78b0245aa081c6710d9e16b405084fd09f219ac3348591010a021c0f39003054616042dc87930e06040c4ca858f031605240948f8082db047c07181f7040a06cc0b6899b139a275412c81a10cfe25641e8832106be1c643b6927521b623221e8c67f0342275427e83d111920ccc25a901887a309644ac80a10cfe06844ea86690cb6068c042808703ce25f425884e30ed21dc4381871b02061c744df91250b1e45120b6c1f70412081427e82671332267c0b688bd0b22092e33d90db0ed61e54125416d8d9e16b44c8867b0142164433281a3010a021c0f382a30b0212c42dc87930f321c0c3b687410206138c4ca816d0b1e493a071c1b3023e241432d86b5250a0fe448188f9034201fc0e0890901c62294923913681c71b3c2d688fb11f20684050867d00fe13f427d84f90cd6198433481a3010a021c80185810962138c3b3873707a60f441c183ab120214c409484990316125c071843d0b1e41ba35ac90500fe06cc35a929b114a2424479865b120a12f40d4836f06420b2c483816ba51204fe09f816b02814a262f686710d821b0c3d487b920ce19343289288a537196c0d4836f02ba055c484928d253316042588d948d6b24140d986cf0d6a4a5e1a29275814213f493a46b58d6a241447c867d0d9e0b2c03f81b309fa196c94b88a503260cbc1af87190d8640fc25e8140a52f028493ac1a3010a021c0f382ee8d6b38ac482424b8b0216e20f3c66b0cd23ebc8a2818b219e048c0f380228367047c35a81b3040a37c432d887704960dac80f901d064227340d288c9227e2752125c6b50366081c104896d1be2376c4e689d305ea11cc4df847720223f744da843d0495493e94b83dca0ab41142a946bfa01a1ade23b89b48d6b06cc6f886bf0d6e09a44329239040e07dc1029275208a1ad4433880f08e611dc438901110de10f47ee48ff8936404235bc26903ee219491c8207040a070447f86b510ce49d4407847310e211dc8088fdd10de10ec29846b58642063c07f81150d6a1adc380879f0556040c158829904ee21c432888691bc2415424d84a9097621cc4379245881a45e247fd04524e91afe0d982690cb649144078477201a21ba0d9c905253248e40d98df10cb623cc35f836b203e493c48146bfa472199416588ff0d7d493e19085e51682378247fc2cb24724a6c48182f5120e17fc23988ff021a493c808529b8642214c6f0913f832212d486d91370ed21d9c05d86b9012644fa35fc5e50cc2196c822836f120605dc33d903f066a1afc86d88f70ed20c6c37f827505494a660d9865b252a240c80685fea52b11e448341b39be2196c0d9836b203e40740c681a510a624144528081252906ce0d9890486e30a6465f41b386e206ca821d0b112012d0625a9042836723cc6f8866505ea241c8868b41120e11cc47f810d036603d4808843f08cd0dc648292991be20d94190865b06e2056c94d90a312054a7608688fea5370d5c94d43719be24a646f088f306ca0c841ab83710bda06ca94dc47906e14a666d585ad1be2196c2c88665208a0dbc845818d02f2214c47d8905120622946f080990cf612d4238921911fe4a5e1c78468a52b0c8448191371bc14a46104820717b54a3e33086690cb619948848a0aa26f12d489b90daa51b404448152898b6a188a93ac269248b3f6c4075239a47222926d5cdab120a21dc12d89589be337c4482924510ed49be8419031049d49b652e8a5388e2294a935c15d0689499e2da8cc8a4cb013c0f852618982404292fc0710119494e7b282c8928b37ec64883bf1c0d24de4a28473126d493e21e8466a48704cc18f5223806e3eca904c05303dd2f865f0820117d944260279108a35f00dc04851958b6a343a721c0a51c851b7629c91cd0dba15525e4c67903322f22522c47908ee)))) (q (q (q (ReplayFast.packedGroup 6 0x24042f981e7098a23f2556c04307ee240c39b85a310a625cc452808112122a1619a913694af21d412d895692e72194479825b12912566483887904b6256a47cc84d04b622d245dc87b04b6257242cce43219d1fee23988588f4f273c16d897a8e0f1c1c90e4793a0f6138a39bc19b032e2172397c21506811c76023906323c20172382c96b0bda2742367c87504c6255a0d9c6e303651b0e5f6829918511ad60bb84948087162c021468d820e108233cc47924f917be6fc8207189d157e0bf82c88a6b03fc90e43d380ba1a7c34643cf8cfe40621cec79f0f4d0d0679f8d0c8603481c68542c7a4ba21dc156cb4f1335047e29b8a5681c73db455e406580664a4a021c4ff00860fe42a9806506ae13fc08f81c10086038c111821f07f236cc16382f2845b11d423c89b680cb13fc08f81c101c6010c10f81d507f202c40fa84f909ee16441568db3058e0c044e7897b0cee456423b834b0c121c1438189b307de1d041c385af134e0e9c11e84d7071e09b43ba83dd07ae274481b86f30c5a18a4032872f0dce08b2180c4ff01c6047c0e08043043e0fe46d982c7055a075405881f509f213dc23c8475133a26dc0d48387247e421c92d81f3229a08f43978c5b04da459c3d542c789f213dc0ef912d073616ba156c4ff023e070402180e30446087c1fc80b103ea143c27b8029038a1b6436a86a10dee01741368041047a07cc17682a3933211e44ce428d81ca062a13ccce90e25089e16e82d512bd08967cf8ccb19860ef466241c398c631641e28bc482db266405fc26112ad02f6099812b084102de0148ff3008e3ff2044cfc10181010e08f80e30112010c05b89d307d64a2a05bc50f023e038c0fa8089008621dc0e0821f03aa088c16584f909ee16bc4d4824903be25f405b823d017a43bc05d86d10da61b9c3479225180a2af460183a50796300205ec11f01c60224021850f0382088c10f81d509f213dc2d7823d03be02f44cd81f510ee0b2c4d4824912fa02dc3618bb7193e3fcc369868f0ab61b3c2af40bd859607d41ab86b4816f026411e85910682071436886d50da61b9c37b868f04de02dc05d8c630e5e155403084ef045102de1a584d7194233ec3d585550ab60f6c27785350cf21cf439f82270e06195418082ac816b04341634043808602d42d683d503ea070427d850f09ee088c10f82ed24ee07cc0078019073a0a241d38387016e03dc3988bb1051902de295838701ee0a8c79f8b85240d02d627c84f70b5e08f4021835703ea07042878223043e0bb412480b50b6a070c36886d50dce1bdc1e78c9f0ac605b205ac4f909ee16bc11e824d03aa0d5c27d850f0cc219a432d85910cca0d040e286d10daa1b9c37b826d07fa41140d6927b04f202dc05a80bb017a2a14544872f185641843d582ff18b60ed403c83d3141502de12481d5047a1984334865b0b2219945578bc7155a328465f80b7017e1eac67683b500be01e41128a0b05fe0f4e07e911502ea25d43829158879f08f4124826d244a02ec602432595ca1b42021c71d0085070e0e290ef00522f120b6d2250f5608a47f08cea808749742d686bb03ea08f40e0821f0492077c0b681d504460b2c26b850f0b220c940e18341038a1b4436c86e70d420f3c02e8043008e0e9473443cf8a56318c633861b24f90d06014802d178d070e1c38c990a560e0c92e85ad0d7608f42878591013249f433b860903861b4437383411ce2186c73941c3838607142f7802d19fd0d061a584d70f560f6c39e873b0e7e1c0c39b8655055a0f3c1809060864b49742d686bb03ea08f40e0821f0492077c0b681d504460b2c26b81b109f2143c2c88b49038a1b4436c86e70d421a9c39283d3064a399465083bf07920e147358e6f076212142148e6c864b21ac3d58043178e314462d806120c20ff41e483b101060bec62f84c3064a0d0462343d3a4ba16b42c883d30e5e02ec65043d38dce1aec04c925d047a1eac1ed873d0d7209ac3fd834b0596135c07f819707a6045235dc99104d621b235ac87712fa274c137819722b203fc37a87050da61aec0e2802902290226071811f01121ad23c3d27f0dcb2cf43724089838213dc111821f05da02243c381f2811319ac334865b001e005c025804f0112422c0d28fe68f0f196c2d6808f07fa3f94845472f980e09245fd471d8b02495a35ac0e3023e0704111821f0d6a266c43b825f12b2077c17946cf86424942361c56312b216b44d480990382087c0ef897d133606741a38223059607d4287859101fe1b0c37386d10f0e070c0e2858300520cc485546c389ae1eac114806722291ad692e81c109fb087c0ef82f30445010e3d580ff069621ac436805d033200140218225222a0f6c17f91550e790f4e3d5826b032e015c05b8991222a019c34a811d044906ce29e90fa82db25cc135886681c706cc071816d035248fa1e8cf8319f60efc7b4435ba21a241a173c0e51f7906ae37a91a282db038c0d9816d133624141fc89cd035638e446441ab8cfe068425984e30ee21c6c173833313a905b607181b3023e05b410482670d9e02842c880cb07f206340d18999117a19ec25984e30ed61e5445d85b882db06cc071816d07f2240a0b6d23f11f2068433e81a3114a12cc27187710e36229447c81a10cf606ac0b6835e835723e416e8e2a82db0cbc71541038236) (ReplayFast.packedGroup 6 0x49ec19090110b5a11dc2398347011221b4437900d098221ec5fc884c868f26bc80684c1118502262d18065208a06b432d901f059649ec23b901109360c842d69259011225944d0900d135a22fc94484168113019432d85a3208a162c33283810cee404424d832104ce407c16580fb0b5a010c3308089201a13041a1834701fe0e7482f8bed081e0e3c902873d0e761c0c3d480930f3e487413a85e30a66179432685b522bd14ce4668417810204fa1cec1bd037606fc0ec831e811311dc33b90110936411419085ff0112105c4dc92710b0219341ce915e882f186c2da905687af42c44b4434792ea22e44c090b112f10c0e0ef810d1fba178416442afa40a0f5c1d58872811311dc4bb40659b66105c4e78665008616ac2d38267180e01944cc8533060625ec30480ff05d20664050867d068e16b44d384d70cc2164423b89b317da103c1c7846702fe05e4065925b093227141d583d70e7a1d0c39f87030e361954157835f0c5e09d419080888607077c18146798f9e09ac3fc87fd0a190e061c0837d08c5105e6d9806504ce169c2d580430cca105c33c80a1180a08b4401850d081e119c11181790d8d105e032841705e51b1e82580ca882f36cc13381df0b4e16ac0218665060704341648fdd037e0e042f0850c80cb01946d940fb85da444c0ef80fa80cb0c0c332865b0b46169c021866118be273c1168bed081e119c0bf8179030a0dbc93d9007074a496c032849908a2057426543038086099c62f86650eba196c2d385ad0cc2328423c89a712f61e9c1818875035202841b7900724b6019423b89b317da103c1d2846708a205fc0ae8ac48607182407f834b09ae19dc330865b0b2202640cb92050e7a1cec3a1873f0e061ea43cf86c70caa487408b830304ea26247d5831b118e0c844e887050236188c4e285b5082e125424d864c9943010c62f8665071e32845f68cbf88ee26ca650c38f0086317c3328bed0459317e2d385ab180e11e440c881d0a19301e404880d0a191d76176924c8e5f052404842a38e5e092a133c5a30eba37c41fc85a30aa61d741ad826705453006238899493470e8c02882c89187268c46189c3216226ea527ca4f12951d763ae83f91801300e2d18dda98033004601875c90070e041be880d08c611c44014c05837a06ec66c4c038cb606a41b792850086028417a8db30cd619a4086912d1fba062c1be840f03b206ec82f4c0197f60fe43ae4bfb92962ede23b8475139d252e11689b291f7240c23a88fc8ebb168c2d6865b176e4114190894b201a404424d84c111f62fec43b89a913aa23244e3819700b60264315808107561e8c3ae80c097f709a46f0923910da2fe6858887291f7241447d8909208622924a5c5a3129611dc4074bb78b462fe45db47cf8f9e1f342864bf98b4611e44074bed881e118a5e6c40f1fb92ede89489cc901f203c4e94211a44e0844605494b929626d25a7c87904be256a45dc8bb10e92b96057818a94af295c481468d88d21a342314aad80e608da540c12121ee432a53ec6c5027525ce2f9896e92bf17b42f5891092a308240fb8bf884f319bc8a383310bda09e247cc2e91c7d022618d8988808702241fd80428ee308540ff82071b51022604483f7008502263b888650ee20224435887510f623de33f8199096240548a347718ee2022402185a315011dc604480430b42168c33088bb11ee067c33982650962138c3b287710e721c6c8a3894f132222f486590ed132e0ea40948497098a11d44c948f792ba097c4cf48bb9332097c4ab46fb861208d2044c043011221e41fb8fda8d830b2c11143058e020c120f3c2e511f102260f3834d0086022432d8591032e1b048758fab034a0c8480e82cb05da1bec47b88bb0cb6069480e82cb1f5616842c883f711f3274433789a7131225ec26b862d04ee03fc87246fb869a134437d896112e225bc4af862d0ce612c430491188df711e44c689d712fe18b413b8673096203fc27187690eca1c0c182c709055608fc18246c18112010c36088cb08f20fdc46346c180861bec36088f787ee25aa360c6c111770fdc4e746c182820fdc4e8414185ca065c19a85ed010212f40a086c10dfe1c0c15381c1043e088c0ea82ed07ee45644bd46fb9b5a0994379c47913ad079e1ab808903ea010c2d8826f0de61bec37387850b4607d427c850f0b8625742d183f712ae25242d089510132065c2d886610cb61644258867309c648643b28abd0e720f6c1d483ab0f56255413288b521d63eac0f3823502ba327c1e28e7084cb065c0408a848113010c2d1808904ca22ec435825910c522ee429826594fa099412d894e8ed70434164408980860fdc2d085a30cc2196c2c8897311ee295c0cd88f921d63eac19088bb0ce60224436886310d212c431684e30eca1d9c39c879f21da432c32483a910e617cc0f384c510dd0226339819b04b6016c4a8894d013212c431684e321721d943b587390d5a022247cc0430b4625cc47b83f714ae168433088f9155a21b44318ae510f52cf61038d0c95cb12cc19a90db08e21d943b388710e72024c87690cb23fe0ea4439811721892ab602185a312e623e40cd825b01022a144ae48f78086168c4b983f70b42198432d88f111f61cdc4818aad21d63eac19088f7121218b433984b109c61d943b387390f3e43b486586490752)) (q (ReplayFast.packedGroup 6 0x17e62e685f8938300cc21f9092932b270460c899517c527064e090391b3d270610781fb1c3d083660c820d17c526f66978d33077634aa4d7c013166d265610781fd17e526062e585f892f325e46228be703fa2fd24bcc9791bde080c6d1497983f6083c71947778bc21dda4bac51b1bf9256689890ec91c736342188d7491c319f41b148c388e628821bec67d0b790dee1be837b074d22e60748454903b43442654415825a10521f0cc3901763332183c56f07c20ec20b8d21d02e20c1a3dfc9fb1eaa1efc1e683c91eb1077602481dc902b05e4274480d86520cac4714803898642d23fec099012e277209dc33502751f5611182b9043d1f3e12583410e3a0c02335c79f0c8919a633586690ae2423c0f947a795a23fea3c3c39b22591de62c08f2e8eef03a4210435f8fae09843ea43038cca0c0c1af475d8eba27a423889e48ebb11e423989e08eb3037c22746bb8cd619a433282c903163ef4146c66b0cd2038414643e587ca3caa32ad26d08f211cc526462f8c5e1aec52986548d771aec317c47908e618ba35dc65508e21aea39fc53f07451cee1df8d78882b105424c472f8b0242e238dc5d705111c2e14c8d4a882b125c20a84ce8e0f14dc11d470580523ffa2b8c04f0ae1078e0bc92728037006c00b800f03c63ebc02a46c78ae2087a362c323065e0cc447046bb93ca0984511462f8c5e278235bccdd0a7e0e9a2b8c66b0cc219a432d85708cf315bc1da465594ba289c13089e88c5f29341308a208c1b01b4035818a8bc7003c00880ae8b5f039418582848b5301b43974571a0e607ca228c14301210c1622884570baa17f2141c181063d03f607e82c8827718ac254811b027504fe1fb88ba80cb439c111404380ca010c09f83f713a50196021865b00ca403414142ad8a0614142d7406580860c141fb813f00ca0ab41fc88768243135c090862f0ca90f764c883ab132d0e064c9895304be21ba182c2830086411419081ad027e196c18283f700850c1646489d512da063c274849b0982271c08d862b027704ec36290668507010c1fb813f0d6d099e0bc846683cf0c6491b831a8087079c021813f07f6274a0f3c04308f204fc1fd89cc82db1984332828302da0b22021c065008604de09b8141969e267209bc4791175010e09f80650086196c5fd814112b2274c40c881d10f2273c83c81e7203a0694133896f12fe0b3c09b4267979a36c20f3c9cf00ca256c330865b0b220b2c176897f12de03fc09b908b1f56275c190898d0ce618b413b9127060a27043b2921723fa272209bc97f01fe25bc4e784d1119604dc4c681e7064244fc4eb41e78cb60dbc0bb817903cd04de194813683cf1984332831b2012119c6d9414197f6019423c887514ae050432d901d02f204fc4e680431012203483c866508e6099c4de414180ca255c1a6813f139a168432d859105da25ac0a08fab03cd05064b5813f139a231c0a089d084cf103c233416d82fe0c7a09fc16d04ce019409f85030b6214142d7866507e6273c23a8381136d05b61338065027e140c2d885050b5e0fcc032813f0a0616c428285af0cca05b41c0c3031b6505b623c8cbe827f099c032813f1cce11e41fc816c845b046c53e913c827f04fc1fc8266827f196c13381a906de0c8494282cb045a019402186610b222fec09f8fab0bfa0a1c1c0895b139e25fc4eb898d12de19ec0cd80ff0c5a09dc893830513821d9490b860d13910e0632d82671f564a1416580650b2219dc23c8380827f2fec32d826703520dbc332813f1196273c0cd83210686275c6d983dd0996434489b8185212d0f764eb914d22a249144e4413f97f6196c133928508f2231c4b5818f03520dbc19082cb0b62010c33285fd13a21c1423989bd07ba15c424d9289027604fc08d807f138a032c0c290d08ae32744463915d097a3e4a1c0c957131225ec4b589d10e0a0d3413b862d01fe18245a38706845b196c1168381201a15c21c0c0430b620f740328381082e338c73383450bfa178c2f683350b023d422b8c0650702399c23c816c8a6706ec0df82c2873b15c48f2438180ca196c133839d070211e42d4422d80ca08b473384770a6519563ac8778845b099c032865b073a08b42d4c3f90b51178e722899e8b5745cc19681190e1516a6481825d12ad16960148ffd1fe514ce4a982611325105e4b1826112910f762b38588873b0bb4942438192b60974483426780ca49fc133838086070e6c5f6426784ce019432d925d203e49dc8228321059606b4806830309d2063c24d84c124f24a2409d811b12aa098c439438180ca1e1a1afc5a90b490c0e45a82631099099e032826708ee49fa133c95304c621ba032c06504ce168c60183f91399099e032804304ce0d7c2d189d30b46300c4e688770b5a26a404c8811102a417c14985ad0b4626a426b865b0b221994181840f08ce25f42318179069618241c784e9098227544e383dd0cde18ac3bb435f8b4601944da85a300ca0d1e23b89d281130cd445e406580ca0fe404442af9c764042044c08924fa010c2d585a70cf216b435d806504ce11dc2398c990cb64034047927d0cee164433288f925020d1c4358871109a06645f6840f065e0e3c233835f02f21c64274874109820aba1a3c26b132a22f45e6840f01020bcc2338c6f020e416c11140898b46019482281ad0cb6) (ReplayFast.packedGroup 6 0x80429c85550ef61b9c34588dd1ca601ec8c98af91dbd217e7738e79183e0e9c84a80bb042a464c1ef9083180e217c7ee8bf921512be628491b908b60f5457c8ee2965310f485f46e98dd21bd41384abf9dbe1b2673c85f5804e415a245c57309160eda2a8cbad213a0eca080c07507c60eca06bc48b19c502ce61083c5079a02cc77b8d431df2308c84d8fbf0a5e3bf46e9861b0df902ce61083cd0aa235246a38bd10a2202cc6a2800b20863534830803d1cd2340a059cc21008e009c1e68d4715862afc1ba83ff0876121483b8bad1a06346c0d880610ac602dc7358e690d1202e4059806720c6040406b86c88aa330841c783c5079a3efc01d85511e0e309c782851900163bfc22180df20ee0e3427d90c88aa33efc610909b0892143c27c84fb0a5e2ca42a88f011bb230a4785802d008e116c21585cb0bea1b443cb8e3b1db117d634587450726100c1ea847d076115466108c25001637746168e692085002e22d853706ea186c21585cb19ee002c00383970e5a1a2c395878d0ef613d42a885f4984b375461286fd0c363c0a610c3c5079a433428883a5184235047788eed21363efc22484fb0a5e3bd46e8861b041e3fcc36b86d30f1a1a3c2ad85810f9210ac5948eeea19b0e947794cf78b9614dc28c845b0c36101c3a387450d1e33da006c379008e116c006874d080d43268378459219242f48668dd6a193374c8648eeca19b3bc4864ce6920c5431e7348b84a17f175485ec485084134f614c82a11a7942b66b782951a9942ae0ef82548d6703fc35982da8c9b0cd42f6864c827b0464196813c820712a408140b7841e02da850c4470bfd237611f922491a32344362880d11b9426629c865ca12f1214486508f896242e24cac581132941fe2c68529044541ee22b921f08a9419e08686171fc60b240ef82f8a0c3111c82ec52b0719390e0d18162964719d408d84a91645368604c90be8e930ef43a44b6b8d060daa5b0c515151d2d561958170963f390c6bd4a238a2a288a58ad14d13a52c2e28384ff0b09095e0de8256960f3f747d64b03a25a301c05a42a585be0cc42f682a4953741e42e34355960e2dac1aa8b0b15360d4483483c516c10d5658f8b1516060d541a8894d069e2d544a74b07963e0d441aa834f16062c1c58a8da1129d2d56191894896072c0c5aa4b1582fa08fc58a50578176038a821c45b20c540fe2929050a07704b407541db83b608a237ec517041e3fcc8718b72864b0c940e2417185a209dc31685ed02e21bf484c47098d06171a0b8c7010e1205c280ac129034e130c0b141318262405281cc1a906d140de09986390635406601d838ca02b04b40114fff886a2b5a7fec437086a10ac5b3848516c9184e00891d4875f10345f6914b08ca197c309817f0b1e14341d784989fcf04cc86346318c6218d42864fe58a4210bc32082a1130103ce00a802101e53f8621a8b669f9339cc53b4f2b9ce63cac7cd4fbd8ad215ac2484f3f9e7e3d523a8c4311eaa1d1c3a88f9a9f3f135c26980690aca0eb251cc4d709a613542688a49073628e27cdc4d509a241725abd03d16ad3e4e09a808e9f0305648604f6d887e41d27acc43f16513d5626984d50b96100a79fc7450e9d3cae3a9872c9ce7135c26a91908457011c1c9411d8066056485240678dce019c115811d0d1139be310855a965b148c5964e6d804e0172735c6d11fe539a63988e678db63fca1e7c63f0a32160a122c09b048906860d083ce975b01ec5d64e65802a007c0464e459f3607ca721cd09053234fa65dcc8d053232ea71fd03b039138e6309846886230c447e44e338bb60a1a178c52105e138ae6ca8d79077636224b9c5eb12e5387e7eb8da90769382e7628eb3078a32ba2ecc5dd0bb219b2235c60f0cda17742354de19f9a2af26d8d0331fae36a60528252835706ac13745d18ba617443364637a02e18dc2bb831c9b3f03b40779080818b06740624cbf8c2e32fa062d1750189238613588e08de3150c33642578376095a2cdc19d06c109162cd90ed0de209126c6d28112d9348e437899304d626d2685c99312ce0c8c4c34b37966e34ca676c86512da09a44794b1192c22c444b84ce9866219d48d4914699c715cc1d84cdd982e0f046094ccd8cc2195c2e34cbf821a44b47ee8c0724a51bc63a086f0994319f485e835c8b73081c62f40e3808e16d4288821501c5120e1d585970ce21604252862b0b721e643878741090605ce0b983da945319ec3398a2893d3098c88e49c18a4627a24bac159138114d62bd897485b70b6c29a4bed8c1e2fb264cc59b21913206015923298bf147487740b58c2e02d2603c5472411300e2b7925a969f135c88a46b786f61ada1bfc5ad06fe2d3c33c4bf9890a0c1a5f9c61f0c423b2a41ec45f084520ee41e847908e620ea5f0cd2b086e34e25e6c56f07612d3e00f905e8f8b1f1483f84291b212d1e0bf8494966f34e421c8d2a958b02840654a278a8207b2461c8c3144d265633d90a10b791dc63b88994926b10ec83b437d86fa2382236c46d126929f68b48a5d9836083c6e3479ba15a0df63cd837c94af323c0fd8c9694a72ed40fe8bc493c3323c1018c8092a308fc4f047718ee225445f04a4d8f8a41fc2148e0a9447147c7094a218a423b324fdc5171f2927a628d85151c21279628b851d0a463da24f0c20323d5))) (q (q (ReplayFast.packedGroup 6 0x368c0df8e23037a385c18b81270632189409982fb022e095c91787f90fca20143ed82d30952064c5918e3521aa00b414c85211c7e2e0208bc257037e00840dd81bd002a045c1bf87e5103e075c2af8d430fb61fcc19a80f11a25157e12b837f022e1f940eb81bf03761fdc41b87f304ee388a1bfc7f5037e06ec05c880108e62062160c1bf037606f418c83170cbe157a08bc117035206fc0de82c106de195c18c81718fea05c440f436d88f221020b8c7f310322d543fb4117822e0dfc16087f4822f1fcc27f850b0bfa06fc01081b9037a005408b8af90fa203c208bc7f109fe142c2fe811704ae05c413181bf037a0db46a187cb0bda3a6a3e5c1bf223e20aa1b6c1bf004206e400a80f11bb234f46834171837e00840de80150f961f640b885ed0fa637646a180f0822f1fcc1b687d704ae025c0df81bd06da211c0cb8b55105204cc6a18317107e1f8408b84d309520cd452b436d837e00840dc801521d603c457c8dd90bda2062160c1bf03760bb416182c10cb205e41b647f19092411423c884486ff0dfc3f247d19a8620da3e5c1bf037a1f4419583350fa6350c3e542578fe206ec0de8cd904ad20de3f9881f06561fda1bfc1b903761dc212bc7f104ae0dfc1fe81bb037a3e5a419c3270fed1e464f08a531765180e1908507003e0ed4285802109fe00541c684210c061efc0ad87c5106e20cc41c85970f2116b640184c30cae428a12bc0ad0b5a095a1bfc7f1180a06ec83581bd1f2e4604127850b09fe0dfc76c80950b2220443ed87cd0086400440f4ed98cb613fc00a900d071a19844018b0b1cca1ffc4028043075632aa76bc49b156537ce7a58ded05323b5a611c31702ee308c18c4dd9837e06e48568df2826704cc6ec4ed19aae10a46a84eb3834e131c0b04e9d86360c5c2ba91e49cdf0564735c071218139a622390889ca7170c2e285d09c6b19d48d4835c9c4b3b3c74d42f185320bc26fdc43708563d726f4c4350866109c7b04dd9837e06f431c831e995732ac74e83cb1d6d16fe33e85be9bab0ce49004dd39f46331a3a4cec50e923aca6e8d0652072022a677ce3519de3d6c1e28ce482430d2433b81209b9f3cc47a18f3707763d226a2c2e911c3066447041218b2e04826a1c3391a7d0b8617082eb12dd1d9e05090aa82e71d0438783ab02e642ca335c66b0ecd350622d8d668273020409c46498c5619d43244d3f824e0c5a5a5c29b169527d626a84d308151b164fa86c49a37148c0e24d039fe20e120eec53d03b933e624e8a80960f0ce45834cf79a7a42b265dc6770132165c134854f1fd530a615d81f094af03fc1a590bb227127864f0820f14ad30967f384ca9847195c1b74c21997633e25fcc68321192f4667c8c6101763b1a59ac17f02f2058a598c0ad1fa52c1e7ce908a88ff35946b4847f1acd25166f4894493eb0ccc46846c591a21b144fa4af995f20a848564af99a220a5c681448f8cda123c55f481d903a133a572c3df20652afe2ec842095671a04851479393122d544bd44a1832a12843c94a79864e192a525d0c509952916243863a926712c425589329423159c2b4866c93cb183457249c18a462aca48cc0810205237682f850d0ada094a44ec4f91495169e18883670cd908c611885a72151217e05c883d81d23f723c5c07121691e0e2ea84208ed727944e08dfb0a2237e236fc99d24c6274a364cd61086e35ba359c33514211a861b7865706391a5630b82f48bef35ec21a8d748b57133c26585a5890a115220ac4150995160e2258e3a880315b42004563814602741da44f5a4360242200d1c9046a01cc12a4205840a0de6291889c831b168439f40d381420952068c0430b8d02e630b876a816712143bb400581a61e2c05983cb01a2373c73c80b903ea317c36c86a70d421b44373851d01660f2c60f8027078a3b841e680bb00ba0444002804701063b7c8c98ee71ca616d42b185831701034605c80b307960634768821901a1063605983cb1cf20f2c05980b90f0a07d477385110b6a39ba069c0b307963b9c1e580b3017207d436d8c5f1b9e307c73c88dd1c4a044c10c8ed081730f2c05980b9183d034671283cb01663b9c46e8e78817306341e580b306aa2cd41e68ee5078a3b8405c8ee3090a040407383a707be0ecc1d880790a0a20f40c540b9879602cc7738abf01660f2c2d58eeb06f20ffc0138ee716622ccc1e68ee5078a3b848c983df1ca61b240da80610ac63894101804501a613d437380670d12489406884010486090469f81d10896373c49385a501722d3a27ac6d11fe6373c0e88d3e81a7011410185390ac601840da8379004e14442fb891909ea1b2c34e877b04821b7c34a805d0aae2ddc06980b90d6516ae1bc83ff079602cc7738511078a3b842e585ab1dbe464c1ef8e530c361b247128539040617dc7e846c9960e420a2d5c3cb01661b2477344e794f2418a0c6c0b3079639e41e68ee509ce05ec1e28ee11dce2374712818d07f60fb47eb83a72106307c05d85ab1dd6186c43c477f980e0e9a2d5d09f16a63f7421e8bfa831b02cc1e58e791dce237471285b50a220f3477284e7031a0f14770885f03ea0e9c8c98c1f1ca602ec2d5855b0c362914775844b1a7d16ae2b18061004e1dec3c1877f0dce1a9c3c48b810106160e2d5858291bb02cc1e585b50a220f3477283c51dc2) (ReplayFast.packedGroup 6 0x110c79149958b1e11924acc75308f5176e2ed828892570a8469c48e98d1e1562082c95921b503ae08280ea91c748ac18c48dd83462012456ccf71a0d08be117812f21b2094a1bdc52706f521260e08835040e0824632484786123d92422c3df2105210e027804b031503a607485e116a121062898fb4907f0c4c0c5483ba2e204142114839842a14e4589442f8896234a216c839085a364421c8d72885b10b42178d7a9073238c6cb45a7869e0aec15c85a7106f01dc0c548359b923b2c1078c1c90670ed41d98573092920c606486ee89b3062c09287f280a31364028453f89b214fa417c4d91ca520b626c8e32905713644f2482589b22842247c4d9091d208e26c8abe8b4f13642d3446b89b211aa40fc4d91085183626c860c8bb313642ec45d189b2174240cc4d91c89204626c920a8bb713642ed480989b244ca402c4d922891bbe26c86ee81cf136407347ff89b2282a3fbc4d920e51fd626c900e8fe713647ec466d89b23f2a108c4d90cd9062e26c818a841b0b2c812821104191fbe62b8c4b07922f0a1fac07107ea40ca236c46d125a11c4495446d88ea11b23f6c4d902863f622bbc56d046a15dc857400b8a26002a3f5c6d30d1e2af2250c11b09411f6e8f284f920951f362da91d68f93112471d4799885227023c7c02f07091db600791168e8716d432a470b801e07ba358c2b305e9127e24f88ac8a13116c28445f98a420a642fc46918a4e162233ec5270b1916b64a185ed1281161e0078ad489bb23a446344d989b213746d9455f89621f02285c70b1a1d13fe25881a086db301c896425b88e228d212bc52f21cd06f622191c483271fbc083846482e31c8c390878d0d1e1f22062d0091fcd025e25884a51405005600a87f2803f0f347514015803e0fb43e681bb037e05c40de88250172005404b82ed203e20ea04bc1b903761dc43f64015837a211c0c98257012e13fc00f882f05ba19f42c382f903ea005406241bd832613fc0df81bb037a096c1b680b905e50db600f83eb1075096e1728586837b05c40c984ff0fea0b942c382ed0b5a157a0c9c17104ae064c131825b10461fac42382ed203e0db20b8c2570a161a4415484ff1cca06f404087db01fa0ce40b84691855213fc0c98fa905e6161a0dec1bf037206be6418ca3053232d200ac0fd037e00840dc81af037606f400a86911a0203c40ab815b1906370c1e68b0b1b8d1a4602c805707aa1ac47408e511a7203c407b815702b6109465a8ec700c2270475284431d82035434885cf001a3ae41ef8eb08d63016414c85211c32349407b8425038a27043688e790d1646e4301c3a51cf5157e0df81b90abd16b602d87e48b0f06fc0dc8e8d1b6e0a6473a450b84c6204227fc50b09fe17f22afcbe3226a302200fc2570abe007c3e68587033e025c131867b0e861ce435887650f1e030c27183cd2275161e3e6855f0b0e20d4853801f04ae19ec2d6879922760f041e28fb08b5b095c41a819f012e098c35780c30cf61db427183c3214d161e3e6801f033e157c12b82630b321f72099c2630b32067c3ee401f8266202412b855f0f9a098c3fb85b1003e03f427f85070d0a1f6c2c383b51cca40342d686028ff334e469282991a011fde40f855f04ae27a43e6455f8abe2064404455f87ee2042099c7cd0ffe1fe440f825704be03f419086752186166c38c87130e821e7c86590ed100a0f141e181330abe1fda40cc47910310146028920c9053020480d48278ce217b416f864721a646aa410c4b1208120367a083c11e8d200609281608aef01ec2bb8236815702ac01147f1a292032a3f7c463225a183c14443f580e200dc04685270ad60fd42c446e98dd248921caca8b0729114603684508fc7400c7f34173894a165c0b947e18ce2160489e47df898213a40bc90d08fbb12c44ca47d980761f5e06f844301ed1b8e37181dc8de31754220906e8ab7418c345877b08ee2c222acc55b09d6156229fc53f0de10dee1bd88dc8fa70dec891463186f618c21d7c37b075d1f461bd8a9a82630dec09847cb86f6367a3d9c37b204d04961bd812486070dec181401b86f6006a3cbc37b24211c461bd91768ddf0dec80946cd86f6417a362c37b20f11ab61bd8fae8b1f0dec2c7402386f6008a286c37b0a19191625285970b0219c431581730f72191233fc4c3202119a67eb8551179a36a2327ca0112dd0bc62e682f085a719c41694607886a37ea2afc67514f115061ab86c486ff0c8457c436380622cb21afc0311a350d762d190aa869b00b43cb43238a46288a188c67f14510bfe037831085ab0dec11e825721010b4e1318fee8583063c5424259836a1b32121c323101909062a0866883f30b545e441d7a13a49ba0c9c2570326097c131882c83270d7c12b41759dd2001465c4117833a1aa435686ef0e2e1ecc327825f06c503f607e81b90376087a07ec1170ff2095c3f282590326045c0dc81bb103e1fdc0ba86751c362c746dc81f906ba1c64388819901f905d641987f881fb095c1a681bf037606f470d8e4b1cee075c121824105fe1fd48c281750c0e03f20c9c1930fde0b0441381bf037a0c5c09387e304ae075c08b883104b206ec70d832f1041064e0df81bd062e049c08b819305a61f7c19887dc85a7045c0c983330ff1064e12b82d30326075c3f242d385821fd20c9c1bb0372)) (q (ReplayFast.packedGroup 6 0x162a250c67b094115162a2887499cb115422b845d103932ee108853f0c310cee19d83a6997300ac5e94c9180b6065c65d49598e46186c4ac4131826241d2528ca5114bd2c0e932846885c319b463441cf85c22fec1ad820d1f9e073482690ff039e492c00884f90a5241ec112454588f221e219dc3ef07450c767ee8fad08c611942a2926483db2c0c0f58c0703da042c71c42e185c20cea072c0e50639285e070828a86530ca419a8a168bef3c7c2fb4a259b3610ac6c74a1999720a64672437199fe0dc46484a0f919e37da4edca1913b628945408a0e919f3d9c14c8ee4915b16642cb88ce86170ad4185818a86ff0dfc45643339372264c19988c082ab05540a5818a81e703f40ab80f29f4705440a3818a9ebb13dc8484ef9938234aa070c0e11df115262cf85489c4719b407b4dd383760ae426c4cc59f46374c7ae83bb198936b66d6896a911b0d6c711880e8e77223439d83c5079635c27ecc20913813f4e655856f8ade0ec27e8c50507613f2e90f850521793ed638d85d71d8303940708ec1050d22e645c8d269e873d94227401f9e86329c00f8e9e9e873d0c1e383c919653d0e7628caf879632ba655cf4319553ec66dc89c11d1d3ebe2198d328d2310a4698433b8676241a2d2c56b0d210ee65948485087a007430083b88ae7169422b456f8ade15ca7b0cf61166d1d8e33c87629ec3121484248b99a020a7c69c45c181ba22e2208c5c108213d767d18cc28c230d4c3084f439e8643c465947638ec608427a1c3bd1e853d6e1f583b2891719e424582109e870f146534e899b66041c5fd4e238aa609a47ed4bf397e63a2430d8e8c84b3173412c4df58cca0b226a4cd6b052a3522645c517041206aa644cc8b1bea37dc1e18c889beb0eec1df8c8c9917322c6fa83c91c0534f645b8971065a25821bdcc0506f520c6063883088c3150c2304187830e388a123c2471a791f8625287e0822f097c08b47d3a3021f4a777c5df1ddd08be052822e980b301400a48e5890a10ec27c83b7003a13ec2104067836a019a326c66f0c991b7610186dc8973239c25c88e492630b844984f3b8542357a798c0af03153c661708f189e4736cc5f68bfa9e3f10cc78f457987f600542bc4f1f886e365a211c45508ae1314211413b831e04ea789c2a1052e375a299c2c50a661ab2781c499092e10ec2674f01802e07ba498c93105d2246a4a0c92105d22502528c47314a123b625c88ed096e239277fc3bd1e3d3be6072818a825f007409791d89def011429c91d69dbf30bc1e58c36897312e425e8a4698b708fc37447ad87861fba359c675236a1eb2311c66f0bda188a121c2430d652f1e5a9821e8af31b142bc4bc398b62f0c1de8bc698b70f2c1df8c5a8cd7081c70644e38ce619ac2714cd391f2334a717c9711dbe258a588ce2f16210cbe540898281130cbc044899e851b0a341424eef861a0a1a03cc07907653bb6042808700453ba6258899e9dc70c3440f48dd868a237419e4ee182161eca76fc333116d0cbe198832f11990d868da83608feb02e46038b4c8c8f140428286190fe90db61b680b8874319d432390d3228d04c61cf83a102613b666f68c43041e3d1a235c4b108d504ae18e812b0bb60c62605c289245922be22b845502961224265420d841a302a235c4bd115d10462358e390a19041e0838410863f0c7c1a14e799b763a9414c8e789d830d440c54de78cda039c22a470b839e073427b870a8d770574852400d885600322bfc57f078a379a0b6c16d0d753a766dc8e97041e303273dc5690b1939de38892489ceb117422a4a218a3a2882732c61705e5394e0898bce9ca30c2414385052405392e0d292309c8b117410845798af21432208c41108c938fe35682f48a6b055c68d451f8a3e148c29a8e149c6b01c41f4483d907a3f8a319c7f50c65199e333818708d11ece04287b29c670d4c1794e2381c2176a70cc639248529962928a649c2f183404845d18ba24122542c017150937ee84381f2846b08cc11a8dd9802213e47db4da38fe603c43b68da29b530bb41114da3803a02ba6cfc84303d51fde3fb88189b1320cc3df455d8aba0a226b9cfdd074534f6148817b1a79350e06480c7031534f655685011031184630882108b4f0d942d34125810e049268dc9af1ff518b6316819b211d33de0cf9162832740240c946338c661432651c505047131f61d38c7787da420a639d0a90cb64a1262bc5d1209d30a601a8d16979b163c527488f81ce41ba39dc73b1b1122366398c7d077a31da229c0e702ba114a30ac88f08f22232308c6150c221432098c6310262125a2b9c57304212f264b7847913f910062008250950b007408748099012053c0a28a8497672ecc310861f1e9d2ece789861b1e1d2cb62828288964701bc74e8232963b0dd41bb8f3a962715146144b0b83aa05f40c586ad103104960f8812516131ab40c54af9830205ec0b14a798b46486c53c4ad582a605240c54a9b81922a6a55fc4e108f52a6e019883108a2210a542c10f031529e61fd8a5294af03742ed48e99902186c474872082e3186c21b81711901294e01b808c946b00dc68b4a2987f6162a511c2b316a528463fb81f2941718340464a038a4a1632500c0dd0045190e31e86431d35105e20b896c93d304c424a49e581c2043a4f0c9e11aae10ec6ac49e18892) (q (ReplayFast.packedGroup 6 0xb5625588ee829742bc11640eb868610040a5815b2212210c8ef803f02aa07c458982d504221774075433f9d6e0cfa52fc25f0eb928ce5f58c610532309a459c4d109aa135c51947ef8cca094a335c66b18b91cde64490e113821fbc05d8736913f00cc07b48398a8e0e9a417cc7d043d184628a8838845b127c11690e11e7231322e9d013122513762e985250b8a170c4178611161911ae2358bcb1165127e24f84dc9137132c52f48979136225c252889e94bf1eb4477d0e11912082478948eb91d623bc2598a5e984b32dc1e18c24890f132c2438cba979712cc4a1489b8962127444d48df86fe237c4b749fd841208545e544ab895627f425b8a04895712ac25889fe94b32f546b5820f1a0d01f603e84648f1f1e3c6b04a43893a12c452144a38956128c25b8a588fdb07fc77b418383061fb241cc02b1071127e259849e9dc73f5c78a4a9b8cae3b8a2eec5690bb9091e0c08246940306fc500412583460492006c5cb00190a461488a9a872b0dd41ca4ef78b6a3bda585c1bb16151fb60bb87ec904f0cc44134ee38cc23b8a1d0c331074112a64e889c50952231a7f7c99f248227527eac29b239e336a66fc95d10f6098c4ea407d82fe061403e4c4d989a337a144c33512110a1e07780ed0045039614480e5050d22d645a826311913f1693b896c9f5b02044374f45808609441634f3b90ea273413589989e531dc447d47ff8c321ffa792c2971b6902d60ef80b49dab42146858d289cdb0b54366c6cd04a50a6e736829b1a0e0a746884e6d9a9e35be79d8d0499433284693429b85360a7c6b748158cb22052709c3a707d60e8a6f5cf290c363c92649c43f1925328669c829d1a51314e0708284893f12f424f4c259daa3d1414c8dea983f194c650412b8ad20d447ea812b06a60adc4124b31984a0cfa1f4cfad16620fa25f8ceef0b5e1fda5e8c61b0a262dca5cdc3a5225928667e28cb092bf3b0c60b8dc30dfa3aaa42fcea11382371242ac351050921263e9885f20491fbe4e08a188e6f314c14c8c1e8d3b011c3828e6d050313ac140869c8ce705347f7449f894e2962116c86110ba2154425885b0e6e127c33983350459031606282868f5b20b43f787ad07762f02416d0e1040e32223acc75908ad1df64248e1317362fc2146c5ed0c8909363be882d049a0a3248ac34f05da206410f42a385461fe2488cc070ee1237e46f8912849f0b5412748df9222215448a895f095a2f42194c32911de0cac46f4c7998f234ca820c21504122faa818ce5510312f1e1768bc6a04f1dc48e84de7991a33d47ec8cde9a8f351c14b8d968847379c21146c785da1b1a649c5d919254096818825497d308541048be898f32f6405d8c78907320e43da501b88ae113c06f905a9d373a3c74d84371f613f7e84e8bad166120ee281903510753e2e0158bca9643395459092549edb36ec750820f181d3d9e159877c9e673fec798c7a701b2036c6a149519a3e35846b58bd512a2344a73bc84305723cc2653cc831382329a72fc1df043d2b9e5738b769c8f463c82d80d9059138c60c0817b02bd2ff610f82f8964303b40778e76944f446c804845493b73a547188c431e66397c4a88f4691a30b5412945419b863b0c1078c1683fb07f42a041218c1204822a0c2a118ca07ec72341fd8542083c0fe8bfc84872c84468854104850fa660381eb144e012c1f440ab8f8211e44ed40a7814e02aa2fccb490a42072416c85f8999f321c4e08cce9e7327046444ed99dfa0efc6604e45817237cc7ee4ded854235ea522c011231117762ee8a4499273db42438e451bd901f603e858e943b287464943199e720c622efd12f0c0a177c8a04b7b80322dea6f6c5d920e137a676c8ded13823cca303cde90c0d3d2e7ef92129e7310cc21a8f388eef3f7452740bda1e61ddc05e46078c0e3d9c2148f8a86333d2c21b8f32817b0c6418b85dd01793c4e7b18cf5077e3dfa760c129092537ce6f987769c131e1c1fe4df3a1e63d92503ca071be51e3e63883bf1ac90c8e191878e943b0efc7044a079e26383c14a8f0693e73b0414448d991b2281c19689f2941b0dfc80487c4930b0efc1e58f82864f26b44c88327130928260ea817d02a60524421863093ef0534505463182a6052441542cf859e0b944bf42d7a08e31441e68bc085a318c424c42cd85a20b5c16f82cd14190b4616b8a0905a228724f7c8750102231a16bc96f13ee0b5c4f7407380a2062c0398022906f01cc41b4c4d81763132809c9210662250a1b0c67506c1403e81b84c8a0033a6c74c863d1d2938d60358e349fe308fc36e4c31877a30c276fcedf1779316e05d8c5a89c712c42714fdb82f61f2c0b04f279fb6331e66383c907963c9a663cccb078e331a790c8bd010221aa78ad14121e6338a41fc9e5107d3bfe7908f15078e3bfa7f7c0ed028601440114f219e363c9c1dd8f20893f12d424f4f178442073a672c45508be339278acf1707823c527f5c60d01153f6e78d8f17079a330a75bce1909952c0e8968b029be311dc4b741cf839e19ec0e783f9039e0fdc80f8df11d6e3f3c106890717e63c7e7df8e529d6f073c1fc8f1f07d6407c6f88f191d06401475b8e8a8adf103422e856e9e3f0fdc0e74ee5a29e241275bc3c7077a023c7438e85098640aa729ce531a4d38e61dd8eb69bef0384144467b87ee) (ReplayFast.packedGroup 6 0x56c0a782f3056a2b040a2818b002a3fe41d38051050e01d43df410984be01cc2e0828b018a04241b2868315822a6c8e7828505ea1ac415b82b5042216742d085a30bc61bec0b683428213056c19c8f4280e7097c145810907ee0fb40e58759089e031400a82f305920d140778145029e45ec6668353074e0c9c22f807324590b26062810905f2333412f828b07ee0fb40e5844f081a0b2485a8fd724590b2680d882e839710fc0ad833f1fae2cc2084c28b06ca1a0c1a780c504be0fb40848709211a2b2c021801f002a10fc0ad87971b46072c2984109818a0bd434183a70e120cbc15c810885170a2c245844f01d20db417c821f018a3334245844f05163d941f6901b1dc6450461487be85170db4245825f018a333414587a70066050c046831b00e22c446e7428b818a0db417c801504be0fb424582f3199a45ec164853103ea113c1fb84251b66103c20690670fa21b1c7ce828b162237a46678e9b01760b5a363c61307661efa164c44f2036086401c80b905920c9c7d2878b0d590db62458759089e097c06280150d8e0db42f0868321161f448c785308d8f1a0c8758709211a1db482d86c686db031417a868321d205e4197c32f211a0db2245c48b04be10fc1fb85af85e612667ee8db28917097c21f80c50d060d3c1f683f721d643a4666917b0996184c0bb848b09310a1606e868305da1c241b2908d050a16bc2cf833920b624521aecec5195e3a7a144c2891149097e22a84570f5a0fdc41d84cb04be161c06283ed05e60be41a9917b10920434318863b006a397a12fc45707ee20ec26580c508aa1eb41f682f305f245ec424810d04be168c83381df06ba09444238e3084bf0bcc1a984cb0936097c0aa8101195605045438cef0bda398212fc2cb0e763b8c12f484987da0c9a41dc45507ee10346d947ad8f5a115c341808f24b2422a3d6c0c50d060d3c1f687ad01a245ec7e9482d997e0bd23d6c6830ae60344655432fa2f631f41644327874e40d463e883b1345097e145832704be02ac69a8d390c36273a12fc1410f5a11e412f8956865b231c4e8832d13110c9e4d38991064e068212fc25f065d1eb64cb825f12a917be5f485ee8f270f1c1de8d848e6f314462583c51781064e89681928c77023c0a98a0a8c5b19ec6d94615852a349226ec21909b9177602190ab058d176e0ef906a890f121c43c450da15e41d226ecdcd0ff1121e89589d288031e4c4e740c5818a162a1f3cad9113d0c8e42a85da85ab47bc075428b90d2218c436887319f221d2075c965129225a45408960818b19ec5fd80eb07da170c2e283a7018a0a2c16a821f105e467c732821085ab47a48248a6d0a5245942c68fb708aa003c1d1845d1c662092145c42523d2412407583a707da171433d80c514da07d400a86630ad21434294821f105e0a2c227845701d215bc206845f02960bcc72f90e1150e1cdc64488971382233a145c0eb074e29b400a91e90ad21434294821f00a620bc331865f084a41241f6867b018a16c40fa80d705e637347ee810d1cbe10fc40e863105161fe42008d2a85172a1c58f824b068227044748a1c84df27bc79084ff10f5099e5218a47094a29020a5c08f006627da062c0eb0d060fb4137867b0b860e9c0a580c501ea2914845815715ca38ec87040c5a3d241241768be104ce087c5e38db1179218543fc91df16a203147d58ad9099212e463c42678a52412c2c6856b22a5052e1d3868307da47a482482ed069e16c40fa828b105e2f1c6d882d50296113c22e840d104a084431d8fab093e3b0c7638c1711d23a7a0a5c683069e099c0a5865f07cd0b561a7848708ae11547d5845d0bba0842137c3f717f603ac1d3804307ee1a0c1f691e920920bb41ab834f0b6207d41458bc7105e08f46d8826f1b5a1be439282d50c0a0c8c32f845d089e052c1f3c36f21d605dc5254323884a010c1a791e9104a0844133844f081a18ec7d5808f093e379c1918a0e84cf0d3c0a5843f04ce0dba16ac425144e2c7c12587b506810a2e8f490490a52439c2c684550ad20a2a0c6c8330925042633280b9059204240c642a392ee26dc4dc896716aa261a145c82508ba32ea075c2f9002a03ac824889d09ba2992116c3e71369052e8f4815b19260d0c2658fe70ad63f5c1d890330c7204ba075c58b045a19ec17a836706ca42dc1a7801507da170c1d38a6d01d62b2c145814b1f56051402883a3021a32fc0c587cb05a9052e536828b159642dc2bd83430eda184c07a83a315ca1094883889b02950a2e0ad8c930eda35ca075c3a70b860fb4116867b05ea0d9c1b290b7064215ec8f48a6d0c5a03ac3d6808f15b23eac14582a28f5b170c1f690b705ab23ec53683a70ee240bc84381ef1b620b52075ca6d23d20d9c1b290b7069e49642678b951f5601440758cbf074518b61a788af00a20e8c30b8ce5220e20941088fab0c7508b62c5834f0b8a170c2e883a721d205e487583ed208a0bd431680f50eda184c5728425216e023c2bd8a6d0746185c868881d093e23bc116462da1d6023c85b803f05ea0e9c2e183ed208a29b431684cf0f5a21246d8902f05aa237a3d6d045216e301c794462da16e0e9c875904519ca31f4813448799ca115c243845485470a8c4b889610c5a25aa151c2a306b512ae5dc8203192910061bc8d0085ab0b543d6882d1465)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x463c72380b90cbe199418d80d3011208cc31785f8848f0bcc1fc824101fa01040728b21043e091c29882f303ca0aec072861307f2090402083fb07de1a1c0448763081d091e3ec8498848301040728e5503c609040dc824701ca090401c8fb709f2086402081e30c26463c12c8237200e034c6fa82f284b30394120918f04ae0d0c70c83f90996406a120c04103c63954072821f03760904123c811084649220b4c2f3048e05a2120c21f0082078c72a80b1068a0d0c0d482ed06ce401c5e3824105f6062c26f87f7048e18e4671818707f2132c24f82590509114e65a83cb1d49108e04e828687e7084415d8a108083108c07e80e5006607d41fd80b1018e03247998183031619b404286ad01ee3bb417984250082210c822836f22de087c2c586570a3e095c6d283f30b39108e29a80e4817f266405f89cc865b13dc27d855c84931f8c26541d788760e32072ca2901c904a6818821e824725ac4b1855f12e101de15a80770315043e23c915c81cb039410f810f07f2048c1d2812901d212e2094c3f90659048e08780e5043e151c1fc812903522f1c56282ed06ce0bfc1d28dad0246394407481d72152115426e8c03171a26f2091c7f9008636cc5fd8e750421043e09482ed0352039410f80b1021e39545d890070196091c0c381231ece1a84120c36717e1061e1fc8dac8247048c3fc410f874e04a40d4810f06de195c82280c705da039410f80371b5a0dfc62984231b49043e09482ed0352039410f81f501620d9c12483f9021e2fc42d48dac821f0fe406383fb016200dc7d984af1a86210c120838d030e114c08784591b5a092c1a087f90f9e154c014919484930e9c072821f03c2031c09482ed035200dc7d98d4307f209240c989e4849306ec12487b31dda114c5274249806e3ecc17f84f504920c7a2d4c24b0ff22c7c015812289bb03240638043215217046a1845f09731f1422a894a88a7114c4d744af89ee14c49118818885b002c6e044238b82314c0c98843107d0bfe33082ff21510cbe3ea82f284b30cbc12c426192ba267c13089d4865b0dfc6d642318462008a0dbc5b504e104a6072821f1b9a039410f82f31cbe0fe409484dd1b5904a61fd84170e6e0d042da850a8247092c1a08301016e038c68740e5865a2b84321832d006a08640dc8123036e06a4176904506de195c32d80d31f863edc27c84fb23ca0394611812907e73c446d68313865608d64c48479131904a606381291c2e02440bf8071150a292c6e741b782461094321832d006a08640dc81f50162031c0648fc31f6e13e427d81b723ca480c03780d30cc2010c2fc8089024e201418d86ad1b4d06de27d8425016206dc2fc8089025302140948456836f13ec0db8089162234fc7138804836f02c44a8412995aa163c21141238c860cb410c823505da06a41b7865b01a6195c8228035037241dc7db84f909f647940728c2307e606dc7218123025210842f141b7984641140db8b37054506de4a58313036e35a21f9cb95099e350c0428bcc836f0fec0db842d1b2a02f46f985b51a8e236211ac643065a00d410c81f5018e41dc2d48fb709f213ec11a83f3200612e472190150246049c210842d1a1612ba25cc0891b9d12be05887590bf108d601a8fb709f613e425c8e431f42048c09481270842216411a87ad085a342c25744b981620244044806f13b61b2425c45a9865a190c10c83f9006a16a46a18fb709f641dc06480c70372133c26480850b1e1ab444789f3206e216411a8ed50f5b02c458889508c87190c19691dd08ae0cb4321904b09f613e48ee8035043206e43d6901117f51eb606480c7068a237419e80850b1e223c2169179202e26f43acc3fb0eb1190e196904b09f600d40ae926b068606a417680c713e602440378e1907f2132a196ca290659190632086431d991d0e762863f1d8d0f4e1fd83a5093e11a47a387431e910cb67e1878b0e7615cc1f783d2865334f4196847906510f4e1d98dd90761076e1ba804707a5012611f804903b518be66c83fb0c5d1e5e5dd800518551e2e1fc8bfa8edb41145fd47598086264c4da80d304c2254a39bc3fb0aa51bee10c904c8dd702e48b883a28d8f24441d346c397861cda2f7c5ef1ed91ac61598a6916a119ae6ca85b51b2512be74a8e8f07763a42256c97323ce25c2189c313095e12b446645e3885a0a8a28fd1e5164614144f9450b8a16367225dc51f1bf9014e0dd805300450c4e4e884bb118d01de03b83131946285a156c0e1055916762f1859d0cd62a3c5b0851b1e9919ae5fa8c4517fe311c29c87cc8b3b167479b45f9981a386c02285e39d1e30345b08e968b830c4c629421d843a3b222cecf35187638b43f68e5c8113022471742ad9bee0ab4191448d9a92343203cc48d00f115fe4c283c51ead122e14c85f8881f15fc375437986f2338467d83c719e90de61bc8f6907923e3a1bcc3cd07963d8a1b6c51323b50cfe820866a80ab0acc02a432f8a2e144c2888e14864f30ac5f7829918cd096612c828485933e5414c8f08856f3e1c70382991df50a2e3618c6484bf38047bc82991de50966519825f0a6e02dc6eb8daf1c1e096470142859c1a3e4414c8f0484bf3bc46ff82991ee903966fb8aad01c9072e0cc8197110d05b675183791b8d042649f8581128501ce14580c504be01cc2e08109068a) (ReplayFast.packedGroup 6 0x79e69c80451b3a2f7c10383bd1b16300c1c189c1078e365c21280450b8e1a0418d84c8808b34e40228bdf042a366a022c0451a220d7c5ef4045808a2b8463f404597be0fec0228d111a7202ec4298fc30b3901165ef8d9b008a0704013857b07f616c469c80bb0eb608fc42986d51b06088c37b81e704e209cc11e814114462a1c43d837f074209e419e86250c56126c471857710e5198628a82151bc22e121afcd9b038216c411f8d83074a0fec1af4189841e0622022cd19008a1984332c3a51af51986014820323961b4c3478539138211dc8e14045840614e4022802923961b443458d831c821bf22cecadf0b3a190e0898d5e8c8315ac242921f060e0074210882309f6171458746398d0203420bec1d502fa462c025804f15a918be7658eb11b9208fc60e45f9830205ec0b045e380660232161d0830585125e01180510b1e483c24b45dfa00219043a143e7878e38e2189cc29011e00cc046807105ee052c0e98ae102b2439c27d8fc307ce113c1899011201a195c401919d021a0bcc2e0c9f11dfd0c4e0ac8033011a01c417b814b15c2055c7e18db3021a0c5c6d68dcf06263c42274cad101f102ae27480aa869f056468d42f78b820d4c1a782f7039d170646d817d0b530754110458587f6161224ec3d52005107e0c9841e86c700dc92f4359893a12944a14317824e177c18b42c58082088a105cc5504163c72131c2070e09071e2908029053e082c0e341f796e611cc83141e786ae2f1c11e8c8a836f3a040f38ddd036e38a41318eeb1e1630b429c83630da61a3c3688fb90a4607dc8e6923d0f8d098e0db8e2903ce37740fb8f0b185a0e9428b85390052011477a87c7064a098c11f41b79d023c2c0db85b50b5106de0f382c506b23c340db80b106bf031421142c59e16079c6ee8c2d047e0b121acc1e71bba3c2c1ac8ef5047e30b21acc3a5036e02c40f38ddd1d023c2c10485171dd60d7c369868f077a2af477e8ef51fb20f2c1e38cc11e0e0f7c737902b063712143e241b783ce37747408f0b04120c6c775835f0daa1bdc1ac8c2d016e3bd4603823d04e206dc2d4c5b10b163c321acc1e71bba3a04785820906363bac1af86d30d1e3f645a282230082031478685b508ee156218dcc2d03ce377478580b7058b0e9477a428188b6011c382828100b908fe28b820f0fd63fca0f3c1e71f863bac11f8cc1006a2b8478683c7077a3c1c35d8efc847f01fc7e18eeb07963b6478685291635079e11f8ed31dba079c1b4836b20ca05dc0bc86590cae0c6c16282cf1a79079e76e823f1da6079c740804306b2258c6a6916524963c2c78685b5133645ec8858fa883cf3a0476e823f1da60d646a6916521ce3c2c78684f90b6a266c66681e7162108fe7e1823f168a42dc2cec041018908fe785823f1f863baa11fc59d168a08fc020904c847f3c3428d859d185a413410c8e291d0216d436e8c29047e395a2cecf0d000a33022aec4851759151e694892b1a0114f62c58683069e42dc1fd87710576209433e80c48a3f0f7c1d344e9893a11e489044e19bda358226ece2b0f2635d41e08d7080370bcc00d82f8897303f47708fa4892f11a423286590cbe125c41144af895e162a259c4bd09662742257c5290932108a250c089176512661fd846d8a4e031222ac4fb09ee2dec5a844238446073a1c7d00922f21ec2039c3fb00e50b860ac82e086531aa439c90a6831b0634465428d871e118a0c6cab7119606341fb88c8831b0a3445e83eb117e108c2cb818d0651108e1fb88c908460a361f588bf116e11dc4609261119a0a344624423919222f4135832987f221320c6c099032e0ba46a280ed86fa1c6435787411f82030a051c56b122d008619d81a90932032c803809d013e280405180df00421fd417a40a38352032c3f287108043008425084e1014603b423640a3884606a424c80cb0146037c72a809d08aa12840c6832109c20fec19444998a6a108e19d81a9069e126433680f708461fca24cc0fd0942138419d809d013e02843888a0101be126417a44a188aa4a3224cc7f523a1115619d83f907a6115417a4183818e060c6a1442381fa03b607682f4881f404471d90448677103c5148423069e00cc72a81a903c6137c80383f9007200cc07a82f5019600ec19d843f0d8e11567ee91d0867700ec0198011001e1efc08083b5220e140419d44239452103c1a780331caa06a40f184df0076004402080f5088a112c6c4440f81de103c20ac34f0bfe0102207c03301de401c17a876d06ce056c19c90a3197e293a076c0ed01de06a41a787110196060c0428b0887a710fc4854329920a240445284a1120509661678dac809314f402442579fba119c3f78b52848f130420687df09d2197c35a42419cfa30241078db48273064409c4237813e1fc2119c03709e90876370821c830f055c799416980ba41b45b94129881a127a072c19b033227e2020ca2907f201045fd40b9846e08cc2ba916c80830104072824101fa0fe405c81a906de032c72a8b210cae027405181290072095c7db905b09f2037c2b184151b1104a612080b903520dbc32b865901fa010459081e31caa0fe4065900705da0394094821f0a02140c0b485630c0a061c18b8329081e38942248f0307a502e61fc824101fa109402080e503ea02c417982470432095c72a8b210c26)) (q (ReplayFast.packedGroup 6 0x11c0c380cf213600b406682791b1e28940898d5b0222072622d85cb0da21a2c3a285090726100c68a83d508fa0acc59683b0805b426c0c3800d8202011c067802d036203e413c8d8f144a172c006845b00c2101c69087471fae1cac18d41bf887602ca0c3c52b088e46ec7df8bdb0202033c22380f920c2004c59480111f7e363c00285cf01aa03e422d8187081611f430083b6830f1d3436d81118b7234d2080c1111f7e0402088c0cf074a03e41e681110202061c01d85191ee6426c224852f11ca38047b8842b037e43bc81081f503f6082c12f84551c7906fe2e583cd1ee61b4436b87450f1a1f0c79e815b23e600142668408830f0e9462a4111874a3de2080c3a51afd033e02a8fc3191d019e472843b071a00440098fca80bf14743a686db0391015655480f9074a31ec01d8fbf19fa017c14c829f054232f46648cd7037e03740c985f500ce112422180cf0a0a0404209838f13d205fc0c08054820303740df8101076e005c078814f10120ad426c40cf81ba17d430282e7237e125408080f1029e0c2a033cfbf19fa0a6465e80dd007603da02fc3a519ce07747df8cfd0a3a019c02f80471789019e28e84250892110c67a8cf10c7a172c274879d0f421d1436d84070006072202fc3a519ce07741ba81c103622a9c1d49019178a13e427d80290226072466486d10dce1a2c7dc8393072e061c1ea84ef0a7632f47eb83b5193e017c03386890452033c04d8111169d077622c845b19e2110c83884fb203103e616c83bd078a0074670866507b6070463d844900763efc84d83a519fa13ec5e28ce70052044c66480f90da23ee40c38cbd0b9a112401d8bc5005203e436b878d1c760f4c66b8cf108561f0a0c3c0dd0c0a2d44154879103ba325a07cc51d1fd2072466b829902b647cc65e401d85b20ef400e80f91ed60d5433281871aee3cc4217418785b20ef400e866502b235da07cc2d9077a00746bb82d9077a007433283db0a3a0d540ac8f3111a610fc7af85cb084a070462780290bde071436b878d0f86061c79a409180de3fd200ec66521ae00745d48c6521ae079c22481591e6231a200ec3a50cca03e45ed83db0a3a199407c8d7f006e0b640148047003a1084212843b1b1e172c22d857f0da23fa46b5815d0ce50076014851d0ac2007469a820704c6071404886d70daa04d40ae870d0f1235ac1e782a10c7e09ac19b44218cca136c1ed851d01f235fc023811305b21584340813502ba35ac81e82a10c7e1b4436b86d50d161e34386878909d20cdc1e78d8f06ae41bc210845909860e5c1c9853b235a098c07285be8d0319941ed851d01f235fc0238673811e02c41318d3481f300dc07c466585b20f041ed83bd1ec60f1467a8037173e14743328fbf1f2231740c3880d207a0a8431f86d70f1a13a43eb8f888ccf00dc221838d09ee44240a5466585b20f046c943db85b20f141de83c107b63d8c67a91dd1c1915fe345874507260eac20143db85b20f141de83db19c20d3c6bb43db85b20ef41e2857f006e0f6c07cc44905ee056479880f887b7199416c410797da118c7ee899508ca041c32c865f00da01bc0bc83db0fed19961de83c50afe4774686457f9f76426c63d42d985b233ac1e68f7f0af615fc6c3844900763efc84d90771c763e142878e0518b23d0431f903d05421b5c3c684e912163df2274c42b13010b6616c8f57078e3dfc1a78d8685b3361c7e18e0509d2110c7be84491efe11347c28c59171200a40c38f411fd20b647f244e9806e41dc1c68e05074a143c2958c591ede011c33286671f0a3dfc31e84351b0e13a40ab8f41054227fa333cf6f008e19946c3815909d1199605882631d69198e5608a5682970bdc0a5464385ee20c2308c2f70ddd072e0cd81ca8beb198c54d435f9a2e07c61fd835e83d707c428181bb09ee1b340f5435386a6374a092c1bb0249159e1a98e7686a30d4441f412b8ace04aa2d2cbc70445167601986728347068c3d944118cce1042148c0c705210f6e6028e6c849b1ebc126411b8132046c1d581390d7a1ce43ab83db0ca61e8a2bbc18d0102214a1bfc2f31cbe0be2138c5271635011613c8d7b04e2367402283cb18fd01165ef82711b3a34e46cd85b506fe09e46bd851b008a2b7c2bb82150c860ef41e38d111b16365c2ce83850c221c8468c868f04322af44978d830a3e15cc3348c068b3b10941d087c48aef34e41388d9d04f235ec56f82070796270463f83bd084a1f142fb8d8b0743461c24285050202108490a80e686ff09e46bd802b17bd0d7e257917c86370f541c9427997be079e69c8d9b042a079c63f803704e2367428885b504f202c41d28d83157a08fc3bd8d110d16410c6c889351b2e0f0492f8d8a84f3366c1388d9d0b6a011443b8d9b04e236742da8511042a011456f83a507f2360c55e877b02261a2c6af9063008211c449f4271808a162a0f3cd9b03ce362c1e18d9704e202ec0138215016e1c74688845b126a36420f3cd9b03ce367402285a483cf17d4138404597be01146ce8d3903ce31fc6cd85f51b060f2c3324273808e098a0f3c2731b1601146ce81e7077a35ea0f3c0451b3a366c2888bdf1a7208541398d8b03ce34442d883a51b062af43bd868b208636441e089351b2d09ce0f38d11006a0fec92f41e783ce35ec5ef85b11b3608fc138c3a51b05) (ReplayFast.packedGroup 6 0x137e58b8f9f16c508ee26a84d104750fc626b84d309a226941f889c48477256491042298372162a071c0e30373135c26883f707da269a071c0e30b162eba071ca8d04760e945b780e307962ac2071c23b09be2e441d28b6f04522c040dc80e289bf08ec1de83a516dd08ee5c18a8d09ae135402383930d161dec5d5853704762caa114c229156213a426f422984522caa115c4d709aa08aa114c4e916de0ef45c88a8d0a3a081c1148b8307be40ac1e38ba5090a1e645ce44e9951a00a428e8bab041e13a436881c489d32eac26b868b170a0e945c144df87962dba114c03109ae13541038047038a47d41c940e396560f1c5d2803500e2137c04580b10192038c5c183df045201e428083e300a2163c1d140e38056038c5d544df82b2011213dc27b0c4e1ef220ec81312d9106e20e841a82c7049c19c816289b7140c60544d9898e17fa266cc07039912e67e182228957068c924449d92a6264c0d480a10956127225ac6710f7512ae23f8033019512762ff92710089125e6828045053234ea1d0c2b31ddd0bde17b83a083bb0bdc0ee410785ee041a247c2f7092d11fe17b8e22858b0bdc16242e185ee0b8223ec2f7106d060e17b818288630bdc25c404185ee0102217c2f717e101de17b807687e70bdc1f942ad85ee0ab2210c2f70c75104e17b859c88170bdc2b740e185ee03820aac2f702a9068e17b81a288130bdc7d1440785ee17421fac2f718ad049617b812487c70bdc6a143db85ee210a028c2f700a10f4e17b853e879f0bdc41543b785ee20921aac2f7091d0c7617b881e853f0bdc306428185ee176212fc2f709bd039e17b80e6843b0bdc3f9421185ee19b2102c2f70421062e17b818a840743442068b46832b3a5474783c71d3104f625a819521b6408c09e4201853e01120ffcd011a5a34d45e78355031103b60ce826b0b2e026407688e0837b197c319403f871200fa0a5c4af0b19017e59e8bda801b003407c8ec90402003407c8ec91d6a07340fa820d1a6a46dc0de8541063a0f0c6588a5302960ae454240558b8a162a006cdc503fe3a8460c802904063b241d28ead1a6a3efc41a80551d86019c7378ebd001a10ac73e829900be2c1202ac1ff1d4200ec1018ec91b8a0f3492f8054840707fc1388ea083ff07fc76483830403031410641ff87960f1c6588ec31cde34d2016cd35005a01120f7c2f71415079621b8044839b1dc40e681e503de07d485b83cb043907be0e6877103ea07bc10a81ff1f9e38da0f7c1cd0ee207d40f782011f9e2fda0f7c77103ea3f3c62741e583ca07343b881f503de08048268bb483df07943b881f5209a2f120f2c1cd0ee207d48269058839b1dc40fa81e5039a413465841cd83ca07340fa87711f9e414c85b83cb1d9107960e681f50ee2080c0f2904d192907960e681f50ee23f3c8298203079642dc71041cd83ea1dc460c8fcf181e073401a84ab03ca0f2c60d41e58ee207d485b41cd83ea07343b841d796a63f748414149852a3fb2024cd6b03ae341c5ea802914b2472c369868f0da21a2c0eb8d0717aa29640248d6d0a3a05246b083a503ee358a0ebc1491f8635820a4c14917a905f630d80448293081468380491ada146c0eb8d291ad60f2c2da8c71078e0ef46148d691aca347c0a48ff11a2605f410c81ee82933c5c17b80fd0092075c1028d071ada0f2c63883c71ad20ef46b2803500e237446a7808b0292054c614817d03de097c14081e50d5a2c2c1f18630850334a40248d6d1ad6075c1e38d69079631c40be83bd1aca16d45a981f31ac6140424e866084bf077c4f841efa05a13dc27c825f03dd0816694820705ee01246b6879913820f2c1e383bd1ace10946388d69074235920ebcd29009235b41fd83f90aa616d46b5406980520a02024c3b700920e5c6a78d611a5201a4364820480d30edc02483972366108a024c2f71a5203f42938037074a0fd48828bd506be35ac6b18b1d1aca085468f81b500d215940248d1303ae0f3c2208d6708fe041c22d89bb1f7a19f21e7cbd5008a186c37e8d070df6044c6a741d78a6e00dc86b81d7008a359c28985cb1516410a102c3cf040a2b8468343cf95c20a6a1dbcc7117aa009c69480bb076e35943c783c3074a35a46b18d6b016e0854683871d126a35021dbc56b04e22f546948d6b042a31c405d8d61072e0f246a78d69140601141db861d1a0e14a42c483fb10f10ede17b8d6113821e3c21284310c82359a1cbca2901890e562578588871f3eb40c6438b943e160450d437585ee00dc7f543558a3a145c76443378b464a1a10bc61d042e2dca18dc0430e110c2e05d808285b302ec76442798406210212fd09d200508a61ef9002841700d48b04169808e05a20f3c5610729077615c8d9e83930cd40c641879a6a061c6808bcf0a2e0e940c48d2c830f2f3c01e8e69008a24d469883a51a5a34d429b90430c36144c345877b0afa155a088c1bf1a5500b60168d2b022214a469b8187037f0f2c63541878c3634ac82681f5179e45344744111805a17942578530805b14ac022861b0a5e34041d28d2d0dfa2f3a006c0f9037e061c088802d019a03740064111837e363c01d81c8805b00b40c3838b0222072413c4111805a040406780f9071604440e4c44922010446215851d008e044c6ad81c921de07d40fd84551a2900b607c81bf0202))) (q (q (ReplayFast.packedGroup 6 0x28c0c181b9005e2e645a18ba701aa10a483e81e684ff06e40c180e309aa13447d391c1047609fc84b91c72202004418383df07d62d3451f83cb08522e62183c3b509f246ea13fc0e31f4e470411d9101002209fc20f8ae505c306e40c183cb07922e8a13fc4d309aa13448bc827f07be0fac170423b81c6135c26984d509a2112c22291791fba08ea170cb4d149109fe26b84d309aa3f74518427d804e0c2a101c657040506e60dc8ac90372038c1d2827d084a110453380e30a56134c26a8acd15b62b4c27385c90bf909f61d2907714ce2b3456d8ab50a2e062211dca4907d628c210ec3af071906e610e818303720e9453985051fe62bb4114c1d301c506e607183a50da21ca41148b6307be08ec3a286e723262c5c170827d170206e213ec0e305f64704599827f04fa27d41dc8b6485c30e94368872904522d8c5b38395079a2db211dc4d712c908ae7df8b5e83732db4051c1b90145087610e83a68453038c7cf83c5162e40fc5b6421d9f7e038a108ce7304562a0a0c1c0e31522060c7df8a9c8307084454880e303062c940e98a928423087455282111546060c07184d309aa1c7c3a284030b920f1c8248aae843b2a448d080e28423038c54884450bfd060e54880e3084a10cc2148aa5154617547ac8aa1077a060a06ac5cf01aa27d20f3c5150709060e2fd8aae81c713bc0f38a9103ce13bc07184351545038e0c1844309de079c1088a9301c6298a108d0770305038e27781e71556083c27781e703062aac0718229155e14641d2861b153e2dcc7e6822a83cf060c11480e309ae00dc108821d084a41dc1c683a50a1e3ffc5338adb0872186c56e8ad3156a2b3417b81b10052083c08f8537008e2b3c2f481e6843b08440c180e3074a0c1a10bc3a5159908460c18211084a110c11d821d14f5084610b80c9018e08440c1803701e60e3459d82e107de0fe427c8085028622cc1da848e847712fc10b818301c6135c2688f9b0e9e1a2c3a28f550476110c29844bf842e02c40c1822901c62e9c5938519074a2df41398afb20ee109422184e8842f085c21ac0e3086a10e61ff842b09d110d61d28182843b038c0c18a8308563cac1d28a76842f060c10b868b074a08747e48a82843b060c10b868b0476110c01b838d09f641c45cd83a5062608a4071822b16fe2df406f84d509a239cc578861b043a1b643aa847b086a0a064ba8b788477060c26a8a7b172e418c1d28b74842f0c4c11480e30da2085c53d8b9915ea40f45658b5a842f1dec3688183006e08a4071844301be0e341d2850f09f641c45cd8281042e08745d38b7f0c36083c5b94217830600dc221838d0a1e0e9418980e304762bc430d821704f22dcc5758ae303ea199a140ca8314ee3cac21a897514fd087681e91e316ba18143b78b2e8307038c14081831fc214040c1c183050208a410e856f087212fc1e384df07762e3a26fc03324bd12fe140821d0ade060c21c803304522e8c1de925f170d10e6140821d045210c656b83c715b908760c1828109de08a407184d309a22a745b68b670c7a08743af8f93097d08762778a9d01c608a45b6828116ce0f045b1863d0306134c268821d097e04d47358430843b038c1148b6d05022d9c1e08b6309de2a7410e81830ec21b6c21883131cd6055c21c443181c61a2c1148b6d05022d9c1e08b630c7a087426b822b16be0f7c22b8a2e843b29cc0718437050229fc0c1821d0452038c1e38add06262bf4018857c84772b6c1898afa843b0a042b741838502060c539822909bd060e14084ef0452038c26a823b153a2db45b38ac90192031c31e8033042208747fc81830862270a21ccb5715d908ee21c80e3086e00ac071823b078e2e8221cc02b0452038c5d184390afb08ec5d3456f89de08a455783c7154914c61fc83ef1459137e53f83c715110d3e038806f09bd0a061408531069e2b222b0cadd0a7f0ef4567453185020d3c298853b8056299a298c0e3086e08ec56d4307959a3cac56d428189de2a7454884ef05022a4c27780e3006210dc11d8aaa850313bc1408aa309de038c3a88aaa850313bc21f8509050214c4550428189de2a6421f84d309a212142ae80b31eb20c1c54a80bd152e0a0417e84e5142914c62778229077a2aba284c0df14e9140e26b84d11166103451644e989ae1354281872d0a1213a45be450989aa134430d8e7308f63cfc5ba450389aa134434987531eaa11ec30d8b9689df13bc11480e30a062db41d28b7f174e2a2473985130c361a2c3bd8b7303ea083c7e78afc8a0713bc07184d709aa140c2828b6916fa2a0c02383930e5a1a4c1e28b8b15b61424212842b086a40645cb88e5174114267aa8b9700ce0f345d04505874a2da2281c4ef01c6140c1d28505085610d45648b6516ce14241e28b628a130f7c7fe8fd11eb1141628183a501c613bc30d84d709a61354268847b0e9e1d141e28f5516c62d941ef83cd16ce12144d2450381c613bc30d84d509a2140c5af850508f61d3c3a283c51eaa2dc45ba8067079a2de2282c0e3085610d45ba8b7900ce0f145b845038c36146426a84d11ce614dc396868b0ea61dec23d83c50aae10ac21a81f5074e3f3c281820f14f61f64533450395e62bdc0338af489df038c01784ef04520f2c5d34501886e038a1cac56b03720e52277c437047513a61c980471505) (ReplayFast.packedGroup 6 0x242401789070cee091c82283210d0a16c44298197201a063480884c11dca00240818900805f024c01783f71209024e0178903252a00be1238043012600bc4e980c1067225b44ea818d01e60d9c09d89c708e6402c34a89be81e7091c01788f48183091c82a802f805e0bd40e7402f848e1a0c01780430b8e14f410640938126063406082470086392c17a853d0e1103061238093031a274c945809593a61a1435f409384f602541fb823507da36cc5fd809308f221e4040813d13ad024e08c8349031e04d44f78875134e016c04c80c10d521aac079809301fe25ec09c91070951025613d887700b621dc6d5824700860254129825520d2154c80f90450b4e0fa44d4809904fd025612380950aa609fe4c58119208a0c8443b819101020304355809311fe45fa13dc3fb061d091e17c81ce84770a84792405f93fa017a115cfe30746150c16142298596392c669421785d60ba449241f18e663a8a0f6c1f1215107ae0f581cc832b12c449c41379f5e34aa068d1ed074a085c1fb83ed03da0fec2c380c501a21cfc63e870917f903461fd858704520be427e82f303f6087c0868a0901a204dc0938f9d02a20f3a09bc33d162204dc0ca40d1999a03442e3839d11c648b4588819484531a0c5fc8fab0b4a20b20f6c3a507f6085c062858703da0fb4614803523661bec7db808d00e613dc03583a304520bcc18d802c845304342048e44842f07b41f683a507f63c5c8418217002201ac03791ed213e075c5a9845f1fc6108420484232332115c6f9421787f602348ad81ce83db0fb41fd8033042e3c5c046908307f60c4c035806f213e088c0f6421787ee0e9410b8157045208ac522844521d616ba115c03307f60232114c03307f601cc522808c842f0fec3d3421180522f5a0dec3fb002a0cf40de922c840702248a08b1083f737345fe41d185ae2f620dcc3fb002a1b120c1c2fd130d05be60088c28003000413d410b80021dd2079c0010d31039e000877281c734a430a8d0081ab0f4c1d340a7940214ca045c46d22f901361ed821e805f42dc068402b87de400a004c0810319000e2148e92800300040018009042e2b22004c009005e05340264009800600bc03f80e309a605bc015807100da01bc3098159010a00242498fbf069e2d8c58b87350dda0fc443989cb138e0b4c3d5402b8056013668d802e805700ac01780e302ae03f420985fe8057000411580e28013038c2ea844520e20004017829f08be08aa001c02f01c6000c0048033088a013404580a7005e00cc07184450baa41c4015801501be27b401140a7805e038c22285d520e20004038829f08be25d45bc83bb16e1022e0d39092809b00bc071844501be0134045814d18d1013601780e3088a1754838802b002a037c4868033000201ac05380230a0601342198280811700bc07184450baa41c4015803301aa01b40a1808a81ab00bc07184450baa41c400084d10316117c4ba8b79086626ca015c0df0066424c0798143029a3bb4388810b031500260018001005e038c56680090192031c07383f9005610940c18abb0f06122422f83e280570fbc2818a388013000c07180090cf62b74015849b087a0352015c0090cf610c2004ca670706002456e80c5005500260008acd1472000c00488b30a06103421980d5877a07ea004c001159a0f7c29f400380062b6c0018a6715a610a4004802b82262b1a004c0e309a613543da871f1f721d1420280d5019a2b0c38d82a90566091a001c02b000600bc01980e309ae134c26a8b970852463459284510e3e1ca43a284050806035400480cd09e62cfc7fc8ffb075a47047a58637171500ae001822915f5000e01780e309a613540018a7b085208a45358b250e3e1d1420280d5019a074453840038a2a038c0158003070a1c7c3a281b903a600bc07184d309aa2bd420280d5019a2ba40e8c89f238208ec38d41b98a2a00ac1c28e670e4d000e01780e3085209fa000c0e309aa000400182110d161c7c0dc8a7b172e1ed42ad8ad303ea083c0e88af48373080c17080e30baa0c1c2fd81b900050c1e001853b04221a2c38f8adb0a2a060c1c242e1800614ec108868b0e3e10941c2851515b5080e0718203005d09fe219918d1725000e00180e300022d940178ac9040700cc4ec41fb805e2b3c17b8ad6837300bc17b89750ac1001e01481fb0389000e071852b000200bc7df8f9908822b4a000c001005e038c0038425084e000c7df918d16cd001e00387470e560842003c00109ae134c26a80d5080a100c00380cd09e217241cc87310e5a1a6c3a980e309aa134423d81b904062b0c56d862114ce2b1c38d8b510552091e5bb8ab88407038c2268b331f4e08ec8e041b9805e227c001c02f01c647c4564400189ae134c26a84290002101420180030371000626b84d50e8e1a4c395872307220e4c27580008373001c2768d030725060e2198ad6805f00bc0dc818304060f2c1ca8adc840700bc0dc8183077e2b3a017c1b90306038c26b84d1005e091c17083bf079609fc5c791c70a4a2ce4267815b201e2d641018a1320a20bf458c42e1805e0b840714203805e0fb410142e1889609fe0dc8183077e0f245c34247805e0fdc101c1b903060efc1e5858b171d00be017839505c1079e12386590405028e231881508c900be13f80e3212e038c0dc81830796)) (q (ReplayFast.packedGroup 6 0x3261ab910705e5022e01f89cf00020b2c0218709133a275c27f804313ae1c24037c99d066225ba02cc02f0002021c0218bfb1b66016418d8499018a41441c483a51d12234202cc2f303be3f74833884704a100fe01f82f308f227444b58999228e1c5437f805904ea0a9202cd0671b6500fe23c80010d0600bc18d82ed010e25ac8f480c51e2212bc0a58a6d20a20e941bd84011cf6191c0c98282800300bc05282ed0596021c5fd8f110aa603240008879139e25bc01f805784ca063201fc02f010e21e40cf896f05da25fc02180a9034a015c02c898d04ee01bc03d803f14a60314258866a807f30140b0880102ce00fc10c81d880f73014008921b100101be02180a9010e30143e58287225e094c03781b7011601ec7df87be80b3301419c822f050e049202bc4c513922c5431584e28003000423c897a80033c442a98671084a021c11e834b0c1211e4403880b12d621d420080ff00ae1cf402c87010f4a188c2a6854b0b6a16cc6d984730216000431286290c561b2c4e2874b081a485c201858b13de023c6794059810e21d411e802f03ea45640ea906b134e11cc0d9920480af03fc0cb8609005e07d435c86ff0e061ea416d91590c4609d429c854d160e063419a8115054e016402b832481933c4404380c910f2273c4bf896f033e03840698db312de273c04388790b162c5425882651f1e06341fe84c507363f7a069c7690e061ae42f385f101fe021c43c819f1036205c338823d005e07d42da85b301a6194430585570ef63ee425890b9052e04548e682aa81c320844e740d386961da43b2870301ce0ac43149098819317b46d640a5810e1b7c34380870192021c017804305e617740ef90670c2e029412882050aea058a064cf3b02de11bc438826b137d02865f789c118a1021e01780c907f206a402180d303c242a40508767180a401c148921b03da021c77681a31b5a038411c82cf09f222747db8041092d07b60648043005e034c1fc900721520a4411e80b103ea0d5c13686f50da61be439281ed041608cc27a8025005e07d43b58bb7038a0e1468440c9805e010c3b382f3008600bc3b380d307f20fec34389f103c242a40f68c0507de3f5c17b817901920894111852f074a00f46d98e890462104217bc043215200bc3b380d313e207840508ac50c2200aa0d1c1a903460d4458342e18382088a16bc00b19510b4e82691b300810b0e2569270858300bc74b42af8cd2466a14ecae70f6905ce0b987b90fc109fe14e8044829f03441d34145828a053c0c540a381460e9433d827f055e111421e84dc855f09fc05183a50cf60fe415784c70896023c39d401d803a3662157cfdd20220bcc33d80a3074a09fc7ee90110b8109fe0f383eb04fd0a6e0188f8a8503049c588427f913a0ec2051c27f0502028a13fd12d03ce0fac33d8441087a404413f4281888e0e9a13fc9f105e63c9c8158efe83cf13040f3427b810a1ab42044269853e1f54542419586b2065449e425d81f23e3a11ac205061a0c72116c933128612dc496421d854201120f4c29b094225ba0dad08308ba075a08cd01105e503060c08fda80a7132c6668f028057349c01580531aa2126c5e980c11a0a41dc6ad844713c20e9410a80450d2e354a060cbd300a603046a84053823231bc0298d5d077e355409ec56b0295046608c81b48273088c017411980a62b846ae4053827a0f2c637822300a601c409c405382720f2c63780351b9607d465c8bd31ab60464390868f1a4e08842da87071aa60f7c42280532056163c4748419207646640224163862a08e2015cd27036a058c0158c6f17a60e9483b8d5b004e02ec6a98215008e1c7402e845b0d46355c3c2844117a201120b1c02b18de058c6ac41b5844604f20b1c3c91aa1030606085171ab500ae6ac802b1aa2058c0158d511ab2162c1f68a6f077635520b1c3c71ab900ae0158d551ab635641d28bd31aa6058c02281b520c6116431683c11ab906d61d28d5317a6356c345877b17a2085469341639ab200ac6aa8163006e14ac82e844109223b04249863502ee05fc1e083750b0a35720b1cbd306ee356c01b83c11aba44141af8d1d1a4e06d42b2821502c61cc436d8ff315c234120b1c3a51aa614dc5e9904320c6355c22c8441206a011469d85130c361e02015cd5b074a01c46a9802b232e0ecc6ae83d517a62e143458162805701c401b808d00560e946ad803707f60fbc1fc8d2714de400c6ae84f90b6a087432a402b8a0e00ac00a41638ef61c1c693413d805e349a09cc3bd1aa9046628d8119070904960d281628233109408c8d5107960ef41e38c6f1aaa356417b8ed0823341dc682851d17a603061d28d530312356a049c0f5008901de2f98044805f00bc2d88093111a073c12381a9012600bc02180c1023242a405080d3200e0bd4054904d00de01dc321807f03d204940c6835b0272273c4b5854f091904e623c896f0582275a060c043048e030408cc09306b600bc049825d01e7255c23c895a8183034c85480a10b4e0bd2049c3f9018200bc04982690b62203c43d85ed19d90306017809304ba16c41238357018203cc24e822c81e700bc0498269048e4114190868507f2404480684c110f6063443983eb216221b2060c4250bfe011420782468127091c82289071212024c47e85eb0bfe0abc022409387f2) (ReplayFast.packedGroup 6 0x4c02a813f1e2d030e1fd8087082d02ae06e8a0108fa093a04bc9f1203e096203ec25b147501e60e588930eba05bc05587fd022e030a027c3fd00f20f8a025c04b03d64142025d1e902ee162c1fd817503a20e5c2938e7b0372012c2c385c507e6087a025c12b23d229b4824858b072e149c0dc83fb1cf6163413881d102ee05d42d882cb0af617141db821f05762d4c1f9800f0032013c025838d16a20fdc1f6807d034243ac7d586190a8a3c440a28155242e06cc04b80ea83670c042008341049608fc25880bb191906861fd81bd11c622ec5438b11036630940d0407d843e0aec1fd80150c3201f43ec87f91b5907467e1839682ef0e5c7e1817509fa162c0ba83f71f86149c2d1812b0b620bb4341840720a229b48f4858d074a094c53c83b7007e061430c862f08ca1f642fc843b058504ae2c5817503a20fdc34182ed072e3f0c1fd808f0a4e0e948f4867d20a229b48d283b70c32064c09583431c32127c26585451b5a0024610412b82ea07441cb83a523d2162c53682ed0d0619f41db8619032615a48d2852720a2170c1f683f704e23f0c874812b02ee05ec0c68f0304a612cc2658a0705a907461cb8fc30b160fec04785b105960e9433d8089068a07446438cd1177e08fc66b41eb8a4e0e5a0bac58b02ea00bc2e290b70b620e5c1d281eb02123b0c6e18c17047e3aaa0f5c1cd05ea0aec1db814a82eb0e5c017817483cf0cfc2a041dd88ae1e2a0ecc1c92006007a0e8c00904dd02fe00080be81270b0c04941139e4e044c0e841c98e920f9c0f8419d851223ca0ccc02f179d000e0018e8e832b2fcc58a41918b6a02d2067c51d13f502660678cfa812b02540ca89be812b154c04c8095032102660c880b5133606640ce89d305d22bfc38c870f0e8227540f389c70c56403432c83eb07f226a443b83ab0132129424083d907fe0a320cec347136906464e9896d0aa627540c68477027626d40f389c6816b06544df802f032202d4176899b12da274c4ea9147066217b4389879f08ee26d488389c7094a19220cac47313a502d66ed89cd203e06544e98191005e02d4149419587f20b1a0c8c19505e606420cac1951bb640444e6419593aa25f46ed89cd032a06744cd904513a60ce44b68b55131506764ea8ddb139a065426189c70c56131c4da849b12da17cc674419593aa06346ed89cd13a625b423b813b136a13044e3419192fa25b44e98ddb139a407c4cd89d5066200bc2d481f8829b239c4764143936a16044dc40e7832202040734109839204241168143029a12dc43083f7128e2494483821703b105360a18109045a072448d885712620fdc49780ed07d6249a0a1c10911fe08b2084c49b021240440a689088213050c0ee8195021218940f5410983ba242425885d31226050c0e481950212248442e819d0b5a2504359857b199a07ae90b91d08213248433a885d033a1fa43f38109127e09ac48985d30b361e6c38b86530b2616543ca882706c216ec2f385f10cb9077648484a5039207740f5891f03ce241c239891c83d73c6448381eb03da216c0f387fa83db06642c0890701da09ac1be8653104e0fac48741eb9276079c49b41dd9dae050a0ecc0ed07d624a20e4c3f903924a544a141c987f205362588902828711ac1fc846b0936050c80888a9029a0b74453414d90960fdc45880ed07d622aa0a1c46b093612f443080812022491c492886107d624a46d083f7128d04360fa81ea81ff297410a820917dd0366020802105f101360a6814301fe013418981c901b204343ea81df053e0fac2b3410d821a0bca06cc14d028607241ed815701fa07640198287021a03620ecc10d01fe05340268313065e0a7a086c0ff039201340ab8159029a404487582ed06de196c086921b16a6042a06cc0d905e507260268313043e03fa086c04d0bc503664858776809b03fc0ab80fd02860534019808505a60f8c06c804d004503fe0ab80fd028600cc07f810d1c7e0f8a086c5e301ff03fc0a6829f00d6005c01982f506a604340e691d081ff056407f41b3933e21ac4c18ee919ed068e01181e10fa5067e7e1814e831f08ec767418782fe07720bad1b7030d059e13f8d6e806300c41084163887e14220b0c25708c9046e253811a825715b4095413f86460afc11a4139801221e2092ccfb019e0de208ac4b10e5d042e71a83fc81ff404417c40e78b0212d2070c4531d99031612a82b903150096062802f007200ec111821f004a021c020844507de075c1d34025804a00e4017822306fe034e0a082c708f204fa052c0a5058d03160628025005e00e406984fd0281034e23b80c5004a00bc01c84fd07010316062802f0bfe0102064c2dd133d009601280c5807204e2012c03b06760094062831a804b00bc176833b03ea010c01c803b0066009400880c900021a1482286630642034c2c58e3b2342056c21284c1031a15446778945138205d41788299091619bc4b48865083a063c48c40d38192404400040c986763f1406490452022121c01d80330022162c71d91a10982337c2f68f5b19dd032619d80bf890e1b942a9408b879636ea037c5a30b3e1684780867880b3274c36f899d010e263a02bc3fb010e02fa01fc08b1b66016401f80870002275c02b806f21d607244b740578af6273c43c819f22a225bc4e48475136e03244ce90eb00ad)))) (q (q (q (ReplayFast.packedGroup 6 0x7ba0eec0151329074601088928397008452941bd804228d20ddc0211a2d06e601082c6836b00543e541b380422b620d4c0211a45068600a8302833b008492c408d80420232057c021015d008e00a802283370084437417f804221ea0bbc02110e905d6010887882db00844334161804221a20acc02110c5052e0108880827b008443e4127804221b2091c0211115045e0108888822b008444841138042220a084c021110903fe010887281fb008445140e58042214206fc02111410366010887e81ab008442740cf80420ff2065c021113100560108014818f128c133408f890e17b466f400380063ec2043c0c7012214440478c3b010e2efc60685b501962f9c104875b0da61a3c1d28abd1879032e0478c3b010e2efc04883cd20ee310c1d284470876032a047c0c7010e0f2c5df4087810e310c010808f02b20122043c039188e024460680cf17ce082401083c1021230fc11180870091033e063809b187e02441de83c11876310c49a83a521ae032e6208c3d00163122064c02124bd031e01c8c46818717847ac40b190723c5a053c01322f502860938eb2813f0084047409d9e5e06447964091813e3c3c0258f4d01220274622809100fe027c787804b1e9a01247df8f4f0a320f340808f47008e112483b8def1d2e02ec13140918042335c05083630122335a050c09f1e1e012c07c8f4c813f012404f80391e9a00841898cd701420f347a340a180420c4c66b83cb22863cd204fc6c1058102761e58f3481233cd40108091078e3d1c07c80711f02012204dc021006a497a048c0391e9902260f289c080cb14ac8fc40398b16004e02581cf01120e9c1f680130096420c78b40138736012c33d801307f647a404885fb00ca023c267814d0072026c5b581e8813747a41fd804b238a2dac04e83330486026c3038fd70179027618c838f19a9026e19982430a1a181a01cc67b029a133c1fd808f23d2004c00a852920ee16342b5809b0bee181c01c80de81370fec025838f19aa2dac1994065812247a41cd809d0a5241dc8288e7b0372019404d409d8096108a048c09100cb012c2578065039d02468f4839b095e414473d81b901220e9404dc04b00263c5c0a785c51c62081484f81b4812312bc048867b09960e941824091873e012c1fd8015081a12bc828858d0ad60b440bf818102c23c5a044c04b0971004e0258013011231dc11040898096073a009c04b039e171400983b7009641fa009c04b0b8a170c32f86170c1e1174230814b0ada088c110816102f64074009922c810f01c409e40578a42033a027c2b51f6901060268d1a807b0a040444021804228a41fd8041007a030c20e8e8b00420fe401e80e501860fec04a896312d625c478c87dd044e16442cc8767129100f6010803d07f20fec027811700ae02d404383110962066c47b83ef129e26442cc809b23ee4862042c5810191013e0108cd3008228a474583fb012a0104010803d07f245740588e8280830b2c01083f907f602540bb804102463c4402789cf0abe2672027c5b7104e0cc460f404180420fe41fd805908f2015a010ca29007a0fec0d4804f0042021404e80910082105444e842501420b4c06585630d8502461fc8dad20720c84514809d004230dc631803d18a214541b98091010e0fec05a804f07f20b944e7895b102e275c0cd8115104218a4313876507de197439c89ab0a6e326204ec09107f602d41fc85811e2102461fc8a29004205d460d4085805e3b9460d40218352008404e80c7007a021494290391e2e108c32b91b3006a3ecc0c583db013e31cc04881dc813f412c27b8035037607cc3ed827b057a0c7a042c021007a0e9c053809f018e0fbc01e83a7010a0d9c17f80d5010e03643c54085980a06a40a38051010903660d4809d145200f41fc823706860e8c672889d03b210f412440a7807a0e9c1f7802105a606a404e80c7009e28a41fc80fd06de068432d809f010e02a40248085033a26bc02082ed0e3605d4071816c810b02148b784ab2105027e0d48021013a0684169804f145200f41fd85a505ea00bc6038ee505523a8c764829d1c41027629a8d1b009a0da2010c04f035200f40659007013a027c07f83a7014e008406c81d30b49029e9428f17084619645a98039014d03fe0d480cb013a078c72a825f200e28a401e80ff0e760ed41d9889d03663c5c089848503ad06ce0d480cb013a078c72a825f0766013c01e83f9008215cc47d41a1884a013c51483fb082a00bc083cee51a6d03fe01e83a6809f03fc0e681a103ea0bd415c83ef145200f41fc83fb005e413453e85ef077a041c1e3804f03cd041e08380f8834307340fa820d209a401c38540ff839a07d401e90070efd02c62c083c70f82267a01ec0ff01620b14297803d1f6e0b1207fcfcf02ee02c41d28a2907f2068407f82f52469068689680ff23a105de1fc817587f6043e0878b1482d3295452841079b7e083c60940b187f23f0c058802f043e2fec0dd852b074a0fe41c48441020e36ca058cfc31f7e0e945148d3707f20fec058915d1a6a11e42888d01179e34b4014820f02d1041e232810703c504a6094814c81ff03fc8b4415581f20f42098c339062d037e06f813120dd04fe1118906827b0134860412b8186363208bc3fb010e0982075ce59193a0f2c72d40559e4e04f46624013a1fa) (ReplayFast.packedGroup 6 0x4c1f680271fae3e5c10c900500220fb40138fd71f2e077c0584027802e017200ec01101aa13f200bc4b91f86004472f80d505e5004600e80130b6204a4008801718360e947578fc3047e371a00bc017002204a400e80270a6e3f1c00e8537074a0f147534027803a144400b8011025207d42d88555074a1dec345802703ea14442aa87850db6317c7e183c51b7d009e5dc8ca9208632b43ec8c6a802f005c7e18010802f00441d283ed043e0fdc0538bfb1b662e6c8a582ae802304a403083ed00ae0fdc00983a70022087c03481d68023015c094806107da0fdc00980110cf20ed4085889d00e6007c17980270eed004602b812900c20fb47eb83f70026004400b8fb709ee13e449183b100c63f74034c027003d018e008806100ae04a40838fb709f614b40978073148a3d841514061825201760098caa80af015c111812907ee004c02e83a70a5e01845f980690452018a034ce8b194a0f14742406391d6020c705406180ba0e9c0948f1e80bb015c0948013074a32aa02bc05707ee0fb41d48223044204a400e801300ba14bc5cd80631d160184652406383aa1d74310824500f9017602b822107ee017202bc22300c6015c1f682210252041c5a982af074e14bc0348083a136394a034ce5308861254096905a80c7088c094801304523a2c65283cb1d0614bc030c3cd1d0e426c693405d81be0e9a02bc12907ee004c83b84cf029a0d72023c16f14be0742013c3ed090a0ee403984c8803b009c05980d10039009e009802719f6049407c83ed1fae035c02b8c7b02b602448758202804f0fb400980271fae03e402e402780ae02cc0fa85b1004e0f2c02383a5189e398c0308c5f010637e2030c061074a313c09a86d90d4e09f475040478026009c1fb83cb079a07d4034806306f23f0c62e8e0d008e02ec761408384323a8462d8e3680d304047a94063804e03e41d3806707ee36cc0538462804f004c0138e7080bb055409b83f71b3211245fd402783ea004c1fb802706f20e947e18c631eee384416c804782ee11c434e402780ae0fdc0308135016607d4009806302ee318c01380830d4a1a7c02e804708ea3ddc6cc819b074a112c039406380260b646314057820a07d400980f903863e0c0aa8cfb1f860e940318009004e38447bb81b103b6033402387050d3a01a402b84590de23e32082c3f707da3f5c08280d503da427c70f8181068a437c1218090820b0fb40c683a907ee04ec04081e502b2049c0828f10827732c4094c0430216034a059c4b90132004c0aa837907ca3c5c1d380b316a602c606a89f08133067c111401d80fe0e9c0098099013e082c026801c80db0e0c01c83ed07ee029c0218225198e3f5c11083a7016231f406f8dfb055e094c242806c81bf0f7c05988451fba421c115883d0c2e00e4067814f01be102c1aa8043003d037e1ef80cf108a3f740ef86830446466402a82290252037c0a0835c81670f7c4228fdd210e08ac41e81df007202cc0618b29090a102c81584e5019e1a0c672822901a6401208ec14300560474617814717ca14bc0f5909b0275051e0e0820d023a30bc0a38fbf0055051e61a81c11872186c09f411d823a050e01c8c36823b051c0a1802b023a30c20a1c3830285051e1e38c32828715ec76f413b977a0f3461940a1868a028419e413781f2026412e83c31f05048e01f80d2823306ec6d241178c3609e2089c0130635043600986388217004c3844109a222004c846410780263332043c0871d3903fe0f4802e81cb191430d848281bf37ac310861f1f2103560098bf88197372465a8ecd18be0f2c36886d31d4a1a2c34783a51d6207dc60e4087810e085404840c58d0a0fdc806901109820fac062812301aa045c09d8112818b031406f80e5019604ec08440c5864205cc07f40519c2601441d34031853600c468440a597b206246be407b809601ec0528639014a03440838ff705e5029603d802f020e01ec0dc8107013e029432d865900f6051c0a882f3018a077c19e8185042607e2052c10700f6027c0ae90a30149041e03d809f02ba012c18d9011017d01ee03d806b029d01ee03d809f009a01ac0ae84570096072428f889d03b101ee025809f02ba01ac0268137028634da035d1dd00d6027c0a8803703c61f540ae811900f5031e0be8d3480f701ac04f8151006e078c3ea81cb043e0e9404f815103c606ec0d9814707b60574026804b018e042c384807b199a136c0f940c783da15c2035c09f009a012c0638107013e051c0a881cd07b6073401b81cb0376078c03582b90219031e04f815d00960fdc666917b01a20fb40c38f9923e213e427d9003216a1a34063841b1d563b147618ec700163aea0c3c38701a2012c8bd8ccd013e0fdc01b8151037a072c10581e300d6427c0c385491e4615e211acef91a0108ce44a8f6680db0614233405380960fb41fb83a7235e01b49148053019d08c666e8c1a811f3a941e38ec68043008404741a38042151203cc02100f102fe01080be814b0084052410b8042042a00ac015034508b60108e08844f008436742178042121a069c02101a504e60108138842300847f7420b80420d8a060c015018107e60108f44801b008400641f180420e3a0f7c0210aed07b6010833683d7008418941e9804217720a0c0210281079e0108cde83cb00844f741e38042)) (q (ReplayFast.packedGroup 6 0x2e1e28015001630540338c128017002c1d28c108017009c0e08023002a006c00685110af6002c0234027878a008c00a801b001a009c7e18dc9085a0e946de402780ce24d46df4023802a111c83b8fbf003600346808c6b179e0f147f98d2f0da20e94033868b1a5a410c698401ba1ae006a006c0231f860032011cfbf1a6900366588dc5001a317c3688745002a040407c80671d7a3b2c2158d35160a00ec22491011cf9005600a801b1f7e34d400a8fc300360e947df8d2d002a006c7df8d010af6005400d820b046201fc01180b7047e431c1e08197065243e200ac015004e3efc6354027802a0e946548fc30af604945dc8a190dfa320a00acfc3079a3b0c1d28023002a186c4af40239f7e34ca00dc05d008200dc016838700ba012c7e183a5008201ec013801b07d600dc011843b007e05a2013c007004e01ac5e780c70dfa34b201fc1a11c6a0772011c01b07d601747e1805500d200fa00dc01100ba01ec04f8041074a00dc0679045034e01cc2638af9166a43d414f801b004501ce02e8037008200b6016838c80df004404a8a2f071603b408a406b9d9618fc048406980ba012c03585de80bb01740e08bf300d1017602e8fc31b6e372430e8069841a04fa02ecfc31b8900f60088b14802b32d41e68ec6800300040c68335002a151c010c00901e90056008801500a6411410840159faa00940b3400180220004034802f00860084832828f02ce06e458880dd004a08bc00a402180220004034833100a641140d39103037200f4588815f02ca08bc01284c700ba1544880847f056e02b41ee4001802200840f38211208a00048324021800e151c004806f1b92008400e406f8542063c64191010076022a034c547000e009c31f801d0012008606e80f700760382004c011004200e404a8069208a407c342832100f601b4808900d001213040c6858107d601ba004c68520224034260818d07d60024037c17f1396046c4d640098d0a403406285ed001233fa036c0110d0a025458a89d702ea19c40cb9011201a13040c6813902062722034c01100d2025401c82110b0201b402c8011037200bc0fa80430bda02a417982a901fe176c0ef847302f6061472480450dc6009405586eb1ef501b6008805919a64a0a034c011012a008401c800700d201740378b1505be3a342f6806c80df01a40108011059600e4003805d012a1604036c17f01da0fac4d64069802200e40038021208a407c03d8b1500c605fc80884c700122862031c0110072001c2c08094804300e401080530022043c003405d8022377a02bc3cb035d015603d80410a8d008602a802f09720044010805719b636cc067839b0325015e02a80210072015c1b5836920ca19640bc901b103a36ca02bc011016a0164108858122ad01560088054804300440108055807206540034021805e12e402b8021033a115a010c05700ba00bc1908345031a008407d82cf00c60152010c011016a089c0108b4103cd018e01c85ab044901760088057016a00e422b84c500ba089406783df1fbe00843bc81e680bb0044017809719a603ec172821680af004429a805d019e015c0ad8055012e08b46d94057804a015c078405d897200ba02bcdb307363a22029c011017d00d602b80531d4a0174650804b000e038401a80c9077a3ae202ec05d00c300e4003405d80a6114c04f815d011d015e45c854700a63a940258007079601ec65a40539f86151c45c8dc90096288403580479d961df4065403f92de11e450240338022033a00ec1c1031e389400bc295036d001e60d8007003a3f0c003cd37000e3efc7668dc71d92186c1d286fd1d5d004e8d38b76800f34dc00b8ecd000e004c8c681c8802700cc0644007802e3b34751801d1b8e148c6598cab003e004c59287270db6160c74c8149000e2d2c73f8e21237a3a2a00bcea3003a371c64084370e3e1c9c39187210d161b6c3a9868f038e3a2c0208cb31956007c1a68e9902b600fc00b8ebe807f10fc0f8401d9d4634dc0f58cab003e004c0e98ecd19021c7c39187210d161d4c34780171d7e15740b1843f0186393c74c80bd030639fa00bcec90022186c08b90431c423abc42283df08b22afc0674013886e10a476690971d7d004600b80110d0600fa008c107014e004c10283f7074a0074008835a803b0fdc2cf80a7002207345818db28027004c008802f008e0074655404787da00440e78011008e40a401f81a5021601bc33c81cd00ea241c0c582f508e64a72023c01105f20044085806f0cf2184c0e68011005e00740f78c6a807f004417c40279b8e36e431f8dc8803b004400b82f9013e005c03d90ea802f073c008c01107ee2fea008c011002e07ac0208222802f004400b8037014e0344013809f003a10ec0a9846304d2023200ec011004e088c03d809f01a200740538b3508d2044c08684fd008d007600880990022027c00e8011002e0fb4068819f0022029c03d8b3508d22acc57c90eb006e041c10f80c903aa42d4008807b059600dc03f8107037a046484f8078803b005c21d801d098e004403d90d7014e034423180270a8e193a013c19f0021007600880d100a5005e0a780118022005c1fb803f0039005e00880d5021227c408e801d002e004411e81f5002616c411283ed1fae03ac0138f1b198602ec374402780da007600e80170022) (ReplayFast.packedGroup 6 0x641d385a5047a06ac13685b524d22f72009c01700261f240104013808e004c8508017004340440104023808e00040e080e3004a01ac0114025852a0122011c0011a95005e00b804b008e0004011800d003a003c0358edb05323d42011c0170382011c000802501c5005e03d8023001a005c0258047004e07040124027800207040138006804701ec00b80470026012c00c80d30086014c1f580a10c02387c39d401980aa34aa00bc07b002e0034025804700320a640118c1d00d6319a011c04700320a6400b800d0a2e07040c48025074a3ac200cc04b03ea07040118019004b13f4069402380021e5a00ccff30da61a3c368868b0002145c0fb8602802f01ec0e084fd01a62f3c0238013074a428428b8189009631d46c083cd0149004e025807b03820004285804505320014636400f80020a8400b400180020704027801300030004032800f000207041118019208a0086029800a8033003c0e08223008e36a410f836706ca093419c800900fd003e007805700ba0bba009c05d05e9003e0e081fb0445000e034858100dd00060e0805900960004006800303ea0734817805f03fd000e00f80590002003400780210382397c10f90090006014c8228dcc8007070469586910469000602380210382000404382a10ef9000600f80590096011c0078021038207d472f821f20120784009912f008208bc0008a01004a000a009c0470382025c014400f807e01640e080210026003c0114013808e00fc02c80210026037400686b100e20182009c03f005e011c02c8021038200c42a3801323a600648fd407183fa007a030c1c112f2007a007c425008e03a4159832d2376020c06e9101001e08ca01fc0590382087c51183a6805327042704021805200fc897830900c200a401f912f061240247d380390042055c0ad8131089e181c01b82cd20090186010813105e50086014803f1f4e008201fc029007200fc017806102ae056c03e406180c200a400680218042011a030c057007f00a401c81c1007e055c03880fb03be086c00682b5028a46c40da806105860382038c029007e055c0ad803905c20bb4038403f85c20bb41a240298052016401f91f908aa008a02ec2b3004500fe0148039038201643b585d7006207d410f81c523be1b4436c82fb06121b9c39285ff084a07ec040803f0146014c5928ca7000e2e04726405985c2015e0e0804f841a007a019c51f006500fe1b2804f06ce3d742eb82e70382087c17683a10ffe10ba014c03f00f600a201fc029007e02240fa802f009601560df8006807f00a40258d2b1aee01a42da8d788053011c100802a804f015c73c4023839a007e01c802f00b1006e4ae801b11e203cc0138023008e06b4342801f12a617fc03b80f5148a27b419c8dd507d60bb4057813100aa02e200fc0f3004e011c342900d2022126c4ad801f00d2056402e818c804f257403480390b02023a011c95d01e601a44ad85810ce22534046868508ee254c808900d0936192c3db879502b20fac073803f115a16f200fc2e5008d006e0fa801b005e007a00dc01b004e07d40178039000e160404a401b83ea008c00d875d0f0e0bac17a811c8047008c00d8479027a32444ee4023803611e4011401b83ea011c171801b08e600a408e82f5099a44b200dc1f50072006c01780728037006c0a58c9107d6277a04bca0d008d009e02d8026812b016c0a540939d420f2c658408f81a6001a02cc059000d023619580468117010468d853520c9020e526821d0091020619c809e80db04d4036807f8bfe024a036d01100fe126c0368047059601a402ec081066a05ac02e406d808e01fc19a806c80ff130403f8a5b02360fac51e407f8982272c023811b07d611cc51b80a30011017619a88290b021ee4326404780d236b41f5896500fe25c402e8dad008e258c80884c1208a0c841eb407f80ba36b4023896320221304342900d07d625bc4b888d501ca235a02ecdf112cd011e01c8357008e017203cc00b195501d60348977134226dc4c38121136101c6069807c809f0614027405d80ba001a00fc039007a001a00ac07900160fac01c8079002a131c0e4801f03b201c427c807501de023203ac4c70609005601c801500f2001c03a807f08ee01ba03fc07511f1005603a80fd002a28ac51e8c9b01d901f6005801e80f3019c03ac68513ae403423b89b880e71604003401180220272035c011032101a6008809480cf00441084061802207e202ec011083901660088ee480ab0044156404d802203fa023c011025500fe00888b48077004402c4037802206a2016c0110d0d00a600889e2804f004406c40238022279a00dc01113d500560088a60801b010400680f5089a005402584450896003400f804b0f7e0f7c02587bf004a184c07880db1065004e025876b039a07143688fb91382087c42f8c0f0026387200ac44d074d0036025804d0bfe0054029800c802b17fc225844d20220bcc0089011009a005407f80c103710056025801e801b1134225801e8017018401180150036002c65a800d004e320c49a83a505ae32b2013c01b14322ee40e0820f005231ac01d844922020e940d7811f1951002e01180150036003428883c5004e002c1078ff30da21b5c369868b0f1a1a3c0fb802d00ce0e947548eb10c36172c21585590b020db2016c3a51d4d))) (q (q (ReplayFast.packedGroup 4 0xcc0008fc31d0600fc5f98e8d086e00244db403f83a600aa019c0470072001c04280688043499c665400397c2001c01083eb000500b67ae86b700a200b41fa4021806601e2000c017004201ac000401b86fe006a018c23d01a500a607d801a804f02a400d40018002378a012c0011909008e0008dba804300046f2401d8002340200cc00117c5005e0008db680270004641400f83be006a002c4d92021000602c8005003e011c00980010382081c104800f001a0a2a009c017001e004c00bc005003d004e0068001038209043be8299008d003e9488d35041e2f3a002c1c10446011c0098005000207042468091001a003a002c07b0096001400b800d0026011c0fa81c109762d240e286d90e4a00041458019003a3204577401d80023b9c14c8f6a802f001403d8013009635dc6cc83cb18f5001603d80470096004c00b800d000a006600082c8800b005c00687c9008e004c0e08001050a011c0028299079a33f2002c001000a32f200bc07b0096004c6cc851d17b634d463d80bb04e60402009c0170026411402580470002008c00680530039004e00b804b00260064006807b06ae145c02381f5000207045a4802723960e9c36a85a50dee08f40d5826d0b6a0dc405d8326803301ec0fa81c1002600c48e586d50dee005c1ab85170096) (ReplayFast.packedGroup 3 0xb3c08e80630176001c0458020800f0b3c015400380d204cc0008047139e17b4172811d0056022c00180bb07c2074c01240039d1a074c00b4001848e000c0188001000e3f0c00d4007800600c4023800105e601340bd8181001e010c013803b024611dc01b8009014600b410f4001800600c40238221001e3ea401c802b0002074c008803b0bda019a001c0330096001c0058fc3000601040068093007a186c22940039a6a002c7e180330096001c00191b30221000e023800b1f8600cc0258007059601a40fa80351a5616041de800902e2304c04d80028017002c019804b000e008c00e80410796004a019c0470072)) (q (ReplayFast.packedGroup 2 0x126c1f58011031a001433f900d1f56056c03b80748023000c005806d0001003e001800b00020054036818c801b000c34280008017000c80f80008013000c82280008007068c0018007803e016c017801924960662001c00700061bca003c9d1000701a401c800300a601ca001c00100d2011c01c80030052) (q (ReplayFast.packedGroup 1 0x40068047000a05fc0ba8007005e0bb40b680c516aa01fc7d58160800f00e4034800500e605fa002c0070016000c000800d0012011c176800f2022) (ReplayFast.packedGroup 0 0x580090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28505 : (runProg 6 (evenMask 217) (s28505,get4 s28505 0) p28505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h12 h22 h38 h44 h68 h76 h86 h88 h90 h100 h102 h104 h108 h116 h124 h126
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4290 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z977,(R Z5573 u90 90),Z977,Z977⟩,⟨Z2093,(R Z6783 u68 68),Z2093,Z2093⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7262 u116 116),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4812 u126 126),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1273,(R (R Z6018 u68 68) u116 116),Z1273,Z1273⟩,⟨Z2316,Z6901,Z2316,Z2316⟩,⟨(R u127 Z3298 127),(R Z7500 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5203 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1465,Z6231,Z1465,Z1465⟩,⟨(R u113 Z2530 113),(R (R Z7039 u10 10) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3572,(R Z7620 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5351 u22 22) u86 86) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6598,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2767 38),(R Z7143 u10 10),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3797,Z7813,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4418 u90 90) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5739,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2134,(R Z6809 u68 68),Z2134,Z2134⟩,⟨(R u44 Z3091 44),(R Z7318 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4901 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1306,Z6071,Z1306,Z1306⟩,⟨Z2352,Z6944,Z2352,Z2352⟩,⟨Z3357,(R (R Z7528 u88 88) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z634 15),Z5264,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,(R Z6366 u88 88),Z1500,Z1500⟩,⟨(R u49 Z2550 49),(R (R Z7079 u10 10) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3633,Z7665,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5390 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1800 100),(R Z6691 u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2840 127),Z7176,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3849⟩⟩,⟨⟨⟨Z88,Z4710,Z88,Z88⟩,⟨Z1141,Z5843,Z1141,Z1141⟩,⟨Z2170,(R Z6833 u68 68),Z2170,Z2170⟩,⟨Z3196,Z7393,Z3196,Z3196⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z5081 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1388,(R Z6118 u10 10),Z1388,Z1388⟩,⟨Z2375,Z6970,Z2375,Z2375⟩,⟨Z3454,(R Z7556 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z697 u10 10),(R Z5308 u124 124),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1550 u86 86) u126 126),Z6442,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2633 113),(R Z7098 u10 10),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3686,(R Z7709 u116 116),Z3686,Z3686⟩⟩,⟨⟨Z864,(R (R (R Z5406 u22 22) u86 86) u124 124),Z864,Z864⟩,⟨(R u38 Z1932 38),(R Z6721 u68 68),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2885 u40 40),(R Z7209 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4783 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1191,(R (R Z5872 u124 124) u126 126),Z1191,Z1191⟩,⟨Z2235,(R Z6880 u68 68),Z2235,Z2235⟩,⟨(R u127 Z3254 127),Z7442,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5137 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1408 12),Z6170,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2454,(R Z6998 u116 116),Z2454,Z2454⟩,⟨Z3501,Z7589,Z3501,Z3501⟩⟩,⟨⟨Z719,(R (R (R Z5328 u22 22) u86 86) u90 90),Z719,Z719⟩,⟨Z1630,Z6538,Z1630,Z1630⟩,⟨(R u49 Z2706 49),(R Z7118 u10 10),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3749,Z7758,Z3749,Z3749⟩⟩,⟨⟨Z949,Z5495,Z949,Z949⟩,⟨(R u104 Z2006 104),(R Z6748 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),Z7228,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4298 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,Z5601,Z983,Z983⟩,⟨Z2108,(R (R Z6793 u68 68) u88 88),Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z7271,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4878,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1285 u90 90),(R Z6023 u68 68),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2328,Z6907,Z2328,Z2328⟩,⟨Z3317,(R (R Z7509 u88 88) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5207 u22 22) u86 86) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z6246,Z1478,Z1478⟩,⟨(R u113 Z2537 113),(R Z7043 u10 10),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3589,(R Z7630 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5359 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1753 100),(R Z6618 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7150 u10 10),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3813,(R Z7837 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4502,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),(R Z5751 u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2138 44),(R (R Z6815 u68 68) u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3126 63),Z7331,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z343 79),Z5062,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R Z6090 u116 116),Z1341,Z1341⟩,⟨Z2358,(R Z6950 u88 88),Z2358,Z2358⟩,⟨Z3392,(R Z7533 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),(R Z5291 u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,(R Z6398 u88 88),Z1506,Z1506⟩,⟨(R u113 Z2574 113),(R (R Z7084 u10 10) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3642,Z7684,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5394 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,(R Z6706 u116 116),Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z7185 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4730 u124 124) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,Z5853,Z1168,Z1168⟩,⟨Z2180,(R Z6838 u68 68),Z2180,Z2180⟩,⟨Z3200,Z7397,Z3200,Z3200⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z5085 u22 22) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1393,(R Z6131 u10 10),Z1393,Z1393⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6979 u116 116),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3462,(R (R Z7564 u88 88) u116 116),Z3462,Z3462⟩⟩,⟨⟨Z706,(R (R (R Z5313 u22 22) u86 86) u90 90),Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6458,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2645 u116 116),(R (R Z7104 u10 10) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3703,Z7728,Z3703,Z3703⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5410 u22 22) u86 86) u124 124),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u38 Z1942 38),(R Z6730 u68 68),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2912,(R Z7214 u88 88),Z2912,Z2912⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4787 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1201,(R Z5962 u68 68),Z1201,Z1201⟩,⟨(R Z2240 u108 108),(R Z6884 u10 10),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3260 127),Z7459,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5186 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1413 12),Z6183,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2503 u108 108),Z7012,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3519,Z7595,Z3519,Z3519⟩⟩,⟨⟨Z723,(R (R (R Z5335 u22 22) u86 86) u90 90),Z723,Z723⟩,⟨(R Z1653 u88 88),(R Z6559 u116 116),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2731 113),(R Z7124 u10 10),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3760,(R Z7766 u116 116),Z3760,Z3760⟩⟩,⟨⟨Z961,(R Z5504 u124 124),Z961,Z961⟩,⟨Z2029,(R Z6754 u68 68),Z2029,Z2029⟩,⟨Z2975,Z7238,Z2975,Z2975⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4302 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z987,(R Z5662 u126 126),Z987,Z987⟩,⟨Z2113,(R (R Z6797 u68 68) u88 88),Z2113,Z2113⟩,⟨(R u127 Z3057 127),(R Z7290 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4888 u126 126),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1290,(R Z6031 u10 10),Z1290,Z1290⟩,⟨Z2342,Z6915,Z2342,Z2342⟩,⟨Z3323,(R Z7514 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R Z5228 u90 90),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨Z1482,Z6290,Z1482,Z1482⟩,⟨(R u49 Z2542 49),(R Z7052 u10 10),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3614,Z7641,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5365 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),Z6627,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,(R Z7162 u10 10),Z2806,Z2806⟩,⟨Z3827,(R Z7850 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4550 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z5823,Z1065,Z1065⟩,⟨Z2144,(R Z6821 u68 68),Z2144,Z2144⟩,⟨(R u127 Z3162 127),Z7349,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,Z5070,Z353,Z353⟩,⟨Z1366,Z6099,Z1366,Z1366⟩,⟨(R u38 Z2362 38),(R (R Z6956 u88 88) u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3399,(R Z7538 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z659 79),(R Z5296 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1513,Z6409,Z1513,Z1513⟩,⟨(R Z2593 u116 116),(R (R Z7089 u10 10) u88 88),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3651,Z7689,Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5398 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z6713 u10 10) u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R Z7199 u116 116),Z2859,Z2859⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1177 u88 88),(R Z5859 u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2184 u108 108),(R Z6846 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3237 63),(R Z7410 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z5103 u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1398,(R Z6146 u10 10),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6983,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3488,Z7568,Z3488,Z3488⟩⟩,⟨⟨Z711,(R (R Z5319 u22 22) u86 86),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6482 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),(R Z7108 u10 10),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3726,Z7732,Z3726,Z3726⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z5414 u22 22) u86 86) u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6735 u10 10) u68 68),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u113 Z2940 113),Z7218,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4793 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1205 u22 22),(R Z5979 u68 68),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6890 u10 10),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u63 Z3266 63),(R Z7486 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5193 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u124 124),Z6199,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2515 49),(R Z7024 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3542,Z7601,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R (R Z5339 u22 22) u86 86) u90 90) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),Z6571,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2739 113),(R Z7129 u10 10),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3764,(R Z7784 u116 116),Z3764,Z3764⟩⟩,⟨⟨Z967,(R (R Z5519 u90 90) u124 124),Z967,Z967⟩,⟨(R u104 Z2064 104),(R Z6763 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2983,Z7246,Z2983,Z2983⟩,(R (R Z4254 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4306 u22 22) u86 86) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R Z5730 u124 124),Z998,Z998⟩,⟨Z2122,(R (R (R Z6803 u68 68) u88 88) u116 116),Z2122,Z2122⟩,⟨(R Z3068 u124 124),(R Z7307 u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4895,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1297,Z6059,Z1297,Z1297⟩,⟨Z2347,Z6930,Z2347,Z2347⟩,⟨Z3327,(R Z7520 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z621 15),(R Z5245 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,Z6319,Z1495,Z1495⟩,⟨(R u49 Z2546 49),(R Z7067 u10 10),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3618,(R Z7649 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5369 u22 22) u86 86),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1791,Z6667,Z1791,Z1791⟩,⟨(R u63 Z2815 63),(R (R Z7170 u10 10) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4670 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u86 86),Z5828,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2153,(R Z6828 u68 68),Z2153,Z2153⟩,⟨(R u127 Z3166 127),Z7360,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z364,(R (R Z5075 u22 22) u86 86),Z364,Z364⟩,⟨Z1375,(R Z6107 u10 10),Z1375,Z1375⟩,⟨(R u38 Z2366 38),Z6961,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3434,(R Z7545 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z693 u10 10),Z5303,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1529,Z6419,Z1529,Z1529⟩,⟨(R u49 Z2598 49),(R (R Z7094 u10 10) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3680,Z7696,Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5402 u22 22) u86 86) u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,(R (R Z6717 u68 68) u88 88),Z1923,Z1923⟩,⟨(R Z2880 u40 40),(R Z7204 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3878⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4778,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1187,(R Z5865 u126 126),Z1187,Z1187⟩,⟨Z2189,(R (R Z6860 u68 68) u116 116),Z2189,Z2189⟩,⟨(R u127 Z3249 127),Z7424,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5112 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1402 12),(R (R Z6158 u10 10) u116 116),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6990,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3495,(R Z7585 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z715,(R (R Z5324 u22 22) u86 86),Z715,Z715⟩,⟨Z1617,Z6503,Z1617,Z1617⟩,⟨(R Z2672 u36 36),(R Z7114 u10 10),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3735,Z7746,Z3735,Z3735⟩⟩,⟨⟨Z938,(R Z5418 u90 90),Z938,Z938⟩,⟨(R Z1999 u40 40),(R (R Z6744 u10 10) u68 68),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2952 113),(R Z7224 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1238,(R Z6006 u68 68),Z1238,Z1238⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6897 u10 10),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u63 Z3271 63),(R Z7491 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5197 u22 22) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6222 u116 116),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2526 113),Z7033,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3550,(R Z7609 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5347 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6587,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R Z7135 u10 10),Z2750,Z2750⟩,⟨Z3774,(R Z7795 u116 116),Z3774,Z3774⟩⟩,⟨⟨Z972,(R Z5538 u90 90),Z972,Z972⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z6776 u68 68) u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2990,(R Z7254 u116 116),Z2990,Z2990⟩,(R (R Z4270 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4292 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R Z5577 u90 90),Z980,Z980⟩,⟨Z2104,(R Z6784 u68 68),Z2104,Z2104⟩,⟨(R (R Z3016 u90 90) u126 126),Z7268,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4818 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1274,(R (R Z6019 u68 68) u116 116),Z1274,Z1274⟩,⟨Z2319,(R Z6903 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3299 127),(R Z7502 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5204 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1466,Z6234,Z1466,Z1466⟩,⟨(R u113 Z2531 113),(R Z7040 u10 10),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3575,Z7622,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5352 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z6599,Z1712,Z1712⟩,⟨(R Z2775 u22 22),(R Z7144 u10 10),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3799,(R Z7815 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4458,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z5741 u124 124),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2135,(R Z6810 u68 68),Z2135,Z2135⟩,⟨Z3093,Z7321,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4903 u124 124) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1309 u10 10),Z6079,(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R u38 Z2353 38),(R Z6946 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3359,(R Z7529 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z645 79),(R Z5266 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,(R Z6378 u88 88),Z1501,Z1501⟩,⟨(R u49 Z2551 49),(R Z7080 u10 10),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3637,Z7674,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5391 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,Z6695,Z1817,Z1817⟩,⟨(R u127 Z2841 127),Z7177,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4714 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,(R Z5846 u126 126),Z1142,Z1142⟩,⟨Z2171,(R Z6835 u68 68),Z2171,Z2171⟩,⟨Z3197,Z7394,Z3197,Z3197⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z5082 u22 22) u86 86),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1389,(R Z6119 u10 10),Z1389,Z1389⟩,⟨Z2378,Z6972,Z2378,Z2378⟩,⟨Z3456,(R (R Z7561 u88 88) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z702,(R Z5309 u126 126),Z702,Z702⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),Z6443,(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2634 113),(R Z7099 u10 10),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3688,Z7710,Z3688,Z3688⟩⟩,⟨⟨(R Z886 u22 22),(R (R (R Z5407 u22 22) u86 86) u126 126),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u38 Z1933 38),(R Z6723 u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u104 Z2888 104),(R Z7211 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4784 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1192,(R Z5955 u68 68),Z1192,Z1192⟩,⟨(R Z2236 u108 108),(R (R Z6881 u68 68) u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7450 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5147 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z6171,Z1409,Z1409⟩,⟨(R Z2478 u40 40),Z6999,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3505,Z7591,Z3505,Z3505⟩⟩,⟨⟨Z720,(R (R (R Z5329 u22 22) u86 86) u90 90),Z720,Z720⟩,⟨Z1631,Z6539,Z1631,Z1631⟩,⟨(R u49 Z2707 49),(R Z7119 u10 10),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3756,(R Z7763 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z951,Z5496,Z951,Z951⟩,⟨(R u104 Z2007 104),(R (R Z6750 u68 68) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2961,(R Z7235 u116 116),Z2961,Z2961⟩,(R Z4186 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4299 u22 22) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,(R Z5606 u124 124),Z984,Z984⟩,⟨Z2109,(R (R Z6794 u68 68) u88 88),Z2109,Z2109⟩,⟨(R u63 Z3036 63),Z7282,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4881 u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1286 u90 90),(R Z6026 u68 68),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2329,Z6909,Z2329,Z2329⟩,⟨Z3318,(R Z7510 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z556 79),(R Z5222 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z6250,Z1479,Z1479⟩,⟨(R u113 Z2538 113),(R Z7044 u10 10),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3595,(R Z7631 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5360 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1754 100),(R Z6619 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z7151 u10 10),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,⟨Z3817,Z7839,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4506 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),(R (R Z5752 u124 124) u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2139 44),(R Z6816 u68 68),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3127 63),Z7341,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),Z5065,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1362,(R Z6091 u116 116),Z1362,Z1362⟩,⟨(R u38 Z2359 38),(R Z6951 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3393,(R Z7535 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z656 79),Z5292,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,(R Z6399 u88 88),Z1507,Z1507⟩,⟨(R u113 Z2575 113),(R (R Z7085 u10 10) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3644,(R Z7685 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5395 u22 22) u86 86) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1873 38),(R Z6707 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2850 127),Z7186,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4751,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1171,(R Z5855 u124 124),Z1171,Z1171⟩,⟨Z2181,(R Z6840 u68 68),Z2181,Z2181⟩,⟨Z3201,(R Z7400 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R (R Z5086 u22 22) u86 86) u124 124),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1394,(R Z6134 u10 10),Z1394,Z1394⟩,⟨(R (R Z2398 u102 102) u126 126),Z6980,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3463,(R (R Z7565 u88 88) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z707,(R (R Z5314 u22 22) u86 86),Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6462,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,(R Z7105 u10 10),Z2652,Z2652⟩,⟨Z3704,Z7729,Z3704,Z3704⟩⟩,⟨⟨Z906,(R (R (R Z5411 u22 22) u86 86) u126 126),Z906,Z906⟩,⟨(R u38 Z1943 38),(R (R Z6731 u10 10) u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2920 49),Z7215,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4788 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1202,(R Z5963 u68 68),Z1202,Z1202⟩,⟨Z2241,(R (R Z6887 u10 10) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3261 127),Z7466,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z455,(R Z5188 u124 124),Z455,Z455⟩,⟨(R u12 Z1414 12),Z6187,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2509 49),(R Z7013 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3521,Z7596,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1654 u88 88),Z6562,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2732 113),(R (R Z7125 u10 10) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3761,(R Z7767 u116 116),Z3761,Z3761⟩⟩,⟨⟨Z964,(R Z5507 u126 126),Z964,Z964⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6760 u68 68),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2977,Z7240,Z2977,Z2977⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4303 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,Z5683,Z988,Z988⟩,⟨Z2115,(R (R Z6798 u68 68) u88 88),Z2115,Z2115⟩,⟨(R u127 Z3061 127),(R Z7291 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4890,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1292,Z6035,Z1292,Z1292⟩,⟨Z2343,Z6916,Z2343,Z2343⟩,⟨Z3324,(R Z7516 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z5231 u90 90),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1490,Z6298,Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R Z7057 u10 10),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3615,Z7642,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5366 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),Z6659,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2808 63),(R (R Z7167 u10 10) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3828,Z7851,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4622,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u86 86),Z5824,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2147 44),(R Z6825 u68 68),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3163 127),(R Z7350 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z354,(R Z5072 u126 126),Z354,Z354⟩,⟨Z1369,(R Z6102 u10 10),Z1369,Z1369⟩,⟨(R u38 Z2363 38),(R Z6957 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3403,(R Z7542 u88 88),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z660 79),(R Z5297 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,Z6411,Z1516,Z1516⟩,⟨Z2594,(R (R Z7091 u10 10) u88 88),Z2594,Z2594⟩,⟨Z3661,Z7693,Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5399 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),(R Z6714 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2866,Z7200,Z2866,Z2866⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4768 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1179 u88 88),(R Z5860 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2185 u108 108),(R Z6847 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3238 63),Z7413,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z5104 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1399,(R Z6147 u10 10),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6984,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3489,Z7577,Z3489,Z3489⟩⟩,⟨⟨Z712,(R (R Z5320 u22 22) u86 86),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6490,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2669,(R Z7109 u10 10),Z2669,Z2669⟩,⟨Z3729,(R Z7738 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5415 u22 22) u86 86) u124 124),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z6736 u10 10) u68 68),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2943 113),Z7219,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4794 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1208 u22 22),(R Z5991 u68 68),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6891 u10 10),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u63 Z3267 63),Z7488,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5194 u22 22) u86 86) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6203,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2518 49),Z7025,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3545,(R Z7602 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5341 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6578,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7131 u10 10),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3765,(R Z7791 u116 116),Z3765,Z3765⟩⟩,⟨⟨Z969,(R Z5529 u90 90),Z969,Z969⟩,⟨(R u104 Z2065 104),(R (R Z6765 u68 68) u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2984,Z7247,Z2984,Z2984⟩,(R (R (R Z4258 u22 22) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4307 u22 22) u86 86) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1017 u68 68) u88 88),Z5735,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2130,(R (R Z6804 u68 68) u88 88),Z2130,Z2130⟩,⟨(R u44 Z3085 44),(R Z7309 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4897 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1299,Z6062,Z1299,Z1299⟩,⟨Z2348,Z6931,Z2348,Z2348⟩,⟨Z3328,(R Z7521 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z622 15),Z5261,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,Z6346,Z1496,Z1496⟩,⟨(R u49 Z2547 49),(R Z7069 u10 10),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3619,Z7650,Z3619,Z3619⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5370 u22 22) u86 86),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u100 Z1796 100),Z6670,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2826 63),(R (R Z7171 u10 10) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4678,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R Z5833 u124 124),Z1075,Z1075⟩,⟨Z2167,(R Z6829 u68 68),Z2167,Z2167⟩,⟨(R Z3175 u126 126),Z7361,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z365,(R (R Z5076 u22 22) u86 86),Z365,Z365⟩,⟨Z1376,(R Z6110 u10 10),Z1376,Z1376⟩,⟨Z2367,Z6967,Z2367,Z2367⟩,⟨Z3437,(R Z7553 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z694 u10 10),Z5304,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6426,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2606 49),(R Z7095 u10 10),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3682,Z7697,Z3682,Z3682⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5403 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1929 38),(R Z6718 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2882 u40 40),(R Z7205 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3879⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4779,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1188,(R (R Z5868 u124 124) u126 126),Z1188,Z1188⟩,⟨(R u44 Z2191 44),(R Z6861 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3250 127),Z7432,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5114 u90 90) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u12 Z1404 12),(R (R Z6159 u10 10) u116 116),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6991,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3496,Z7586,Z3496,Z3496⟩⟩,⟨⟨Z716,(R (R (R Z5325 u22 22) u86 86) u124 124),Z716,Z716⟩,⟨Z1627,Z6511,Z1627,Z1627⟩,⟨(R Z2673 u36 36),(R (R Z7115 u10 10) u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3739,Z7747,Z3739,Z3739⟩⟩,⟨⟨Z940,(R Z5462 u124 124),Z940,Z940⟩,⟨(R Z2001 u40 40),(R (R (R Z6745 u10 10) u68 68) u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z7225,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4798 u22 22) u86 86) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1239,(R Z6007 u68 68),Z1239,Z1239⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z6898 u10 10) u116 116),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3272 63),(R Z7492 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5200 u22 22) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1447,(R Z6223 u116 116),Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z7034 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3551,Z7610,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5348 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6590 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R Z7136 u10 10),Z2753,Z2753⟩,⟨Z3793,Z7796,Z3793,Z3793⟩⟩,⟨⟨Z973,(R (R Z5540 u90 90) u124 124),Z973,Z973⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6777 u68 68),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z3012 u124 124) u126 126),Z7255,(R (R Z3012 u124 124) u126 126),(R (R Z3012 u124 124) u126 126)⟩,(R (R Z4271 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4294 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z981,(R (R Z5583 u90 90) u126 126),Z981,Z981⟩,⟨Z2105,(R (R Z6790 u68 68) u116 116),Z2105,Z2105⟩,⟨(R (R (R Z3017 u90 90) u124 124) u126 126),(R Z7269 u116 116),(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R (R Z3017 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z275,(R Z4823 u90 90),Z275,Z275⟩,⟨(R Z1282 u90 90),(R Z6021 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2326,Z6905,Z2326,Z2326⟩,⟨(R u127 Z3300 127),(R Z7504 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5205 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1469,(R Z6238 u88 88),Z1469,Z1469⟩,⟨(R u113 Z2534 113),(R Z7041 u10 10),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3578,(R Z7627 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5355 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),Z6606,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z7148 u10 10),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3800,(R Z7816 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z35,(R Z4462 u124 124),Z35,Z35⟩,⟨(R Z1044 u22 22),(R Z5745 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2136,(R Z6812 u68 68),Z2136,Z2136⟩,⟨Z3124,Z7322,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5057 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1311 u10 10),Z6087,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u38 Z2356 38),(R Z6947 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3373,(R Z7530 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z646 79),(R Z5267 u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R (R Z6390 u88 88) u116 116),Z1503,Z1503⟩,⟨(R u113 Z2572 113),(R (R Z7082 u10 10) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3639,(R Z7682 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5392 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6699,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z2846 127),Z7178,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4718 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,Z5847,Z1154,Z1154⟩,⟨Z2172,(R (R Z6836 u68 68) u116 116),Z2172,Z2172⟩,⟨Z3198,(R Z7395 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z5083 u22 22) u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1390,(R Z6122 u10 10),Z1390,Z1390⟩,⟨Z2381,Z6974,Z2381,Z2381⟩,⟨Z3458,(R Z7562 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z703,(R Z5310 u124 124),Z703,Z703⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),Z6446,(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2635 113),(R Z7101 u10 10),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3697,Z7711,Z3697,Z3697⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5408 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1934 38),(R (R Z6728 u68 68) u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u104 Z2899 104),(R (R Z7212 u88 88) u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1199,(R (R Z5958 u10 10) u68 68),Z1199,Z1199⟩,⟨(R Z2237 u108 108),(R (R Z6882 u68 68) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3257 127),Z7451,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z449 65),Z5174,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1410 12),Z6174,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u104 Z2494 104),Z7000,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3506,Z7593,Z3506,Z3506⟩⟩,⟨⟨Z721,(R (R (R Z5332 u22 22) u86 86) u90 90),Z721,Z721⟩,⟨Z1644,Z6547,Z1644,Z1644⟩,⟨(R u49 Z2719 49),(R Z7120 u10 10),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3758,Z7764,Z3758,Z3758⟩⟩,⟨⟨Z952,(R Z5497 u124 124),Z952,Z952⟩,⟨(R u104 Z2009 104),(R Z6752 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2965,Z7236,Z2965,Z2965⟩,(R (R Z4190 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4300 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,(R Z5636 u124 124),Z985,Z985⟩,⟨Z2110,(R (R Z6795 u68 68) u88 88),Z2110,Z2110⟩,⟨(R u63 Z3037 63),(R Z7287 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4885,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1287,(R Z6027 u68 68),Z1287,Z1287⟩,⟨Z2330,Z6913,Z2330,Z2330⟩,⟨Z3319,(R Z7511 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z557 79),(R Z5224 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R Z6282 u116 116),Z1480,Z1480⟩,⟨(R u113 Z2540 113),(R (R Z7050 u10 10) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3602,Z7632,Z3602,Z3602⟩⟩,⟨⟨Z758,(R (R (R Z5361 u22 22) u86 86) u124 124),Z758,Z758⟩,⟨(R Z1763 u102 102),Z6622,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R Z7159 u10 10),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,⟨Z3823,(R Z7840 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4542,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,Z5819,Z1049,Z1049⟩,⟨Z2141,(R Z6817 u68 68),Z2141,Z2141⟩,⟨(R u63 Z3128 63),Z7343,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),Z5068,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1363,Z6093,Z1363,Z1363⟩,⟨Z2360,(R Z6953 u88 88),Z2360,Z2360⟩,⟨Z3395,(R (R Z7536 u88 88) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),Z5294,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z6402,Z1510,Z1510⟩,⟨(R u113 Z2576 113),(R (R Z7086 u10 10) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3647,(R Z7686 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5396 u22 22) u86 86) u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1897,Z6710,Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z7189,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4752 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1174,Z5857,Z1174,Z1174⟩,⟨Z2182,(R Z6844 u68 68),Z2182,Z2182⟩,⟨Z3203,(R Z7401 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z406,(R (R (R Z5087 u22 22) u86 86) u126 126),Z406,Z406⟩,⟨Z1395,(R Z6135 u10 10),Z1395,Z1395⟩,⟨(R (R Z2399 u102 102) u126 126),Z6981,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3465,(R Z7566 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z708,(R (R Z5315 u22 22) u86 86),Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6470,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2658,(R Z7106 u10 10),Z2658,Z2658⟩,⟨Z3706,(R Z7730 u116 116),Z3706,Z3706⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5412 u22 22) u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u38 Z1944 38),(R (R Z6732 u10 10) u68 68),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2921 49),Z7216,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4791 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1203 u22 22),(R Z5970 u68 68),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6888 u10 10),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u127 Z3263 127),Z7477,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z492,(R Z5189 u126 126),Z492,Z492⟩,⟨Z1425,Z6195,Z1425,Z1425⟩,⟨(R u49 Z2511 49),Z7014,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3525,Z7597,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1655,Z6563,Z1655,Z1655⟩,⟨(R u113 Z2733 113),(R Z7126 u10 10),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3762,Z7768,Z3762,Z3762⟩⟩,⟨⟨Z965,(R Z5510 u90 90),Z965,Z965⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z6761 u68 68) u116 116),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2978,Z7244,Z2978,Z2978⟩,(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4304 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z5698,Z989,Z989⟩,⟨Z2116,(R (R Z6800 u68 68) u88 88),Z2116,Z2116⟩,⟨(R u127 Z3062 127),Z7292,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z300,(R Z4892 u124 124),Z300,Z300⟩,⟨Z1293,Z6043,Z1293,Z1293⟩,⟨Z2344,(R Z6918 u88 88),Z2344,Z2344⟩,⟨Z3325,(R Z7518 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u12 (R Z586 u10 10) 12),(R (R Z5234 u90 90) u126 126),(R u12 (R Z586 u10 10) 12),(R u12 (R Z586 u10 10) 12)⟩,⟨Z1491,Z6310,Z1491,Z1491⟩,⟨(R u49 Z2544 49),(R (R Z7065 u10 10) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3616,Z7644,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5367 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R Z6662 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2811 63),(R Z7168 u10 10),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3829,(R Z7852 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4646 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1071 u86 86),(R Z5826 u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2148 44),(R (R Z6826 u68 68) u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3164 127),Z7351,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z356,(R (R Z5073 u22 22) u86 86),Z356,Z356⟩,⟨Z1370,(R Z6103 u10 10),Z1370,Z1370⟩,⟨Z2364,(R Z6958 u88 88),Z2364,Z2364⟩,⟨Z3432,(R (R Z7543 u88 88) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z671,Z5299,Z671,Z671⟩,⟨Z1519,Z6412,Z1519,Z1519⟩,⟨(R u49 Z2596 49),(R (R (R Z7092 u10 10) u88 88) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3670,(R Z7694 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5400 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),(R Z6715 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2872,(R Z7202 u88 88),Z2872,Z2872⟩,Z3875⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4770 u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1180 u88 88),(R (R Z5862 u124 124) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2186 u108 108),(R (R Z6853 u68 68) u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3247 63),Z7421,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5107 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u12 Z1400 12),(R Z6154 u10 10),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6988,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3491,Z7580,Z3491,Z3491⟩⟩,⟨⟨Z713,(R (R Z5322 u22 22) u86 86),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6494,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u36 36),(R Z7110 u10 10),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3730,Z7744,Z3730,Z3730⟩⟩,⟨⟨Z917,(R (R (R Z5416 u22 22) u86 86) u126 126),Z917,Z917⟩,⟨Z1977,(R (R Z6737 u10 10) u68 68),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z7221,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4795 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R Z5994 u68 68),Z1235,Z1235⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6892 u10 10),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u63 Z3268 63),(R Z7489 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5195 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z6211,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2524 49),(R Z7031 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3546,Z7604,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5344 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6579,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z7133 u10 10),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3767,Z7793,Z3767,Z3767⟩⟩,⟨⟨Z970,(R (R Z5531 u90 90) u126 126),Z970,Z970⟩,⟨(R u104 Z2066 104),(R Z6768 u68 68),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2986,Z7249,Z2986,Z2986⟩,(R (R Z4262 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5736 u124 124),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2131,(R (R Z6805 u68 68) u88 88),Z2131,Z2131⟩,⟨Z3086,(R Z7310 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z328 79),(R Z4899 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1301,Z6063,Z1301,Z1301⟩,⟨(R u38 Z2350 38),Z6934,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3351,(R Z7523 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z630 15),Z5262,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1497,(R Z6359 u88 88),Z1497,Z1497⟩,⟨(R u49 Z2548 49),(R Z7070 u10 10),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3620,(R Z7657 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5371 u22 22) u86 86) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),Z6671,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2834 127),(R Z7172 u10 10),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4686 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R (R Z5837 u124 124) u126 126),Z1129,Z1129⟩,⟨Z2168,(R Z6830 u68 68),Z2168,Z2168⟩,⟨Z3194,(R Z7367 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z367,(R (R Z5077 u22 22) u86 86),Z367,Z367⟩,⟨Z1381,(R (R Z6114 u10 10) u88 88),Z1381,Z1381⟩,⟨(R u38 Z2368 38),(R Z6968 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3451,(R (R Z7554 u88 88) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z695,(R Z5306 u126 126),Z695,Z695⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z6438 u116 116),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2610 49),(R Z7096 u10 10),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3683,(R Z7702 u116 116),Z3683,Z3683⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5404 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1930 38),(R Z6719 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2883 u40 40),(R Z7206 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3880⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4780,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1189,(R Z5869 u124 124),Z1189,Z1189⟩,⟨Z2229,(R (R Z6878 u68 68) u116 116),Z2229,Z2229⟩,⟨(R u127 Z3252 127),Z7434,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5127,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1406 12),(R Z6163 u10 10),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6993,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3498,Z7587,Z3498,Z3498⟩⟩,⟨⟨Z717,(R (R (R Z5326 u22 22) u86 86) u126 126),Z717,Z717⟩,⟨Z1628,(R Z6523 u116 116),Z1628,Z1628⟩,⟨Z2700,(R Z7116 u10 10),Z2700,Z2700⟩,⟨Z3741,Z7755,Z3741,Z3741⟩⟩,⟨⟨Z941,Z5484,Z941,Z941⟩,⟨(R Z2002 u40 40),(R (R Z6746 u10 10) u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z7226,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨Z244,Z4809,Z244,Z244⟩,⟨Z1241,(R Z6014 u68 68),Z1241,Z1241⟩,⟨Z2295,(R Z6899 u10 10),Z2295,Z2295⟩,⟨(R u63 Z3273 63),(R (R Z7498 u88 88) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z512,(R (R Z5201 u22 22) u86 86),Z512,Z512⟩,⟨Z1452,Z6227,Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R Z7035 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3563,Z7611,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5349 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6591 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,(R Z7141 u10 10),Z2755,Z2755⟩,⟨Z3794,(R Z7805 u116 116),Z3794,Z3794⟩⟩,⟨⟨Z974,(R Z5568 u90 90),Z974,Z974⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6778 u68 68),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),Z7256,(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩,(R (R Z4272 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4297 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z982,(R (R Z5585 u90 90) u126 126),Z982,Z982⟩,⟨Z2107,(R Z6791 u68 68),Z2107,Z2107⟩,⟨Z3018,Z7270,Z3018,Z3018⟩⟩,⟨⟨Z284,Z4855,Z284,Z284⟩,⟨(R Z1283 u90 90),(R Z6022 u68 68),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2327,Z6906,Z2327,Z2327⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7508 u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5206 u22 22) u86 86) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,Z6242,Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z7042 u10 10),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3579,Z7629,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5356 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1752 100),Z6615,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z7149 u10 10) u116 116),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3810,Z7817,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4466 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),(R Z5748 u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2137 44),(R Z6814 u68 68),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3125 63),Z7330,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5059 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1314 u10 10),(R Z6089 u116 116),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u38 Z2357 38),(R Z6949 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3378,(R Z7531 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z647 79),Z5285,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,(R (R Z6391 u88 88) u116 116),Z1504,Z1504⟩,⟨(R u113 Z2573 113),(R (R Z7083 u10 10) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3641,Z7683,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5393 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R Z6703 u116 116),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),Z7180,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4722 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R Z5849 u126 126),Z1167,Z1167⟩,⟨Z2179,(R Z6837 u68 68),Z2179,Z2179⟩,⟨Z3199,(R Z7396 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z5084 u22 22) u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1392,(R Z6123 u10 10),Z1392,Z1392⟩,⟨Z2387,Z6978,Z2387,Z2387⟩,⟨Z3460,(R Z7563 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z705,(R Z5311 u126 126),Z705,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6447,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R Z7103 u10 10),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3699,(R Z7727 u116 116),Z3699,Z3699⟩⟩,⟨⟨Z888,(R (R Z5409 u22 22) u86 86),Z888,Z888⟩,⟨(R u38 Z1941 38),(R Z6729 u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7213 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4786 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1200,(R (R Z5959 u10 10) u68 68),Z1200,Z1200⟩,⟨(R Z2238 u108 108),(R Z6883 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3259 127),Z7452,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5177 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u12 Z1411 12),Z6182,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u104 Z2495 104),(R Z7006 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3517,(R Z7594 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z722,(R (R (R Z5333 u22 22) u86 86) u90 90),Z722,Z722⟩,⟨Z1645,Z6555,Z1645,Z1645⟩,⟨(R u113 Z2727 113),(R Z7122 u10 10),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3759,Z7765,Z3759,Z3759⟩⟩,⟨⟨Z960,Z5503,Z960,Z960⟩,⟨(R u104 Z2013 104),(R Z6753 u68 68),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2972,Z7237,Z2972,Z2972⟩,Z4237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4301 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5661 u124 124),Z986,Z986⟩,⟨Z2112,(R (R Z6796 u68 68) u88 88),Z2112,Z2112⟩,⟨(R u127 Z3056 127),Z7289,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4887 u124 124),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1289,(R Z6030 u10 10),Z1289,Z1289⟩,⟨Z2338,(R Z6914 u116 116),Z2338,Z2338⟩,⟨Z3320,(R Z7512 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z562 u76 76),(R Z5227 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1481,Z6286,Z1481,Z1481⟩,⟨Z2541,(R Z7051 u10 10),Z2541,Z2541⟩,⟨Z3613,(R Z7640 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R (R Z5362 u22 22) u86 86) u126 126),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1765,Z6623,Z1765,Z1765⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R Z7160 u10 10) u116 116),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,⟨Z3826,(R Z7849 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4546 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R Z5822 u126 126),Z1063,Z1063⟩,⟨Z2142,(R Z6819 u68 68),Z2142,Z2142⟩,⟨(R u63 Z3140 63),Z7345,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z349,Z5069,Z349,Z349⟩,⟨Z1364,Z6095,Z1364,Z1364⟩,⟨Z2361,(R Z6955 u88 88),Z2361,Z2361⟩,⟨Z3397,(R Z7537 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),Z5295,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,Z6407,Z1512,Z1512⟩,⟨(R u113 Z2577 113),(R (R Z7087 u10 10) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3649,Z7687,Z3649,Z3649⟩⟩,⟨⟨Z811,(R (R Z5397 u22 22) u86 86),Z811,Z811⟩,⟨Z1917,Z6711,Z1917,Z1917⟩,⟨Z2855,Z7198,Z2855,Z2855⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),(R Z5858 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2183 u108 108),(R (R Z6845 u68 68) u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3234 63),(R Z7409 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z420 1),Z5094,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u12 Z1397 12),(R Z6139 u10 10),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2400 u102 102) u126 126),Z6982,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3467,Z7567,Z3467,Z3467⟩⟩,⟨⟨Z709,(R (R Z5316 u22 22) u86 86),Z709,Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6478,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2665,(R Z7107 u10 10),Z2665,Z2665⟩,⟨Z3725,(R Z7731 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R (R Z5413 u22 22) u86 86) u124 124),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R u38 Z1947 38) u40 40),(R (R (R Z6734 u10 10) u68 68) u88 88),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u49 Z2932 49),Z7217,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z3988 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4792 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1204 u22 22),(R Z5978 u68 68),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2248 44),(R Z6889 u10 10),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3265 63),Z7484,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z503,(R (R Z5192 u124 124) u126 126),Z503,Z503⟩,⟨(R (R Z1441 u76 76) u90 90),Z6198,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),Z7015,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3536,Z7599,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5338 u22 22) u86 86) u90 90) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1656 u88 88),Z6567,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2738 113),(R Z7127 u10 10),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3763,(R Z7773 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z966,(R Z5514 u90 90),Z966,Z966⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6762 u68 68),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2981,(R Z7245 u116 116),Z2981,Z2981⟩,(R Z4250 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4305 u22 22) u86 86) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R (R Z5707 u124 124) u126 126),Z990,Z990⟩,⟨Z2121,(R (R Z6802 u68 68) u88 88),Z2121,Z2121⟩,⟨(R u127 Z3063 127),Z7296,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4894,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1295,Z6051,Z1295,Z1295⟩,⟨Z2345,(R Z6929 u116 116),Z2345,Z2345⟩,⟨Z3326,(R (R Z7519 u88 88) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z618,Z5236,Z618,Z618⟩,⟨Z1494,Z6311,Z1494,Z1494⟩,⟨(R u49 Z2545 49),(R Z7066 u10 10),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3617,Z7648,Z3617,Z3617⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5368 u22 22) u86 86),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1789 u36 36),(R Z6663 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2814 63),(R Z7169 u10 10),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u86 86),(R Z5827 u126 126),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2150 44),(R Z6827 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3165 127),(R Z7359 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z359,(R (R (R Z5074 u22 22) u86 86) u90 90),Z359,Z359⟩,⟨Z1371,(R Z6106 u10 10),Z1371,Z1371⟩,⟨(R u38 Z2365 38),Z6960,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3433,(R Z7544 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z692 u10 10),Z5300,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1526 u22 22),Z6414,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2597 49),(R (R Z7093 u10 10) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3672,Z7695,Z3672,Z3672⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5401 u22 22) u86 86) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),(R Z6716 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2874,(R Z7203 u88 88),Z2874,Z2874⟩,Z3877⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4777,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1181,(R Z5864 u124 124),Z1181,Z1181⟩,⟨(R Z2188 u108 108),(R Z6859 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3248 127),Z7422,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z429 u10 10),(R Z5110 u90 90),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1401,(R Z6155 u10 10),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6989 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3493,Z7584,Z3493,Z3493⟩⟩,⟨⟨Z714,(R (R Z5323 u22 22) u86 86),Z714,Z714⟩,⟨Z1606,Z6495,Z1606,Z1606⟩,⟨(R Z2671 u36 36),(R Z7112 u10 10),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3733,(R Z7745 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z922,(R (R (R (R Z5417 u22 22) u86 86) u124 124) u126 126),Z922,Z922⟩,⟨(R Z1998 u40 40),(R (R Z6738 u10 10) u68 68),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2947 113),Z7223,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4796 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R Z5995 u68 68),Z1236,Z1236⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6893 u10 10),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u63 Z3269 63),(R Z7490 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5196 u22 22) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u124 124),Z6219,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2525 113),Z7032,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3547,Z7608,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5345 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6586,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7134 u10 10) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3773,(R Z7794 u116 116),Z3773,Z3773⟩⟩,⟨⟨Z971,(R Z5535 u90 90),Z971,Z971⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6769 u68 68),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2989,Z7253,Z2989,Z2989⟩,(R (R Z4266 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4310 u22 22) u86 86) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z5737 u126 126),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2133,(R Z6808 u68 68),Z2133,Z2133⟩,⟨(R u44 Z3087 44),(R (R Z7317 u88 88) u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4900 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1303,Z6067,Z1303,Z1303⟩,⟨Z2351,(R Z6943 u116 116),Z2351,Z2351⟩,⟨Z3352,(R Z7527 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z632 15),Z5263,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1499,(R Z6362 u88 88),Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R Z7071 u10 10),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3632,Z7663,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5372 u22 22) u86 86) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1799 100),(R Z6690 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2837 127),(R Z7174 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3847⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4698,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1130,Z5839,Z1130,Z1130⟩,⟨Z2169,(R Z6831 u68 68),Z2169,Z2169⟩,⟨Z3195,Z7375,Z3195,Z3195⟩⟩,⟨⟨Z370,(R (R Z5080 u22 22) u86 86),Z370,Z370⟩,⟨Z1382,(R Z6117 u10 10),Z1382,Z1382⟩,⟨Z2371,Z6969,Z2371,Z2371⟩,⟨Z3452,(R Z7555 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z696 u10 10),Z5307,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z6439 u116 116),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2632 113),(R Z7097 u10 10),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3684,Z7708,Z3684,Z3684⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5405 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1931 38),(R Z6720 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2884 u40 40),(R Z7207 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3881⟩⟩,⟨⟨⟨Z194,Z4781,Z194,Z194⟩,⟨Z1190,(R (R Z5871 u124 124) u126 126),Z1190,Z1190⟩,⟨Z2230,(R Z6879 u68 68),Z2230,Z2230⟩,⟨(R u127 Z3253 127),Z7440,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5136 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R Z6166 u10 10),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6997,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3500,Z7588,Z3500,Z3500⟩⟩,⟨⟨Z718,(R (R (R Z5327 u22 22) u86 86) u90 90),Z718,Z718⟩,⟨Z1629,Z6535,Z1629,Z1629⟩,⟨(R u49 Z2705 49),(R Z7117 u10 10),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3742,(R Z7756 u116 116),Z3742,Z3742⟩⟩,⟨⟨Z948,(R Z5487 u126 126),Z948,Z948⟩,⟨(R u104 Z2004 104),(R (R Z6747 u10 10) u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z7227,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4146⟩⟩,⟨⟨⟨Z247,Z4810,Z247,Z247⟩,⟨Z1242,(R Z6015 u68 68),Z1242,Z1242⟩,⟨Z2300,(R Z6900 u10 10),Z2300,Z2300⟩,⟨(R u63 Z3274 63),(R Z7499 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5202 u22 22) u86 86),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1464,Z6230,Z1464,Z1464⟩,⟨(R u113 Z2529 113),Z7036,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3566,Z7619,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5350 u22 22) u86 86) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6595,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2761 38),(R (R Z7142 u10 10) u116 116),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3795,(R Z7812 u116 116),Z3795,Z3795⟩⟩,⟨⟨Z976,(R (R Z5571 u90 90) u126 126),Z976,Z976⟩,⟨Z2083,(R Z6782 u68 68),Z2083,Z2083⟩,⟨(R (R (R Z3014 u90 90) u124 124) u126 126),Z7261,(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R (R Z3014 u90 90) u124 124) u126 126)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28505 ok28505)
