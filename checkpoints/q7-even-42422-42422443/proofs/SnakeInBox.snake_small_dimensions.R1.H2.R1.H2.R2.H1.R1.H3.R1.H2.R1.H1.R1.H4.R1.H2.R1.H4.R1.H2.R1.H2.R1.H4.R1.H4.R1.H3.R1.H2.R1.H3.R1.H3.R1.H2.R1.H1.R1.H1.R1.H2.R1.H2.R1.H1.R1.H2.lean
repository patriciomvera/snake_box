import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s28292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955829489692) (lf 57349) (lf 57349)) (node (lf 164929563033612) (lf 7379517383576880857140) (lf 164929563033612) (lf 164929563033612)) (node (lf 1089988771729391762) (lf 105015306289202) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 97860293378084) (lf 16577650871) (lf 16577650871))) (node (node (lf 13490004101) (lf 1080969474624847936) (lf 13490004101) (lf 13490004101)) (node (lf 65424633159703) (lf 9150666024534118629430) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570696) (lf 852063) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8657838145) (lf 1062940778773151782) (lf 8657838145) (lf 8657838145))) (node (node (lf 10182981046450943836164) (lf 963870381587218448) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 565315) (lf 8265123239698251857992) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1062926485121302540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 13154877508) (lf 3391803) (lf 3391803))) (node (node (lf 1319063) (lf 7527136358968959959068) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 909832137485139980) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 129749620129812) (lf 7584210991) (lf 7584210991)) (node (lf 3260771) (lf 9003074076237361938520) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1335431) (lf 1116999920441557020) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 900818887158333492) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 122608834625592) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905708437720) (lf 118759872987172) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1155085) (lf 1080977171206242382) (lf 1155085) (lf 1155085)) (node (lf 1405158271937331252) (lf 7600959383852160712768) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6107602973) (lf 846753704886501384) (lf 6107602973) (lf 6107602973)) (node (lf 3178761) (lf 8707746001783609655338) (lf 3178761) (lf 3178761))) (node (node (lf 12282159239) (lf 918844280247222288) (lf 12282159239) (lf 12282159239)) (node (lf 125907571875973) (lf 9150666036628746534988) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 7231889365801174908940) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 134153036005480) (lf 3293509) (lf 3293509))) (node (node (lf 6509830173) (lf 8855355975473992138780) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 122609103093780) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792662171752) (lf 1098976173398310932) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195253))) (node (node (node (lf 4630814725) (lf 927840490224205876) (lf 4630814725) (lf 4630814725)) (node (lf 133603213615283) (lf 1116991671688134708) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441649815) (lf 14966882372) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056879) (lf 1062958370958917668) (lf 1056879) (lf 1056879))) (node (node (lf 1140973579) (lf 1008926174237950042) (lf 1140973579) (lf 1140973579)) (node (lf 138001260044443) (lf 8855365002464456196160) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 7453250292487068925960) (lf 778331) (lf 778331)) (node (lf 3490077) (lf 107764085456946) (lf 3490077) (lf 3490077))) (node (node (lf 10537361547) (lf 136347495596048) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 9150666042126304673878) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 12617613324) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 1062957271447568452) (lf 3359055) (lf 3359055))) (node (node (lf 1400995) (lf 9150593952646429409308) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 108864469516324) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880243) (lf 13288128532) (lf 16577880243) (lf 16577880243)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 1008913531397734458) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 8265006136212335362102) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287332425) (lf 1099000917913403462) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023663) (lf 846770199574429734) (lf 2023663) (lf 2023663))) (node (node (lf 1204243) (lf 95663149137936) (lf 1204243) (lf 1204243)) (node (lf 516155) (lf 918844280784126024) (lf 516155) (lf 516155)) (node (lf 942183) (lf 111059801817096) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 13153894456) (lf 3359023) (lf 3359023))) (node (node (lf 87971467575436) (lf 7379508363183486566428) (lf 87971467575436) (lf 87971467575436)) (node (lf 57729259986953) (lf 945860934235734024) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 9396092940) (lf 7315742797) (lf 7315742797)) (node (lf 3277145) (lf 118761349382226) (lf 3277145) (lf 3277145))) (node (node (lf 1360008) (lf 9150449847353957941294) (lf 1360008) (lf 1360008)) (node (lf 131405532684431) (lf 12819152934) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117027414004498612) (lf 1062968266563715092) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 105564055535632)))) (node (node (node (node (lf 155655) (lf 864780749122306076) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 8264979113515059462196) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 891817741525762098) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077753) (lf 972875381952888868) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5033271307) (lf 927851487487967304) (lf 5033271307) (lf 5033271307)) (node (lf 100617327796375) (lf 8265006138411358617658) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 15839518828) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248952545) (lf 103365501976618) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182981059645553156100) (lf 927843783054671888) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1614019) (lf 9150593976835685220424) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 103363488546828) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 1098986073835339844) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 7600959364060951412764) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 1004418175020449804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 91266444738580) (lf 16175194343) (lf 16175194343)) (lf 3211625))) (node (node (node (lf 1335443) (lf 864786796906020910) (lf 1335443) (lf 1335443)) (node (lf 16174817455) (lf 8855337974269622157364) (lf 16174817455) (lf 16174817455)) (node (lf 5704818709) (lf 122609640030264) (lf 5704818709) (lf 5704818709)) (node (lf 1007707) (lf 891820483057057828) (lf 1007707) (lf 1007707))) (node (node (lf 5167521805) (lf 119857706909780) (lf 5167521805) (lf 5167521805)) (node (lf 11584834533905444192282) (lf 8265042170506912530496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794709) (lf 74769206771720) (lf 794709) (lf 794709)) (node (lf 3326217) (lf 11409358890) (lf 3326217) (lf 3326217))) (node (node (lf 14563942537) (lf 1008916274136809488) (lf 14563942537) (lf 14563942537)) (node (lf 8412634141899923931268) (lf 8855401038958056620110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 9002776796880513089548) (lf 16040911047) (lf 16040911047)) (node (lf 3227975) (lf 115461874925636) (lf 3227975) (lf 3227975))) (node (node (lf 1319069) (lf 8043708243428550230044) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 12818645012) (lf 1679437) (lf 1679437)) (node (lf 16175194349) (lf 115454224302100) (lf 16175194349) (lf 16175194349)) (lf 3252619))) (node (node (node (lf 107761535877253) (lf 837769597188259894) (lf 107761535877253) (lf 107761535877253)) (node (lf 133602945163411) (lf 8855419039062914973748) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116066455) (lf 107764958167108) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007711) (lf 14496235556) (lf 1007711) (lf 1007711))) (node (node (lf 11745222795) (lf 1080987066810892384) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150619963546) (lf 1008911876090396736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 9127264264) (lf 1827035) (lf 1827035)) (node (lf 3490079) (lf 11946229810) (lf 3490079) (lf 3490079))) (node (node (lf 14698111123) (lf 1080983764853276688) (lf 14698111123) (lf 14698111123)) (node (lf 127007486173319) (lf 860264503768612872) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040960235) (lf 1098981672567603212) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 115462009143366) (lf 3539279) (lf 3539279))) (node (node (lf 30239724199943) (lf 7379508373079091216430) (lf 30239724199943) (lf 30239724199943)) (node (lf 129756131049668) (lf 516132) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007157) (lf 1062958370958917652) (lf 2007157) (lf 2007157)) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 918839888039215168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864341) (lf 900819986669961270) (lf 64325255864341) (lf 64325255864341)) (node (lf 103972048137830297584173128) (lf 1004418179181199434) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1958079) (lf 107763280150566) (lf 1958079) (lf 1958079))) (node (node (lf 5570207763) (lf 864790088797028368) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 8855355999663247949896) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 9127657480) (lf 1925349) (lf 1925349)) (node (lf 3195187) (lf 13288128568) (lf 3195187) (lf 3195187))) (node (node (lf 103364831715468) (lf 8043591149838238384156) (lf 103364831715468) (lf 103364831715468)) (node (lf 57730333745161) (lf 1062954524547579912) (lf 57730333745161) (lf 57730333745161)) (node (lf 893005) (lf 8707836057283482812428) (lf 893005) (lf 893005)) (node (lf 3277149) (lf 14496366680) (lf 3277149) (lf 3277149))) (node (node (lf 129205167055019) (lf 9150485876150976970798) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 860285396771553322) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147479) (lf 765703198936973348) (lf 8121147479) (lf 8121147479)) (lf 113260637044752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927831143905607708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 7600923348458071916596) (lf 11745452199) (lf 11745452199)) (node (lf 7852433491) (lf 11946156082) (lf 7852433491) (lf 7852433491)) (node (lf 113643749955258445950943320) (lf 107756703383588) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11476770955) (lf 1080973874818842696) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220161190) (lf 927843783457488954) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1126021967331868826) (lf 115461539561554) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162371) (lf 1098971775351849002) (lf 3162371) (lf 3162371))) (node (node (lf 5838659591) (lf 1116994970222805008) (lf 5838659591) (lf 5838659591)) (node (lf 1613893) (lf 1008918473160163404) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 76972793561100) (lf 7315693605) (lf 7315693605)) (node (lf 3473729) (lf 1540200) (lf 3473729) (lf 3473729))) (node (node (lf 1237135) (lf 8265042150715703230492) (lf 1237135) (lf 1237135)) (node (lf 120410416455883) (lf 12818087956) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 891806189405683732) (lf 16040943791) (lf 16040943791)) (lf 3375473))) (node (node (node (lf 1409359877) (lf 95668451049518) (lf 1409359877) (lf 1409359877)) (node (lf 32439284441139) (lf 9150503893848021368884) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 134153237332024) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 972885277557686308) (lf 16846315707) (lf 16846315707))) (node (node (lf 112710479093893) (lf 123151745450051) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916399648939) (lf 918839882737614912) (lf 103916399648939) (lf 103916399648939)) (node (lf 794653) (lf 9126969352) (lf 794653) (lf 794653)) (node (lf 3457297) (lf 8707836073776157229098) (lf 3457297) (lf 3457297))) (node (node (lf 14496743560) (lf 113255335444496) (lf 14496743560) (lf 14496743560)) (node (lf 47834058006599) (lf 1117010363385823316) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 103363488710668) (lf 15503777959) (lf 15503777959)) (node (lf 3424585) (lf 134153572876356) (lf 3424585) (lf 3424585))) (node (node (lf 1843361) (lf 1008892084881096732) (lf 1843361) (lf 1843361)) (node (lf 7315497035) (lf 105014769303588) (lf 7315497035) (lf 7315497035)) (node (lf 7852679251) (lf 115461338054676) (lf 7852679251) (lf 7852679251)) (lf 3449251))) (node (node (node (lf 2617319431) (lf 927848737836482614) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 9150666023434607001652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 13289119814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 1062964968028782628) (lf 2105595) (lf 2105595))) (node (node (lf 13892968591) (lf 1117024662070427760) (lf 13892968591) (lf 13892968591)) (node (lf 103916399665309) (lf 8855401031261475225664) (lf 103916399665309) (lf 103916399665309)) (node (lf 12987084341976450662432) (lf 12617580552) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3309861) (lf 1098976173398753330) (lf 3309861) (lf 3309861))) (node (node (lf 1286173) (lf 1117024657037197328) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 860285394489851912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 882782499758440460) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 134153707094086) (lf 3277139) (lf 3277139))) (node (node (lf 12282355879) (lf 7084369475098456277038) (lf 12282355879) (lf 12282355879)) (node (lf 129756131000460) (lf 115461539381284) (lf 129756131000460) (lf 129756131000460)) (node (lf 66528305913909) (lf 851988) (lf 66528305913909) (lf 66528305913909)) (lf 89620667195420))) (node (node (node (lf 9740205138888510980100) (lf 105564055699520) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702859460787) (lf 918834385179476022) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101272279) (lf 1098989372571549770) (lf 15101272279) (lf 15101272279)) (node (lf 1056881) (lf 111061815083046) (lf 1056881) (lf 1056881))) (node (node (lf 14161207443) (lf 98961684070416) (lf 14161207443) (lf 14161207443)) (node (lf 1441187619047669792) (lf 963880277192114248) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925351) (lf 1062924286098735112) (lf 1925351) (lf 1925351)) (node (lf 3408183) (lf 14496235576) (lf 3408183) (lf 3408183))) (node (node (lf 778273) (lf 7379517370382741323804) (lf 778273) (lf 778273)) (node (lf 119310502125705) (lf 122604942032908) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957302051044) (lf 93461307228180) (lf 131957302051044) (lf 131957302051044)) (node (lf 3408225) (lf 16375513192) (lf 3408225) (lf 3408225))) (node (node (lf 1053944579064422562) (lf 981880382318870574) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 47834460741651) (lf 1004413778987139114) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130803) (lf 801734195516096548) (lf 16712130803) (lf 16712130803)) (lf 117660831105040)))) (node (node (node (node (lf 1335429) (lf 981891931620196380) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 8855301945472603127860) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158293) (lf 12819333176) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 129749620293668) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11476885643) (lf 1117004870861127756) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558581) (lf 1116994970223018042) (lf 35737953558581) (lf 35737953558581)) (node (lf 794715) (lf 1099008064269221996) (lf 794715) (lf 794715)) (node (lf 3285391) (lf 1062952877561839658) (lf 3285391) (lf 3285391))) (node (node (lf 1499287) (lf 963875879145439248) (lf 1499287) (lf 1499287)) (node (lf 97926681115941660810297348) (lf 9150548943038434689100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 7969741114352389636108) (lf 16443613413) (lf 16443613413)) (node (lf 3178821) (lf 118759873118296) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627507527822) (lf 918820091528314908) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410282221707) (lf 12818251796) (lf 120410282221707) (lf 120410282221707)) (node (lf 8855513644349823500462) (lf 882803388063301652) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 1008913530592428078) (lf 2483134469) (lf 2483134469)) (node (lf 102816619602099) (lf 9150512901047276126260) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 891820491177246788) (lf 119311441748167) (lf 119311441748167)) (node (lf 1130536563082215610) (lf 909835981346619428) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 112160656171146) (lf 136352529055828) (lf 112160656171146) (lf 112160656171146)) (node (lf 138001394393259) (lf 8855355995265201438784) (lf 138001394393259) (lf 138001394393259)) (node (lf 630813) (lf 882780298319003656) (lf 630813) (lf 630813)) (node (lf 3195157) (lf 1062947375842525234) (lf 3195157) (lf 3195157))) (node (node (lf 3959660571) (lf 117653516222480) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821732469624815622) (lf 1117015860944044116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 972854491232010252) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244363) (lf 9002956971651933814852) (lf 3244363) (lf 3244363))) (node (node (lf 319523) (lf 8265105201110486532124) (lf 319523) (lf 319523)) (node (lf 5167947789) (lf 14965735460) (lf 5167947789) (lf 5167947789)) (node (lf 16846332147) (lf 972885277557686292) (lf 16846332147) (lf 16846332147)) (lf 3187075))) (node (node (node (lf 10134560903) (lf 864793393975787578) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 7379562420672666271798) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882133) (lf 1004418178912763974) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105535) (lf 1098997064119549988) (lf 2105535) (lf 2105535))) (node (node (lf 1224988445433233416) (lf 918820090991050768) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105565801365660) (lf 9150566950839874437184) (lf 105565801365660) (lf 105565801365660)) (node (lf 1153045214564909216) (lf 7305793433487435923464) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309863) (lf 12617318456) (lf 3309863) (lf 3309863))) (node (node (lf 10477894764999764770828) (lf 783712102706954268) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 57729259987013) (lf 909832137216704520) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 891789699013197836) (lf 15772246187) (lf 15772246187)) (node (lf 3473751) (lf 13556842570) (lf 3473751) (lf 3473751))) (node (node (lf 15503646887) (lf 8264979110216524578862) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339913230) (lf 129757338239012) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641205941) (lf 115455700910100) (lf 136905641205941) (lf 136905641205941)) (lf 95668450738192))) (node (node (node (lf 1122439) (lf 981890282822516800) (lf 1122439) (lf 1122439)) (node (lf 16376045746) (lf 1080963973643927606) (lf 16376045746) (lf 16376045746)) (node (lf 136904298930377) (lf 14966997074) (lf 136904298930377) (lf 136904298930377)) (node (lf 8658034785) (lf 129753513033766) (lf 8658034785) (lf 8658034785))) (node (node (lf 945853788618670227) (lf 1116991671687872528) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953559201) (lf 1117002666804412488) (lf 12953559201) (lf 12953559201)) (node (lf 1925315) (lf 103363488415756) (lf 1925315) (lf 1925315)) (node (lf 3211577) (lf 1098993765584617528) (lf 3211577) (lf 3211577))) (node (node (lf 778263) (lf 7379535384781250838556) (lf 778263) (lf 778263)) (node (lf 110514207752328) (lf 105015978065932) (lf 110514207752328) (lf 110514207752328)) (node (lf 131957302001868) (lf 294932) (lf 131957302001868) (lf 131957302001868)) (node (lf 3514795) (lf 1062964968028962898) (lf 3514795) (lf 3514795))) (node (node (lf 2885984269) (lf 8855446057362144362542) (lf 2885984269) (lf 2885984269)) (node (lf 120410953375891) (lf 105014769811498) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 11408850980) (lf 16577880279) (lf 16577880279)) (lf 123158389325840))))) (node (node (node (node (node (lf 155653) (lf 810737553593761820) (lf 155653) (lf 155653)) (node (lf 164933992267812) (lf 8264961099116549947444) (lf 164933992267812) (lf 164933992267812)) (node (lf 1089990970752647314) (lf 122607492333618) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 103366038798372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13490004101) (lf 1080971125838446656) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730989123407855654) (lf 7379562422871689527354) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 1826920) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 801734195918815274) (lf 17249018097) (lf 17249018097))) (node (node (lf 10182981059645553156114) (lf 1080963973643681808) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 581699) (lf 8855419050058031251528) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 747674506507878412) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 945863686504464452) (lf 3440955) (lf 3440955))) (node (node (lf 1319055) (lf 864776895999770652) (lf 1319055) (lf 1319055)) (node (lf 50033081294923) (lf 12818939916) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960495) (lf 134148203511828) (lf 7449960495) (lf 7449960495)) (node (lf 3309923) (lf 1099008059235991656) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1204363) (lf 810743601377476654) (lf 1204363) (lf 1204363)) (node (lf 8781505959233624260750) (lf 7896107282434980642868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1564728) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200477912) (lf 12617318436) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 15944059559941) (lf 1117005968225271886) (lf 15944059559941) (lf 15944059559941)) (node (lf 1405189058262908980) (lf 900825484228100160) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 745549) (lf 7231754255613330292744) (lf 745549) (lf 745549)) (node (lf 3211529) (lf 108863060230186) (lf 3211529) (lf 3211529))) (node (node (lf 14429642887) (lf 927851479636181008) (lf 14429642887) (lf 14429642887)) (node (lf 125907840311429) (lf 981897974504915022) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274567) (lf 93467883945996) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 108864805060676) (lf 3342661) (lf 3342661))) (node (node (lf 4362346513) (lf 9150503880653881835548) (lf 4362346513) (lf 4362346513)) (node (lf 8634004080183119200394) (lf 1564692) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723052) (lf 12616925204) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3277173))) (node (node (node (lf 9463472261) (lf 981883685752750132) (lf 9463472261) (lf 9463472261)) (node (lf 133602810945683) (lf 8265105214304626065460) (lf 133602810945683) (lf 133602810945683)) (node (lf 135804250415255) (lf 945863686705791044) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056863) (lf 13556596772) (lf 1056863) (lf 1056863))) (node (node (lf 3154255887) (lf 1008926176385433690) (lf 3154255887) (lf 3154255887)) (node (lf 7010609527555859234970) (lf 9150512907644345892928) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 93467615510536) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 7748515314347014651954) (lf 3359007) (lf 3359007))) (node (node (lf 12550643867) (lf 981902372551442448) (lf 12550643867) (lf 12550643867)) (node (lf 118210990497927) (lf 9150593986731289870426) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 972880883000999948) (lf 7315742795) (lf 7315742795)) (node (lf 3440975) (lf 1098986069003403332) (lf 3440975) (lf 3440975))) (node (node (lf 1466531) (lf 9150666010240467468316) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 122608834625572) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315731) (lf 945864778902454292) (lf 16846315731) (lf 16846315731)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 1080966176089964602) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 8855301946572114755638) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769429) (lf 13557555274) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023647) (lf 8707628905994274553894) (lf 2023647) (lf 2023647))) (node (node (lf 1543675923) (lf 1008901980485435408) (lf 1543675923) (lf 1543675923)) (node (lf 516151) (lf 7896125307828606435400) (lf 516151) (lf 516151)) (node (lf 942187) (lf 7748542312855034740744) (lf 942187) (lf 942187)) (node (lf 3408175) (lf 945863679390810168) (lf 3408175) (lf 3408175))) (node (node (lf 103364831715482) (lf 7527082315773431414812) (lf 103364831715482) (lf 103364831715482)) (node (lf 57730333745221) (lf 972882532000006152) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584194637) (lf 129751768203276) (lf 7584194637) (lf 7584194637)) (node (lf 3293529) (lf 14093713490) (lf 3293529) (lf 3293529))) (node (node (lf 1400875) (lf 900815588623450158) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 11140849702) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 134706416615604) (lf 1098997064119549972) (lf 134706416615604) (lf 134706416615604)) (lf 107215269134352)))) (node (node (node (node (lf 286727) (lf 878307490923020316) (lf 286727) (lf 286727)) (node (lf 11142112669538808283150) (lf 9150422829054728552500) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610195) (lf 1004411580500721714) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305946681) (lf 1062947375842476068) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5033517067) (lf 109964249694280) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 900822185693216826) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 16376127604) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248952513) (lf 882798990016839722) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 102260219002896) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 9150666034429723279432) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 882782497342259212) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 13289095238) (lf 3375425) (lf 3375425))) (node (node (lf 1269903) (lf 900805693018800156) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 105012756545548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 1062940778772611092) (lf 16175194319) (lf 16175194319)) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 878307492130979886) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974465) (lf 918833285667848244) (lf 1974465) (lf 1974465)) (node (lf 7852433429) (lf 12818645048) (lf 7852433429) (lf 7852433429)) (node (lf 1007675) (lf 909834881834975268) (lf 1007675) (lf 1007675))) (node (node (lf 5167620109) (lf 119859854393428) (lf 5167620109) (lf 5167620109)) (node (lf 11585104751532957909034) (lf 8855337980866691924032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510256157) (lf 74770548949000) (lf 6510256157) (lf 6510256157)) (node (lf 3293453) (lf 129753781469226) (lf 3293453) (lf 3293453))) (node (node (lf 10738647176) (lf 1080973869248479248) (lf 10738647176) (lf 10738647176)) (node (lf 1026930679425286276) (lf 8855419053356566134862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 97865930522636) (lf 16040911015) (lf 16040911015)) (node (lf 3260743) (lf 118760409858116) (lf 3260743) (lf 3260743))) (node (node (lf 12953329821) (lf 8265069172313467502620) (lf 12953329821) (lf 12953329821)) (node (lf 5167996997) (lf 129755190755348) (lf 5167996997) (lf 5167996997)) (node (lf 17248952557) (lf 129749620293652) (lf 17248952557) (lf 17248952557)) (lf 3375481))) (node (node (node (lf 1105927) (lf 864791194952532022) (lf 1105927) (lf 1105927)) (node (lf 133603213598867) (lf 9150566944242804670516) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 1062972120760156228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974959) (lf 852004) (lf 974959) (lf 974959))) (node (node (lf 13892706443) (lf 1080987068958376032) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 1080969471202066496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 1098953083654176776) (lf 1827031) (lf 1827031)) (node (lf 3178789) (lf 129754318340146) (lf 3178789) (lf 3178789))) (node (node (lf 12550627467) (lf 1117012562409111568) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489772093634) (lf 105012487421960) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 7305793435686459179020) (lf 16846266603) (lf 16846266603)) (node (lf 3162451) (lf 118760544075846) (lf 3162451) (lf 3162451))) (node (node (lf 10847144912193109418018) (lf 810743596075876398) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 112713499443340) (lf 1564708) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528306159701) (lf 13556596756) (lf 66528306159701) (lf 66528306159701)) (lf 3383707))) (node (node (node (lf 1122313) (lf 918841539252813888) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 8265042165009354391606) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438565960) (lf 111063493050442) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445859000902036996286) (lf 8707745999584586399782) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3422773267) (lf 900818886352863248) (lf 3422773267) (lf 3422773267)) (node (lf 1564855) (lf 9150503904843137646664) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 129751499767816) (lf 1990885) (lf 1990885)) (node (lf 3277107) (lf 13556596792) (lf 3277107) (lf 3277107))) (node (node (lf 270363) (lf 8264952078723155656732) (lf 270363) (lf 270363)) (node (lf 12101532535098123534344) (lf 1098983321566609416) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 132507057873101) (lf 9002983962463372509196) (lf 132507057873101) (lf 132507057873101)) (node (lf 3293533) (lf 129756868477016) (lf 3293533) (lf 3293533))) (node (node (lf 129204361715851) (lf 918829987132964910) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 122606955462698) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 882796790993436708) (lf 8121147447) (lf 8121147447)) (lf 113262784528400)))) (node (node (node (node (lf 1106053) (lf 89620667334684) (lf 1106053) (lf 1106053)) (node (lf 11745452175) (lf 864790090139303988) (lf 11745452175) (lf 11745452175)) (node (lf 5704933397) (lf 945860937054306354) (lf 5704933397) (lf 5704933397)) (node (lf 113643749955258445950943288) (lf 458788) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624254603) (lf 1117002671837872200) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974220161174) (lf 981886979388637242) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1126021967331803290) (lf 1062964973599031378) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3187075) (lf 882808892466692138) (lf 3187075) (lf 3187075))) (node (node (lf 5838921751) (lf 900825483422728208) (lf 5838921751) (lf 5838921751)) (node (lf 46734412161093) (lf 1080976068271833164) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1098955282677268492) (lf 7852564549) (lf 7852564549)) (node (lf 3506497) (lf 15839232108) (lf 3506497) (lf 3506497))) (node (node (lf 1564823) (lf 8855337961075482624028) (lf 1564823) (lf 1564823)) (node (lf 129206509478091) (lf 122606686879764) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 11408850964) (lf 16040911055) (lf 16040911055)) (lf 3408241))) (node (node (node (lf 2483101701) (lf 107214061338670) (lf 2483101701) (lf 2483101701)) (node (lf 92484965266054652776169490) (lf 927840484922605620) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038939215151174) (lf 107764958855236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846250203) (lf 107759119400996) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771370446980) (lf 123158389325908) (lf 85771370446980) (lf 85771370446980)) (node (lf 103916399648923) (lf 7896125303430559924288) (lf 103916399648923) (lf 103916399648923)) (node (lf 696397) (lf 1062924286098046984) (lf 696397) (lf 696397)) (node (lf 3490065) (lf 1062942977796407338) (lf 3490065) (lf 3490065))) (node (node (lf 118757994446984) (lf 963883575726948368) (lf 118757994446984) (lf 118757994446984)) (node (lf 98531217821735768226848834) (lf 1008926169741606996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1108016365720617126) (lf 882782497342423052) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490121) (lf 7969939303522319876164) (lf 3490121) (lf 3490121))) (node (node (lf 15101075617) (lf 1080949679992766492) (lf 15101075617) (lf 15101075617)) (node (lf 5167996941) (lf 105015306240036) (lf 5167996941) (lf 5167996941)) (node (lf 7852679219) (lf 891820483057057812) (lf 7852679219) (lf 7852679219)) (lf 3473785))) (node (node (node (lf 4764803079) (lf 981884785264377910) (lf 4764803079) (lf 4764803079)) (node (lf 8929061900174174208146) (lf 7084387493895012302902) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777753) (lf 13288333382) (lf 1777753) (lf 1777753)) (node (lf 2105591) (lf 1098993765584617508) (lf 2105591) (lf 2105591))) (node (node (lf 927837190347636870) (lf 810733698323546128) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 106115557138589) (lf 9150548936441364922432) (lf 106115557138589) (lf 106115557138589)) (node (lf 140752589668568) (lf 945859284968292360) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326245) (lf 107764756545592) (lf 3326245) (lf 3326245))) (node (node (lf 1946378261) (lf 6862972507520915324956) (lf 1946378261) (lf 1946378261)) (node (lf 8486466157489704943750) (lf 105012487716872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 8707745985290935238668) (lf 16040943787) (lf 16040943787)) (node (lf 3293523) (lf 1062958370959196230) (lf 3293523) (lf 3293523))) (node (node (lf 11745419399) (lf 819750795330633774) (lf 11745419399) (lf 11745419399)) (node (lf 1695823) (lf 122609640030244) (lf 1695823) (lf 1695823)) (node (lf 7852433461) (lf 15838576660) (lf 7852433461) (lf 7852433461)) (lf 107215269134371))) (node (node (node (lf 1188989884648439812) (lf 107215269298240) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12617949362) (lf 8855364996966898057270) (lf 12617949362) (lf 12617949362)) (node (lf 136903762043081) (lf 1099000918181838922) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056865) (lf 115459861659686) (lf 1056865) (lf 1056865))) (node (node (lf 12013756563) (lf 981883680853491728) (lf 12013756563) (lf 12013756563)) (node (lf 1441222253865320504) (lf 981894675970031688) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1990887) (lf 9003074032256896827400) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 852024) (lf 3424567) (lf 3424567))) (node (node (lf 221207) (lf 7527091322972686172188) (lf 221207) (lf 221207)) (node (lf 119310502109321) (lf 860280996711710732) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994218402152652) (lf 3758391316) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3440993) (lf 134156257230956) (lf 3440993) (lf 3440993))) (node (node (lf 1053937981793255562) (lf 1008901980485746734) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102157552558725185994768402) (lf 12819185706) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 93462246801444) (lf 16712130791) (lf 16712130791)) (lf 119857706909712)))) (node (node (node (node (lf 1597573) (lf 1008895937198424092) (lf 1597573) (lf 1597573)) (node (lf 16040452239) (lf 9150449850652492824628) (lf 16040452239) (lf 16040452239)) (node (lf 5973385285) (lf 14966816824) (lf 5973385285) (lf 5973385285)) (node (lf 141303956283609) (lf 134148203675684) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13624369291) (lf 113260637093966) (lf 13624369291) (lf 13624369291)) (node (lf 66524279136309) (lf 8855446063959214129210) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510305309) (lf 1099008066416705644) (lf 6510305309) (lf 6510305309)) (node (lf 3293443) (lf 107763548586026) (lf 3293443) (lf 3293443))) (node (node (lf 1761431) (lf 1008911876090232848) (lf 1761431) (lf 1761431)) (node (lf 97926681115943859833552900) (lf 8265123241897275113548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 8707610877302113878028) (lf 15906676933) (lf 15906676933)) (node (lf 3195205) (lf 1062968271932588120) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 7896125283639350624284) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 107764957872148) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 11945787412) (lf 1974385) (lf 1974385)) (lf 3506545))) (node (node (node (lf 4630618117) (lf 1080959579020197934) (lf 4630618117) (lf 4630618117)) (node (lf 100617462112403) (lf 981883680853753908) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415315) (lf 1004411581708681284) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056885) (lf 13288128548) (lf 1056885) (lf 1056885))) (node (node (lf 918820095354028164) (lf 1008923975214694486) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 102816351084699) (lf 927847081992372288) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839366270349736509468) (lf 9127100424) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3277077) (lf 1098976173398360114) (lf 3277077) (lf 3277077))) (node (node (lf 3959644171) (lf 119852807913488) (lf 3959644171) (lf 3959644171)) (node (lf 118211393167559) (lf 1117024657037197396) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757368004680) (lf 76972793724940) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260747) (lf 972885278631592004) (lf 3260747) (lf 3260747))) (node (node (lf 352291) (lf 8265123215508996046876) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 12819333156) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 107759119400980) (lf 16443662547) (lf 16443662547)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 878307492936286266) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 7600923349557583544374) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348809) (lf 108864469794886) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056439) (lf 129749620686884) (lf 2056439) (lf 2056439))) (node (node (lf 1224996691971784716) (lf 85767544340496) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 103916332548252) (lf 8855446067257749012544) (lf 103916332548252) (lf 103916332548252)) (node (lf 843877) (lf 107761266884616) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 129754989428792) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186381) (lf 8264925057125391384604) (lf 103914386186381) (lf 103914386186381)) (node (lf 40136939708425) (lf 12818907144) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 111060070252556) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 129755928952906) (lf 3490135) (lf 3490135))) (node (node (lf 15503515783) (lf 7379562416274619760686) (lf 15503515783) (lf 15503515783)) (node (lf 131405532717255) (lf 134153237332004) (lf 131405532717255) (lf 131405532717255)) (node (lf 136355885498596) (lf 1062964968028782612) (lf 136355885498596) (lf 136355885498596)) (lf 98966985670672))) (node (node (node (lf 13490004103) (lf 981891934036115520) (lf 13490004103) (lf 13490004103)) (node (lf 16376103093) (lf 1116992771199762486) (lf 16376103093) (lf 16376103093)) (node (lf 15101272265) (lf 14496292952) (lf 15101272265) (lf 15101272265)) (node (lf 8658034753) (lf 134151559610406) (lf 8658034753) (lf 8658034753))) (node (node (lf 29139004465171) (lf 864791188308672528) (lf 29139004465171) (lf 29139004465171)) (node (lf 17248559293) (lf 8265105225299742343240) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 882782497342128140) (lf 1925283) (lf 1925283)) (node (lf 3277113) (lf 129749620686904) (lf 3277113) (lf 3277113))) (node (node (lf 778255) (lf 7527109337371195686940) (lf 778255) (lf 778255)) (node (lf 972888033719779464) (lf 882810539720867852) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1957999) (lf 115454224138260) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 1098993765584797778) (lf 3539297) (lf 3539297))) (node (node (lf 7315218469) (lf 9150593962542034059310) (lf 7315218469) (lf 7315218469)) (node (lf 133605092909203) (lf 1062954526829281322) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 972870983906312228) (lf 16577880247) (lf 16577880247)) (lf 131952334995472))))) (node (node (node (node (node (lf 286725) (lf 819744752848519196) (lf 286725) (lf 286725)) (node (lf 164933992267788) (lf 8855256909476329340980) (lf 164933992267788) (lf 164933992267788)) (node (lf 8929206034056095482002) (lf 105015978377266) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 882803388063301668) (lf 2039929) (lf 2039929))) (node (node (lf 1646729) (lf 1116998271643877440) (lf 1646729) (lf 1646729)) (node (lf 93696104730989123407855638) (lf 7600923351756606799930) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107586635) (lf 15839256684) (lf 6107586635) (lf 6107586635)) (node (lf 17249018081) (lf 846774597889441834) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182981059645083369476) (lf 1116992771199516688) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 614467) (lf 9150566955237920948296) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 801717702841630732) (lf 7315726437) (lf 7315726437)) (node (lf 3473723) (lf 107764756840516) (lf 3473723) (lf 3473723))) (node (node (lf 1564833) (lf 8265006121918684200988) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 9396019212) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 882796790993436692) (lf 7449731119) (lf 7449731119)) (lf 3342691))) (node (node (node (lf 1335435) (lf 819750800632234030) (lf 1335435) (lf 1335435)) (node (lf 1581231) (lf 8043681235024925491252) (lf 1581231) (lf 1581231)) (node (lf 64327403610133) (lf 778296) (lf 64327403610133) (lf 64327403610133)) (node (lf 140754200461528) (lf 129754989428772) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1946296333) (lf 1117005970372755534) (lf 1946296333) (lf 1946296333)) (node (lf 1405189058732695604) (lf 7896107289032050409536) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 6107537437) (lf 7453115184498247565320) (lf 6107537437) (lf 6107537437)) (node (lf 3260681) (lf 115460130095146) (lf 3260681) (lf 3260681))) (node (node (lf 14429905047) (lf 109956800512016) (lf 14429905047) (lf 14429905047)) (node (lf 1026932878649893058) (lf 1008919572671791182) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274535) (lf 7969759128750899150860) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 7748524331441874059332) (lf 3162439) (lf 3162439))) (node (node (lf 6509830161) (lf 927827290783072284) (lf 6509830161) (lf 6509830161)) (node (lf 8634058123378647646346) (lf 778260) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723048) (lf 107756703383572) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309941))) (node (node (node (lf 13221568645) (lf 1008905283517022260) (lf 13221568645) (lf 13221568645)) (node (lf 102816619585683) (lf 8855401024664405458996) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 1004418178778546244) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007735) (lf 1062960569982205988) (lf 1007735) (lf 1007735))) (node (node (lf 5301739535) (lf 1117012565295038554) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150620029098) (lf 963875879145603136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 7453286321284087955464) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 8707746006181656166450) (lf 3440927) (lf 3440927))) (node (node (lf 14698127515) (lf 1117010363385823248) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 9150666044325327929434) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 103363489103884) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 9003074065242245660740) (lf 3457359) (lf 3457359))) (node (node (lf 10773348927598900822020) (lf 6715425586424339398702) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871693) (lf 111063492804644) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315699) (lf 972886377069330452) (lf 16846315699) (lf 16846315699)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 1116994973108994106) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 9150449851752004452406) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865737) (lf 13556768842) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023615) (lf 11140530214) (lf 2023615) (lf 2023615))) (node (node (lf 1812111379) (lf 1116988373152940048) (lf 1812111379) (lf 1812111379)) (node (lf 516143) (lf 8043699260418551283784) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 115457848393736) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440943) (lf 1062957271447273528) (lf 3440943) (lf 3440943))) (node (node (lf 846764701413228684) (lf 7600869292068403839004) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 48933166948361) (lf 105012488110088) (lf 48933166948361) (lf 48933166948361)) (node (lf 925805) (lf 134149814779916) (lf 925805) (lf 925805)) (node (lf 3178845) (lf 129756465823826) (lf 3178845) (lf 3178845))) (node (node (lf 3959808043) (lf 7896107279136445759534) (lf 3959808043) (lf 3959808043)) (node (lf 999912930287337614) (lf 14966636582) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136355885383860) (lf 129749620686868) (lf 136355885383860) (lf 136355885383860)) (lf 109964249595920)))) (node (node (node (node (lf 548871) (lf 900827138327379996) (lf 548871) (lf 548871)) (node (lf 11142328850567594852366) (lf 7379562419573154644020) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369429) (lf 1004413779524010034) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621024313) (lf 1098976173398310948) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 9597722763) (lf 963880284506996808) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 8265042167208377647162) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868874) (lf 16375513183) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17248821441) (lf 11408965674) (lf 17248821441) (lf 17248821441))) (node (node (lf 3691175955) (lf 963872580610506768) (lf 3691175955) (lf 3691175955)) (node (lf 1663171) (lf 963882476215369804) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 9395535884) (lf 7852630117) (lf 7852630117)) (node (lf 3408193) (lf 108864268468294) (lf 3408193) (lf 3408193))) (node (node (lf 1564827) (lf 7896107269240841109532) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 1062954524816015372) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 1098969576328445972) (lf 16175194287) (lf 16175194287)) (lf 3342697))) (node (node (node (lf 1089541) (lf 900827139535339566) (lf 1089541) (lf 1089541)) (node (lf 16107700398) (lf 8265060178308352278580) (lf 16107700398) (lf 16107700398)) (node (lf 64327135043605) (lf 129755190755384) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 13153894436) (lf 8255135803) (lf 8255135803))) (node (node (lf 81000833945388945089052676) (lf 123151745450019) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11585104751532957909018) (lf 9150485886046581620800) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 794701) (lf 882780298318872584) (lf 794701) (lf 794701)) (node (lf 3375377) (lf 134151828045866) (lf 3375377) (lf 3375377))) (node (node (lf 118757994446984) (lf 1117002666804314128) (lf 118757994446984) (lf 118757994446984)) (node (lf 1026932878448541828) (lf 9150666037728258162766) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 7969795157547918180364) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 13154189380) (lf 3293511) (lf 3293511))) (node (node (lf 15100813469) (lf 963856087936303132) (lf 15100813469) (lf 15100813469)) (node (lf 59928551710789) (lf 134153237331988) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663541484) (lf 134148203675668) (lf 140753663541484) (lf 140753663541484)) (lf 3408249))) (node (node (node (lf 1006706695) (lf 878307492667850806) (lf 1006706695) (lf 1006706695)) (node (lf 6863008549520194945170) (lf 8855446060660679245876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 1098986074036666436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 909407) (lf 15838576676) (lf 909407) (lf 909407))) (node (node (lf 11745222791) (lf 1117015865977405536) (lf 11745222791) (lf 11745222791)) (node (lf 106115557187765) (lf 1116998268757901376) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827023) (lf 882808890184990728) (lf 1827023) (lf 1827023)) (node (lf 3195173) (lf 134152364916786) (lf 3195173) (lf 3195173))) (node (node (lf 14698111115) (lf 1080987063388209168) (lf 14698111115) (lf 14698111115)) (node (lf 7896134315035445444742) (lf 105012487553032) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 107761535320076) (lf 15906726091) (lf 15906726091)) (node (lf 3195219) (lf 13288407110) (lf 3195219) (lf 3195219))) (node (node (lf 10847144907794593103878) (lf 8264952088618760306734) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062962225558880396) (lf 778276) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121131093) (lf 14093533204) (lf 8121131093) (lf 8121131093)) (lf 3408255))) (node (node (node (lf 40133315338247) (lf 927847087293972544) (lf 40133315338247) (lf 40133315338247)) (node (lf 11363716797751741530148) (lf 8855337975369133785142) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691900407449987498056) (lf 1062960575552520266) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105473) (lf 108862791794726) (lf 2105473) (lf 2105473))) (node (node (lf 5570453523) (lf 918833285130780688) (lf 5570453523) (lf 5570453523)) (node (lf 1564847) (lf 927851480038883400) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 134149546344456) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 1062960569982206008) (lf 3375413) (lf 3375413))) (node (node (lf 270359) (lf 8855247889082935050268) (lf 270359) (lf 270359)) (node (lf 119310502125765) (lf 105012755857420) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823949) (lf 1062926485121990668) (lf 132507057823949) (lf 132507057823949)) (node (lf 3318163) (lf 134154915053656) (lf 3318163) (lf 3318163))) (node (node (lf 129205167022219) (lf 927837186387722286) (lf 129205167022219) (lf 129205167022219)) (node (lf 1728595) (lf 105015978311722) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 11140382756) (lf 7986798679) (lf 7986798679)) (lf 10939432976)))) (node (node (node (node (lf 1138821) (lf 107212853379100) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 7896071253637961613364) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158341) (lf 1004418177570586674) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 118753161838628) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11476787339) (lf 112163272949836) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220062870) (lf 1008908577555513402) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956382669815962) (lf 1062972121699680338) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 909830490230964266) (lf 3195139) (lf 3195139))) (node (node (lf 1237139) (lf 927847081589604368) (lf 1237139) (lf 1237139)) (node (lf 55531042086981) (lf 1117004865827668044) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 6272640659568023879692) (lf 7852564517) (lf 7852564517)) (node (lf 3522881) (lf 16376103028) (lf 3522881) (lf 3522881))) (node (node (lf 1826967) (lf 9150485866255372320796) (lf 1826967) (lf 1826967)) (node (lf 113813212455051) (lf 105014769303572) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911023) (lf 1062942977795899412) (lf 16040911023) (lf 16040911023)) (lf 3441009))) (node (node (node (lf 4630585349) (lf 981880387217866798) (lf 4630585349) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 8043708256622689763380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 1564860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250171) (lf 1062957271447273508) (lf 16846250171) (lf 16846250171))) (node (node (lf 918820095354028164) (lf 131952334995540) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 138001394393267) (lf 8043699256020504772672) (lf 138001394393267) (lf 138001394393267)) (node (lf 5704884253) (lf 74770549080072) (lf 5704884253) (lf 5704884253)) (node (lf 3522833) (lf 103366038847538) (lf 3522833) (lf 3522833))) (node (node (lf 14496825480) (lf 981897974504865808) (lf 14496825480) (lf 14496825480)) (node (lf 98530627489893313900199942) (lf 1080983764853276756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 909804095509299212) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162443) (lf 945863680867319876) (lf 3162443) (lf 3162443))) (node (node (lf 1335331) (lf 1116978477548601372) (lf 1335331) (lf 1335331)) (node (lf 59928551710733) (lf 122607492284452) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 13153894420) (lf 7718199347) (lf 7718199347)) (lf 3506553))) (node (node (node (lf 4765048839) (lf 1008906383028650038) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 7379535399074901999670) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348821) (lf 14966898758) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105583) (lf 118754235842596) (lf 2105583) (lf 2105583))) (node (node (lf 18143082815497) (lf 864776894657298448) (lf 18143082815497) (lf 18143082815497)) (node (lf 864795044787683484) (lf 8265123235300205346880) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 123709958062240) (lf 103363220668424) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162407) (lf 1540152) (lf 3162407) (lf 3162407))) (node (node (lf 2214830101) (lf 7379481341585722294300) (lf 2214830101) (lf 2214830101)) (node (lf 1646665) (lf 882810539452432392) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 108861046964236) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 115462277578826) (lf 3342675) (lf 3342675))) (node (node (lf 15503581351) (lf 8264961095818015064110) (lf 15503581351) (lf 15503581351)) (node (lf 12322848423038629232654) (lf 12818645028) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 112434528969722038816768052) (lf 16375513108) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 89620666875920))) (node (node (node (lf 1188989885118226438) (lf 963875884313002048) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 134153036538034) (lf 981884780365381686) (lf 134153036538034) (lf 134153036538034)) (node (lf 14564384969) (lf 14094426194) (lf 14564384969) (lf 14564384969)) (node (lf 1056833) (lf 118758396592166) (lf 1056833) (lf 1056833))) (node (node (lf 14161240211) (lf 1008905279020367888) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705568800) (lf 1008916274136907848) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892515) (lf 76968230027276) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 15838576696) (lf 3506487) (lf 3506487))) (node (node (lf 221199) (lf 819740899725983772) (lf 221199) (lf 221199)) (node (lf 118760746303684) (lf 860285394758287372) (lf 118760746303684) (lf 118760746303684)) (node (lf 131957302051020) (lf 107756703219732) (lf 131957302051020) (lf 131957302051020)) (node (lf 3473761) (lf 8707836095766389784658) (lf 3473761) (lf 3473761))) (node (node (lf 1053944578863022218) (lf 1080959575597416494) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438002440724053245970) (lf 11409285162) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 103365501861924) (lf 16712130775) (lf 16712130775)) (lf 119859854393360)))) (node (node (node (node (lf 1138823) (lf 1008913529384468508) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 7527172400960118521908) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852466261) (lf 107764957872184) (lf 7852466261) (lf 7852466261)) (node (lf 140754200477940) (lf 107764756545572) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13624500363) (lf 1008919577168183374) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023607) (lf 9150593969139103825978) (lf 66524816023607) (lf 66524816023607)) (node (lf 6107603021) (lf 630578715964833800) (lf 6107603021) (lf 6107603021)) (node (lf 3326211) (lf 7969876238833885413418) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 1080969471201902608) (lf 12282159251) (lf 12282159251)) (node (lf 125907840344261) (lf 8855446073854818779212) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 765688906225369100) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 1098997068951617624) (lf 3227973) (lf 3227973))) (node (node (lf 2214830097) (lf 8043699236229295472668) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 108864469516308) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856946281) (lf 945853783786012692) (lf 62129856946281) (lf 62129856946281)) (lf 3539313))) (node (node (node (lf 2483200005) (lf 1116988376039227438) (lf 2483200005) (lf 2483200005)) (node (lf 133602945179827) (lf 1008905279020630068) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748119) (lf 13154902084) (lf 119311441748119) (lf 119311441748119)) (node (lf 958573) (lf 972886377069330468) (lf 958573) (lf 958573))) (node (node (lf 112160656171140) (lf 1008923977362178134) (lf 112160656171140) (lf 112160656171140)) (node (lf 138001260109995) (lf 7896134310629814681664) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 1098953083654012936) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 12617924658) (lf 3293461) (lf 3293461))) (node (node (lf 6107389979) (lf 123151745450000) (lf 6107389979) (lf 6107389979)) (node (lf 127007486189767) (lf 8855446079352376918102) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044872) (lf 1062926485121597452) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3342667) (lf 8707836088069808390212) (lf 3342667) (lf 3342667))) (node (node (lf 417827) (lf 9150566931048665137180) (lf 417827) (lf 417827)) (node (lf 7315496973) (lf 14966816804) (lf 7315496973) (lf 7315496973)) (node (lf 16443662515) (lf 1062957271447273492) (lf 16443662515) (lf 16443662515)) (lf 3375485))) (node (node (node (lf 13355786375) (lf 102265520816186) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 864791189650931766) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769431) (lf 1062958376529264710) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056431) (lf 134148204068900) (lf 2056431) (lf 2056431))) (node (node (lf 1224996691971784712) (lf 1008892084880637968) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 105565801316508) (lf 9150593972437638709312) (lf 105565801316508) (lf 105565801316508)) (node (lf 942181) (lf 8707745983091911983112) (lf 942181) (lf 942181)) (node (lf 3391789) (lf 134153036005432) (lf 3391789) (lf 3391789))) (node (node (lf 103914654638221) (lf 8855220867485170778140) (lf 103914654638221) (lf 103914654638221)) (node (lf 57730333745223) (lf 9127583752) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 115458116829196) (lf 1941613) (lf 1941613)) (node (lf 3178841) (lf 134153975529546) (lf 3178841) (lf 3178841))) (node (node (lf 8486322024707295297670) (lf 864786791604420654) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 122606687027238) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117027414004498612) (lf 1098993765584617492) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 100066497314832))) (node (node (node (lf 13490004103) (lf 1008911880586788928) (lf 13490004103) (lf 13490004103)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 14967046232) (lf 16711950553) (lf 16711950553)) (node (lf 8657969249) (lf 8707809049979369701414) (lf 8657969249) (lf 8657969249))) (node (node (lf 46732801187861) (lf 900819985864507408) (lf 46732801187861) (lf 46732801187861)) (node (lf 1153027620231151776) (lf 8855401035659521736776) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990851) (lf 9395404812) (lf 1990851) (lf 1990851)) (node (lf 3326265) (lf 1099008059235991608) (lf 3326265) (lf 3326265))) (node (node (lf 86441664369572614215221262) (lf 8264979100320919928860) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118760746303624) (lf 1004410478438940684) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584211051) (lf 118753161674772) (lf 7584211051) (lf 7584211051)) (node (lf 3162467) (lf 9003074072938827055186) (lf 3162467) (lf 3162467))) (node (node (lf 7315218445) (lf 9150666020136072118318) (lf 7315218445) (lf 7315218445)) (node (lf 1089990970954113218) (lf 1098983323848310826) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 93465468026916) (lf 16577781975) (lf 16577781975)) (lf 136350381572112))))) (node (node (node (node (node (lf 90119) (lf 837759151358033948) (lf 90119) (lf 90119)) (node (lf 164933992218636) (lf 837768492375031860) (lf 164933992218636) (lf 164933992218636)) (node (lf 5973385299) (lf 882810542271004722) (lf 5973385299) (lf 5973385299)) (node (lf 66528306077785) (lf 11945787428) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1138699) (lf 1116999922857476160) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 7896071256936496496698) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6107521051) (lf 15838576735) (lf 6107521051) (lf 6107521051)) (node (lf 17249018049) (lf 9002812842170206535722) (lf 17249018049) (lf 17249018049))) (node (node (lf 83418980840616371454885892) (lf 900822184887795728) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 680003) (lf 8855446071655795523656) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 76969572335628) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 1062957276816310340) (lf 3522875) (lf 3522875))) (node (node (lf 1826977) (lf 7527172387765978988572) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 14966423564) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 11140382740) (lf 16175194347) (lf 16175194347)) (lf 3178857))) (node (node (node (lf 1597579) (lf 837765199141748782) (lf 1597579) (lf 1597579)) (node (lf 1974447) (lf 8265042163909842763828) (lf 1974447) (lf 1974447)) (node (lf 7852433477) (lf 1826872) (lf 7852433477) (lf 7852433477)) (node (lf 2056315) (lf 134153036005412) (lf 2056315) (lf 2056315))) (node (node (lf 42333143965709) (lf 117660831105108) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 8043681241621995257920) (lf 1531963) (lf 1531963)) (node (lf 745501) (lf 76974940848136) (lf 745501) (lf 745501)) (node (lf 3293449) (lf 118758665027626) (lf 3293449) (lf 3293449))) (node (node (lf 14563860617) (lf 963880277192015888) (lf 14563860617) (lf 14563860617)) (node (lf 918844288368394372) (lf 1080977167783460942) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6912794663) (lf 765688909446594572) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 111063828348996) (lf 3211591) (lf 3211591))) (node (node (lf 6510092321) (lf 7896134290838605381660) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 1826836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200706664) (lf 458772) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342709))) (node (node (node (lf 13221601413) (lf 1080962877555081268) (lf 13221601413) (lf 13221601413)) (node (lf 133603213631667) (lf 8265123228703135580212) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 972885284470063172) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007727) (lf 14093533220) (lf 1007727) (lf 1007727))) (node (node (lf 5301985295) (lf 1117012567442522202) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029082) (lf 981890277923520576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 97865662087176) (lf 1843423) (lf 1843423)) (node (lf 3473695) (lf 108863597101106) (lf 3473695) (lf 3473695))) (node (node (lf 12550627475) (lf 1008926169741606928) (lf 12550627475) (lf 12550627475)) (node (lf 118211393151111) (lf 9150666047623862812768) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 1062952875548573708) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 111063962566726) (lf 3490127) (lf 3490127))) (node (node (lf 1368103) (lf 7084360467899201519662) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 122609103093796) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 108858631045140) (lf 16309182643) (lf 16309182643)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 900827140743299136) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 7527172402059630149686) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769417) (lf 14966931530) (lf 66526963769417) (lf 66526963769417)) (node (lf 1958111) (lf 1062940778772758566) (lf 1958111) (lf 1958111))) (node (node (lf 3422724115) (lf 819754091852234768) (lf 3422724115) (lf 3422724115)) (node (lf 1581247) (lf 8265060189303468556360) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 118756383326216) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 1098986069003108408) (lf 3162419) (lf 3162419))) (node (node (lf 103364630364300) (lf 810733700471226396) (lf 103364630364300) (lf 103364630364300)) (node (lf 57729259970569) (lf 74773770788872) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194637) (lf 972854492306014220) (lf 7584194637) (lf 7584194637)) (node (lf 3244381) (lf 134154512400466) (lf 3244381) (lf 3244381))) (node (node (lf 102816082649227) (lf 8265042160611307880494) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 1099000915765919782) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023543) (lf 134148204068884) (lf 2023543) (lf 2023543)) (lf 112161125400592)))) (node (node (node (node (lf 155659) (lf 918823944650850332) (lf 155659) (lf 155659)) (node (lf 11142328850567594819598) (lf 7527136372163099492404) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704933445) (lf 12819251250) (lf 5704933445) (lf 5704933445)) (node (lf 66527500640313) (lf 12616925220) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403029131) (lf 1008916280780783688) (lf 10403029131) (lf 10403029131)) (node (lf 855784546461073558) (lf 918836584202731578) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999919527894007962) (lf 16376389748) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1157561459784024256) (lf 1062942977796014122) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 5838659603) (lf 1080966172666970128) (lf 5838659603) (lf 5838659603)) (node (lf 1728707) (lf 981896874993287244) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 972854491231846412) (lf 7315693637) (lf 7315693637)) (node (lf 3440961) (lf 14497054808) (lf 3440961) (lf 3440961))) (node (node (lf 1826971) (lf 8043681221830785957916) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 1062972117002059788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 882798990016725012) (lf 16040943823) (lf 16040943823)) (lf 3285391))) (node (node (node (lf 872488965) (lf 927837191689322542) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 8855355988668131672116) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 129757338239032) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 945863679390810148) (lf 16846315739) (lf 16846315739))) (node (node (lf 112710479093899) (lf 123156241842260) (lf 112710479093899) (lf 112710479093899)) (node (lf 11585104751532957843482) (lf 7600977398250670227520) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510190621) (lf 909801896485748744) (lf 6510190621) (lf 6510190621)) (node (lf 3440913) (lf 7969939289228668715050) (lf 3440913) (lf 3440913))) (node (node (lf 14496825494) (lf 112155823800336) (lf 14496825494) (lf 14496825494)) (node (lf 1630279) (lf 1008923970718318676) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 9002812825677532119052) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 129755526299716) (lf 3342663) (lf 3342663))) (node (node (lf 1581217) (lf 981870486714220572) (lf 1581217) (lf 1581217)) (node (lf 42336231399437) (lf 122606686879780) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 1540116) (lf 1990771) (lf 1990771)) (lf 3424633))) (node (node (node (lf 1543577607) (lf 900819991971561526) (lf 1543577607) (lf 1543577607)) (node (lf 8929061901273753084066) (lf 9150593965840568942644) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061472918) (lf 1099000917779185732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138689183988937637950) (lf 16375513124) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892706439) (lf 1117024659922944112) (lf 13892706439) (lf 13892706439)) (node (lf 106115557187741) (lf 8265105220901695832128) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 891816089439748104) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 8707836078174203740210) (lf 3260709) (lf 3260709))) (node (node (lf 14698373275) (lf 1117015860944044048) (lf 14698373275) (lf 14698373275)) (node (lf 8486430125394151096454) (lf 860280996443275272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 7969876222341210996748) (lf 15906726059) (lf 15906726059)) (node (lf 3227987) (lf 129755660517446) (lf 3227987) (lf 3227987))) (node (node (lf 10847144912192639614982) (lf 9150395804158429397038) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129756131049612) (lf 1826852) (lf 129756131049612) (lf 129756131049612)) (node (lf 8121131061) (lf 14496235540) (lf 8121131061) (lf 8121131061)) (lf 3539327))) (node (node (node (lf 1188959098322862084) (lf 927848738507571264) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11363716797751741530132) (lf 9150485880549023481910) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709622509769) (lf 1062972121162809418) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056889) (lf 8707755006783841157158) (lf 1056889) (lf 1056889))) (node (node (lf 12013723795) (lf 927840484519739408) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 9150512912042392404040) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 8707809033486695284744) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 14093533240) (lf 3359031) (lf 3359031))) (node (node (lf 270351) (lf 9150395794262824747036) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 105012755988492) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994218402152652) (lf 1098955282677825548) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3375457) (lf 15838576744) (lf 3375457) (lf 3375457))) (node (node (lf 837765199679471754) (lf 963865983540953134) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618231379) (lf 909832139498405930) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 1062940778772611108) (lf 7986667575) (lf 7986667575)) (lf 117658683621392)))) (node (node (node (node (lf 1204357) (lf 981874339434151964) (lf 1204357) (lf 1204357)) (node (lf 11745419407) (lf 8265006135112823734324) (lf 11745419407) (lf 11745419407)) (node (lf 46734814781461) (lf 1062954527366152242) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 6979780644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13624270987) (lf 981896882039767116) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 1080966172667183162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510305365) (lf 129755190755432) (lf 6510305365) (lf 6510305365)) (node (lf 3219847) (lf 12617859114) (lf 3219847) (lf 3219847))) (node (node (lf 1237127) (lf 105558753935376) (lf 1237127) (lf 1237127)) (node (lf 97926681079912863791333380) (lf 8265105227498765598796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 91268860657676) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 115461338234962) (lf 3547567) (lf 3547567))) (node (node (lf 1564815) (lf 7600977378459460927516) (lf 1564815) (lf 1564815)) (node (lf 129207314784459) (lf 105015306240020) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040714415) (lf 97860293378068) (lf 16040714415) (lf 16040714415)) (lf 3457393))) (node (node (node (lf 1409392645) (lf 1008901984982138926) (lf 1409392645) (lf 1409392645)) (node (lf 92487031319405306755432466) (lf 8855364995867386429492) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215052822) (lf 129755191410796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 1098986069003108388) (lf 16846119099) (lf 16846119099))) (node (node (lf 112159649513604) (lf 131954482479188) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916399583387) (lf 8265060184905422045248) (lf 103916399583387) (lf 103916399583387)) (node (lf 696349) (lf 103363220111368) (lf 696349) (lf 696349)) (node (lf 3178773) (lf 11945836594) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1117005965339246608) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 1080987063388209236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044900) (lf 9395699724) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195211) (lf 8707809066472044118084) (lf 3195211) (lf 3195211))) (node (node (lf 303139) (lf 8043744272225569259548) (lf 303139) (lf 303139)) (node (lf 7315497029) (lf 12818251812) (lf 7315497029) (lf 7315497029)) (node (lf 16577896691) (lf 945863679390810132) (lf 16577896691) (lf 16577896691)) (lf 3539321))) (node (node (node (lf 9597689991) (lf 1080963977066709046) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 8855274924974350483510) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 945864786217418822) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105567) (lf 1062968266563715108) (lf 2105567) (lf 2105567))) (node (node (lf 10035172900632860393480) (lf 900805692213133328) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 105565801365684) (lf 8855419045659984740416) (lf 105565801365684) (lf 105565801365684)) (node (lf 140752589668512) (lf 1062952875280138248) (lf 140752589668512) (lf 140752589668512)) (node (lf 3211559) (lf 118759872987192) (lf 3211559) (lf 3211559))) (node (node (lf 1946329101) (lf 7527055294175667142684) (lf 1946329101) (lf 1946329101)) (node (lf 48933166964805) (lf 891817738707189768) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250155) (lf 7969885229540465754124) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 118760812511306) (lf 3424599) (lf 3424599))) (node (node (lf 12282290311) (lf 9150404811357684154414) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339945998) (lf 129755190755364) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905641320629) (lf 972892974139195412) (lf 136905641320629) (lf 136905641320629)) (lf 107212852920336))) (node (node (node (lf 1188989885118226436) (lf 963877535526600768) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 134153036538034) (lf 1008906378532257846) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711885015) (lf 14093639762) (lf 16711885015) (lf 16711885015)) (node (lf 8658034801) (lf 11140923430) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161436819) (lf 1080962874132037648) (lf 14161436819) (lf 14161436819)) (node (lf 1441222253865320480) (lf 1080973869248577608) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990891) (lf 765688905285664780) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 16375513144) (lf 3522871) (lf 3522871))) (node (node (lf 188431) (lf 8855256896282189807644) (lf 188431) (lf 188431)) (node (lf 972888033719779464) (lf 122604942196748) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307833233612) (lf 108856349065236) (lf 130307833233612) (lf 130307833233612)) (node (lf 3490145) (lf 9002984000946279481426) (lf 3490145) (lf 3490145))) (node (node (lf 8633913991695749628042) (lf 1116988373153251374) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 1004418177033715754) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 882798990016725028) (lf 16712130743) (lf 16712130743)) (lf 123156241842192)))) (node (node (node (node (lf 1204359) (lf 1080953531236483100) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 7600959377255090946100) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973385237) (lf 108864469516344) (lf 5973385237) (lf 5973385237)) (node (lf 1153058410315284696) (lf 1540132) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7453250302387237781643) (lf 1008919579315667022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023605) (lf 7527172407557188288576) (lf 66524816023605) (lf 66524816023605)) (node (lf 745557) (lf 630578717038575624) (lf 745557) (lf 745557)) (node (lf 3350935) (lf 882798992432857130) (lf 3350935) (lf 3350935))) (node (node (lf 14429642899) (lf 1116998268757737488) (lf 14429642899) (lf 14429642899)) (node (lf 112713432342661) (lf 9150593979034708475980) (lf 112713432342661) (lf 112713432342661)) (node (lf 134156258156740) (lf 846770197829599244) (lf 134156258156740) (lf 134156258156740)) (node (lf 3260741) (lf 129754989428840) (lf 3260741) (lf 3260741))) (node (node (lf 4362346525) (lf 8265060165114212745244) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 122608834625556) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577380161132323242088) (lf 1062947375842476052) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178869))) (node (node (node (lf 4630683653) (lf 837768497676632116) (lf 4630683653) (lf 4630683653)) (node (lf 102816485367955) (lf 1080962874132299828) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415303) (lf 13154115652) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711438235333197932) (lf 108858631045156) (lf 1711438235333197932) (lf 1711438235333197932))) (node (node (lf 1171471) (lf 1117010368419266646) (lf 1171471) (lf 1171471)) (node (lf 138001260109979) (lf 8265069192104676802624) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 846770197561163784) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 1098981675117740082) (lf 3326229) (lf 3326229))) (node (node (lf 10537361555) (lf 131948912214032) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 9150593984532266614870) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860028488) (lf 1098955282677432332) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490125) (lf 9002983993249698086980) (lf 3490125) (lf 3490125))) (node (node (lf 1368227) (lf 8855446047466539712540) (lf 1368227) (lf 1368227)) (node (lf 12249124496039062568972) (lf 107764957872164) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577880275) (lf 1098986069003108372) (lf 16577880275) (lf 16577880275)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 1008908582051905594) (lf 11208351879) (lf 11208351879)) (node (lf 29140480991253) (lf 7896071254737473241142) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882121) (lf 1098987173548294214) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056383) (lf 1099008059235991588) (lf 2056383) (lf 2056383))) (node (node (lf 1224996691971768328) (lf 1080949679992307728) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 532543) (lf 9150666030031676768320) (lf 532543) (lf 532543)) (node (lf 876647) (lf 108860778528776) (lf 876647) (lf 876647)) (node (lf 3457325) (lf 909834881834975288) (lf 3457325) (lf 3457325))) (node (node (lf 846764701413228684) (lf 7084360458003596869660) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 48933166964745) (lf 14966390792) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722712141) (lf 118756651761676) (lf 62129722712141) (lf 62129722712141)) (node (lf 3211609) (lf 1062960569982451786) (lf 3211609) (lf 3211609))) (node (node (lf 1368201) (lf 8265006131814288850990) (lf 1368201) (lf 1368201)) (node (lf 131405532717199) (lf 1004410480183771174) (lf 131405532717199) (lf 131405532717199)) (node (lf 136355885498548) (lf 118754235842580) (lf 136355885498548) (lf 136355885498548)) (lf 102265520603152))) (node (node (node (lf 1122437) (lf 1008913531800387648) (lf 1122437) (lf 1122437)) (node (lf 31339772796967) (lf 9150593966940080570422) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885001) (lf 1564776) (lf 16711885001) (lf 16711885001)) (node (lf 8657969217) (lf 8707836071577133973542) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182836931262867980292) (lf 100061195714576) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1597507) (lf 9150548940839411433544) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 972854491231715340) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 891820490975920196) (lf 3359035) (lf 3359035))) (node (node (lf 1319067) (lf 7379562406379015110684) (lf 1319067) (lf 1319067)) (node (lf 118760746287240) (lf 891817738975625228) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584211023) (lf 6979616788) (lf 7584211023) (lf 7584211023)) (node (lf 3228003) (lf 1062968266563846232) (lf 3228003) (lf 3228003))) (node (node (lf 7315169293) (lf 7084369478396991160372) (lf 7315169293) (lf 7315169293)) (node (lf 981902380672499858) (lf 1099000916034355242) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 1098971775351734308) (lf 16577781943) (lf 16577781943)) (lf 136352529055760))))))
set_option maxRecDepth 524288 in
private def p28292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2e3dc874a8c9f1f3c32747838f9a193a3c0c7c90c9d13963c084e48eff1dfc272477d8efa1392364c78509c91b1e3c184e482fb1b240be46c58d8e05f2361c6c502f91a76361817c80231a74008469b8d36004234ac69500211a46348801085530b8415442ad85c20ab2157c2e1055d10ce2618432886b130c21a4437898610da1eac4c507a90f6626283d887130c141c4438d860a0e321c3c305070d0fde18383f6a0a70704829432b86120caa26cc4c709b14036265900c9f0b1a047c24fef861a3fba7fac5c71fe93f7e1868fde9f770c047dd4fd785c23f5a7f2c30d1fc93ece1848fb284470bb411143eb899a0faa0f7c1c103dd07ce0e081f283e307040f84f87861a3e1a194c30906511236264848c864b0c2419243a7861a0e9a1d0c30d07410e7e186839e87cb13341f243e3899a0f8a1f4c4cd07d10a461758290852b0bac14a429785d60a5a1fec30f07f90b2e17482ca858b0ba416242c385d20b0a0eec1bf03b907d60e081f49f1702547c5424d83860932128c1c304a11016187840487ff0c3c1ff435186160d42228c4cb08a1113e265844e889b132c226428f85d60a3a149c2eb052509560e18254849f070c12742538386094a0fbc1c103ed0d4e1858352869f0c2c1a7434b86160d2a1a6c30b06990e8e18683a2874b0c341d24403861e100a225c4cb08950bf617382fca0bf162c7c6449589921252248c4c90921123e264848e892713242494eb5861a3ad226ac4c709a9134e26384d289af131c26b504d86164132815c30f2055406e0e0901a9f6f132c7db4169838605a27dfc2eb1f7d417601f8318a0b7400c18c505989e6177282bc49f14811d6e3bc875a8de71ec4379505580be0662829c213012a07ca828c6bd0f49413e297861ca09b019c2988352a0970334064802a86330c0418c4f3385d617dc08c82929baf410c2d6440b9bae102c21284211b6d375e6eb8419082a36e26ebcdd7085a3cca200c30f08013cd621684191e6941268128e2f082635d2823c46308b22b3a268c4bf09a10cae022832aa08b132c2638480a08716242c38500a0830bac08c828ea07f1dcc3d7c7b10f5d40f65658ad107de2b5a81dc21103e140e66df8f3f081a3ce281bc301007e041480183188803171c07b8400858f0ba4163503582fe06240955033830e06540955031a04e40be0d4818902c540b612a802b03ce052c164502b8992132c1fe50298a5e14ac3354235837a08d2813c1a902554096214840f1af5408e1878400a043148c029853b203f01cc7d4c78b0d4f1db435346e19f521b8280ec0c3041d0b2617482c8a037156404e81f4a033142429d50178b2a164428044d98d12136280ac921014a261a809c94f014a2702808c3670a120c62807c65b0ca2188a806c11b0899402e287831a8e431db4390500982fe062409950079f6a041235ec76d0d79401628c85dca0071c8c35fc7090d7d400627484eb0c713ffe173868d03660bf23acc4c30e821d143e587990d5a1d6406d816d086d3ff634684d69ff7160417280c304191e4e3df87c10f250bde33982df034e0bda7fcc5810aca168a7fbc68d1fed1b9e3dc86e69fef131c0d984d8826b04d479785131ee504d6286850f1e6104c6098818102693fd607b8404850b0b8c1424ff38d461c6a7c2c2df1f093fc601a8316849300ac7c9824905253fbe04983a09fdb1c2c7f5c7cb0dc13fa60d78fe7823604ca05ecfa90e8102e605c801501793f9604983a29fc33f947978fe11e4d3f967f283af075a358a7f2cf5b0776356a7f1cceb075a33827f0c3b5075a35321f3c4cd01a20f9a7efc09307493f767ee8f2f0772358a7eec3b7077a35327edc7130eef1de43bb4fd9823206bc0994fd78c5a04f41564fd585d218d42c3866a9fa7132417486370cd505a62e380f704a1059e0b3817f02d13f4628581c49f9f1b34351c7bb0d453f3602980728c4b06dc36587190f0e071418c85d10a75188631286530c413f2e34987189f93010c05b4fc782a2041a7e2c1af025d3f0e0d4812e9f8305740594fbf8c02049414947358e6a1ee43654fbd804e00541954fbb8a2600fc216831a9f73106407481069f6f1804092844c9f6b1b3c35dc78f0d753ece02383289f631bbc3e587aa9f5f02440594fad898e13627d2c30d0ab202741d146d58a4a001429d8fa50da90f9e2cb83e6864f0c241934fab823204aa36dc4cd07cd1a7e34f86da8e5b1b643b6872c9f531f2c3c847258f721cd2196c30906591a4e3498724800b0014000852503993e9e3928fa58f721e1a7d1c3c71c993e8601980311af13e6e1848f9a8ea3046c0cc46fd8d3e1bf234cc6990ea11e2629183368d2f1a5c3c446eb8d321baa393c6970e4d3e7e184832a8daf1b5c3dd86e89f3b1eec36b4f9b8a3a0cb27ccc6770c293e5e3dc86d49f2b149429d46b18eea15e63cc86b08247047c091802a8aeb15e427485749f27048408e802a9f23045c08a802a9f1f030c06e4f8d89920e441f345e585be0bda2efc5e509d6177a7c5c1bf043a07ba75fc3b307723b7a75ac141028a0e92701ce031d693af676a8ebd04b2387a701ce031c4e096475f4e0384ba099c7014eb59c1e3ad41308edc9f13017c03181989f0f011c7c34c9d9f123274017803319e932767c48ca9007232727c4c031006e00f464f4f8787860cb27c2c1a705e9) (ReplayFast.packedGroup 6 0x3bec3058f82a28b181c3078efca287049422851418bd2185289fc13f02bd44f607a80f1033144ee0a182d102bd44e61748143033125be067858b12dd44de0a182c8872f05141cb8492a26b07441114a5183e6163c5285071834e1c2c83851338b2e44c606883e8a21f044c887509783ca425a897c091225943f687e8316a25b153c0f9512b85322412894c5bd0bc1449e0d18ffb0cfe3fac38582f4a20718b488150ed8f0243b287ac67d034a43d2362c6c501b5449602180b2a23f447c0a4824ca23f05a488f824ea247155c0fa5121a242270425c8b1ea24312c425689a2a23f1714248511d81861ad43dd43d787ae1d163a28774a23708c47eb51158226445288cc125089d445e08d844ea22b130c17085ef04620a1437b864ea2270c3c186848ea20707947fd9103055d44460a18162a21f17bc14251078722441a886c671033a1594885c0a51ff141b68368742a21305240cc51078ca21954882c49303161b6a881c7010dc5440608d8fc0a1ff062c24950fd8a7643ee34b871aa12b01141934a518ab21b6a527c52d06a128e63449066946311ec7fb4a1b823204ba505c4e909ee17824e7c7570ee525be19f83e891f307ec74b47a383c60b220b2c96f11f2282c3d18a1b034619d40b280a1213e42744e780c514720f9c5188a4f035a135c3448a510aca3c4c7f8c3c50ae928c62568499212a28c20b2c96f1fe2059452747a392de06ac7f887a3149d42be32e85ac949705fc17e496f92de23e40528a4b215e286a82bc68d0366135a0b2c1ad141605940a29056a1f3031406d4a4b91f2067484487130d66435406d89cf018a12e42538a39146241f452550f7a17a0c6287ac57f018a3fe2879c11b08a143c637085a2a1df04fc0a0802a8d8b15e436250ed8f22168a86fc58101861dbc3ba8feb0af21e5c7fd90df01b543ae33a90c8a1d319d484e50e78e820f5a872c5f90cd5438e2c283d68b83170433550e18b0a083286fc1fd0b45437629d90db8d2e1b3286cc7130eee134286bc0c30b023fe286ac0c301b5434e14a86610445434609c862b055d433e34484d6a19b153c0f850c786263c9a858c51d1f3d1d4626587509417282c85890c721971a2484350c9834602a484e50c583ca0aba836c757086d29062388fe69417282c5208a30941723e452890b120da068c5058a1aa0db294485890c514360b5c83a81430e221e5c8369057a0ae292a862d0c514a141fe0a2907ea0cb41942d150c79fe2293a862d0b114170b3c5059063044a273a861c1b109ad43060238326a17f071485ec6d30e4542ee35884d0a1733fac35650b7832204aa85acf93052942ce06383d8a16325bc16e90af844a08ac47c89cf14a242b60ce80a52157030c2c08671215315947fc50a78c6e1252852c5ef022610da851c119052541be2bf906ea14303141ec83610b49427e061909d8bca41cc06d424b8c62051c12582caa1371e742d15099814207fc0fc83cf20363aaa691c1ff1a45425e09e862d055d349669281ff1d6142561c88a4aa127046414a50918722123a847c58d0b59423628d8324a11741cc2f250898cea1792843c1ad09ad42160a28492a10715fc1eb50818a620d4283fc391092541b633882d70aca18dc2d184930afe41b283ec39107cd41ee0d280c50afe168c3cd87770d661ccc26880dd07b2114c035832f06ed418e31587bb0b0207943c88feb0dfe418c10650798722169e0a78637092516862d386410b4141de0cf90758cfe1792839c6b30e2541c634085e4a0df03141eb506d872228e2835c57f20d30cc41ec479d8e2a1e72833c1b108f63eb2103c0ab0ace081a832d06109a129062598a4086d70cc41b5506382ea0aba830c7770f351ad635a80dca077161410750398d6a1692816c6990e3d40861d78e2ca03b1e3c3b850118d620372363c7210d8d402e3c0876e9ffb025404e86da80b3015c02c81989ff3036c2d186b58d6a1e727f8c4a914813f462c585ac9f830cec22747cf818a03723e6c7070ef51f2e07b85c704a5080e36e82028f93070c81646258a261892124c2eb04911f061b090208f7f102c81c47bb8ce23fe23dcc03520211ec60df903a8f530b9480e47a3898e3ff23ccc30120151e261808ff08ef30c0c3c4476d836e3f423a3c0431f8108ce0de8232841b0b94106438f860a0e3a38bc1a31f1d0cce181833286730c0c19c428785c60a1a0e7c1b9039d072e0dc81ca839b06e40e6420f85ca083a105c2e504150e2e182838a85070b8c14142ab85c20aaa0e2c1b7038908de0de823685eb0b7c17a42f385be0bca178c2df05e10c5e180831686370c0418d43f5860e0fd219ac30306690cde181833687e70c1c1f943d7898a0f5a38ac7170e291c1e38b87068def1c5c37b46b58e2e1ad20bec77902f91b063bc86c08e7f1de439f47338ef21d1a359c7790d651c263bc873280231c2400846d38e121b4a354c7090d511a6e3b6869a8ed71db43b547638eda1d8a355c76d0d551d4e3b687528f2f1e643cb47458f321d1236fc7990dbd1d5e3d887568e631ec4398478f8f821efa380c7c10e011b763e086dc8f031f2c3c0469d8f961a723a0c7cb0e811bfe3e586fe8ddf1f2c37747858f1e1e8a3b4c78f0ed11d863c787608df71e3c37d47678f521d9a39cc7a90e711d7e3dd875e8df31eec37c477d8f721df2348c7b90d21)) (q (ReplayFast.packedGroup 6 0x3f340ef8b5a96d707745a9c4f10add2d3e0dd8bbf169e2f545a991c117822edc5b28bdb0c1245fa5a9d1c117822f541ac878b0e422d4c5c84b698a9a3f925b2c5190bb62d8e27b857696a700fc18c8417085a2f445ed85bb16a314642ed4b4f8c0a47045e08bd517f600d43e04b4d8cb2199430e45cb8082172c0e24b4b96d618245a94b498c1205923ccc03d22b91de63bc825705d20b9c16b8bba8ef3095c3bc8259231a30623bccbf905d20b9c16b8c048d8f18142ef41bb8ef206ec5e5825717f209841338c0083771de48e081bb187231245df852303be2d541b08033038a1b3434b853b0c4b182460e4561a1b614da0ddc77903762fbc5a5856117ae010461681c50c12172e366869722fd15865a585cb179506ee3bc8c7f060247040dd8bc1181231740db80412342315c2d88415038a1b2c36887210f721e648c485610ef906ee1ac8b51234206ec5eb8c93008210540fbd0f7038906ee8d083590a460c0417482eb05da172c5e885b1082a18940ee84f109e6095401181f717222ec401f81bb0a8a1b1c18c462586b20c0417482eb05da012c00e801f00b609545a684f70f7207dc38c8bb103762d8a2e5c041036e0d642918301038a189436886cd0e421a5c18c831722fe14e42e5855f0ef91de68e082e905d61de463f8b651692095c5a88b4f003e016c12a85bd189a317c5b58bdb006a2e340e24b4f9692095c5a88b692342095c8e08bb3169e2f0462b8b6f17392ece5eb8c9317562dbe020876d082e43da5a7c2e905d60bb40ee84f304aa038427891a104ae2d3c5e88b91082e40da5a7c0410eda2e345a74b51a382301c6048bb300822d443b64b4985d20bb45fc8bb3182e2dbc27881fb16912d465c681df16a12dbe17482eb05da077400e81fb16dd2fe617482eb05da093c12684f3003e07725b4c2e905d6313460385bd049e09c46194b65a3822d865b08c3906c22d625b0d1c106b20d9c62847798ef231245a5cbd5192e077c5b291c118b60d6c0208b4b18d60eb43c487230da6071412c8c2a96972d840fd8bf88ef31de45a58bfc96b3077c5aa4b4b9696077c5b44b4b98da2d2c0ef8b5896972d840ef8b4a98db0e046365189a3820bac17685210a46077402d8b5698db197c174866905d60bb45a784f10ab6077400e81ee98a3077c5ab4b4f85d20bb40fd81f103be2d3a5fec77917f7077c5a647798ef22fbe8e08c508ef31de45e54bc589e207725c6c03517191de661e8bc506c21de43c44bc58a460d8417682e70e361a5c29c859b04591de60198779190a2e343b6825f03f62e525c6c3611703014c5bf47798ef22d8463683af232a2e325b0c2e905da156404e81f68ef30eec1d68779012202745c0477985d20bb40f743398e461aa4039430397c2470417482eb05da0ce4273850309d213ac28e851b03ba012c00e801f00b607dc5b08bc506062f6c64c81fb17f90c0e17482eb04aa0bb40fb830317662fa40fd8c168607314463f83030b6606f41aa82e905da07dc29191890d261df45b1877917f60f4c2a183a317dd46263658bcb006609843b64b638a460c0c5b14bc597c20ce417682eb09ce0774009832696c71a4c3be87790a8e15141e983a318d92d865b48b4d169707ec5a74431a1b614e219ccbe106722f145b186652382064c229844f05d60bb41968013002e01140ee8b4b16ae13cc8118b61086210345864b6397c22f145b18193030a0c941b9812aa1bb151c1c54b6383be2d8a609c01706592f16035919686730ce45f04b8b8a1643743b64b7f9f9e01ca5b9c4c5018e05f25b7c1ef17d12d260f88be88d37039c12f9188867347041748669032e0bac176832d064a004c00a8017005a011402381dd09e213cc29081f706720fa41d1433985d20bac12a869b16920c140448ba316b631441aa8bcb00a60ba41758255036e2dbc3498691067203a4073842f2046304a5b7c6a1015201c25a4cbef03f22f1234dcb8b16da2dfc5ba8b8116922dbc5b98303037a097c073805301161db434d86d0a3830bac17691bf8a62019c0ee51bd807a09948c451bb89e200740ee51b98a9a3f7a8dbc36f065546d685f831aa3671b4c0e243338a460cca8d8c439235f01741a851ad8116151c1c651ab85d20b9c16c51a98c0e10942ea51a7878e0cb28d2c5bb0bb5468e01e8104a3430ba4175919f81ee171c12a519d8a9a15ba194c0450651466e023832ca3330f1c194519783260614095519585d20bb48c5519385d20bb48665051820a41442ea51918b7a093a8c7c5bb0bc5463617482e705ad462e04881eea31304147da876ca30f0d8429180530671461628e832aa30700f48bb51819f6a07128bfc3590a4640628bec5ad05da0b9c116517b8a3a45e61b9832aa2ef401c0e251758b6617528b9c6b1229d45c6170862b0f0145be33f909d834642728b6c4f3069e0fee1fd84508b8317142e0516b9b4e3bdc1358e128487090c07c85bb04f145a628e8fb2a2cf17a422f8610a2cb16042d251638d221adc08250e3818e438a1ebc1a5018a0f5c268516186c640628afc0330a2a099c8aec0731f9e07128adc14f0c6e12428acd07305e9455e09c91558c560ab28a9c681229d45460d290f8a29f0694268514d8bde044c143514b83ca43428a4c6f30e05451e380878294af145c18c4a5594aa14d452b4b1d8aca15a458e5145a28a) (ReplayFast.packedGroup 6 0x185261ec6830c4530e687d8538986b44f48114c338a0e46a2618c05503992dbe04483b316dd307638082ac981f138c1fb4bab8a9e2eaa603c4f703e92fa60ff8cba978b19842d64bab856207d25d4c485161d2e362a785768eab15341d143238ab20e92190c047008a147428d832306421d545c68ba9083235925d4cb8d0832393c5c6841903fe3dca5cdc00900e51d565cd8755171b2e3467e4b998a4a01440e64b8d9ba607fc6bc4b4f84c2366a3aac4e9005a005c00a801317522d3c65d85b101d22e643aa83f709060e942428ca48eab09ac5c68754973307fc6754b4f81d2140c5d58b99178a13a42738e0704c62d3a5edc52306c2014c19b4b4f97061adc3a58b4e9733140c5ed84eb1732095c13482531c32383c0fe82b11be52e66273850317b603a42748b99169f16c407483f507ee10bc2418351074a041435c86a317d22d3c7204be997d20d8471d4be995c23f341da8e3897b703a45e2c26b22ed2eae0748bab22ee2eac5e285b10f4e17543048d06978b2eac0748bc4975709ac1348d0697532ea45d54bad8a460d8429d4bab81d2344c8de8d3e97533dcc0ff8e4e973737445cd8ba39f0639740ff8d6e973713a428184e7005a2e6c72d8cf11ada09ac5d485b101d200b400a801307ea0fdc217848306a20e947a98f5f00a602245d14b9b973635825d4d1b30ea92e8e13581b701d20c1c8b14b9b83fe392a5cccbc50ea92dee08d844a96eb18048a14b6d86960d4c02e837e96ab00e40198ca28c4b145c2a2c041038908ce5e585450466301c5bd8b9b007a097c0738b6d188e2dd45aa86cb0c4a07125aac1bb032e0bb41738f970dce08d427085af0b6a073c621804b00a201545aa8c3900860dc421c822d07fa408c1a6905f17a92e5e28a85b3038a08d437386ca8daf2e5c36581c509ba136c11a86d703952e5e7cb86e717b52dd62a28c07037609fc60e4b6d88a6064c0c2812e846730d45e5854504662dd45b6825f085230c25cac69d0e1508ce5d1823308522e5a119cba3172a08cc2148ba884672eac0dd85250a2e01045cc827f04b207143658f970dce072c0e7800903ca08ca5d5c5170082097c07381c50da21af48d5815101fd2e568ca842917292e8e8ca8ba3172a46546198be89747303c5d58ba3175a30c628b80411861305e28b8041217d2eb6130825f17592eae5d5851700820ba417382d704ae0eac8da4bab98c607ec6048bab182e30ce28b804104be30c60e280e7200d30b68c08106985703b42da83f6984714642f14c1f81ce03fa60cc27f0545302628c83c5180b15342bb4c018a32463a3dbc7150f6d2ff633d86150f6e1c5417a4bfb8e461afc0804bf989d22fce27b85da97df12141fb4be1834643a25edc1cb09c208d25e2c6bf020915162a28bca97831a4435b4bbf86ce40da2a2c625178215148d08ba919222f140208bbe978b4684648841701d201045e2917697af005c5eac023016d2f4600e80b6978b0ba4175825704ca093c2de8c30977f09ac5df4bc18a8a31225dfc1c5083203a4803406f80a201ba5dbc437065e0fa25b1c4eb16c52ece30485d48a8b15145d14b9d80d607822a2cc3d008246845ce876d0da21af42a2842d18ea2e0e07481048a8b2e0c2a2919517e51516020876d234231d436887210d7a06ec29282e905d603a420b8107063605441d4854504aa2ec600b8023016915162d785bd0a892e7617482eb04ae09ac12785bd1915151618081bb03721b2c368874b0efa1c841fb85450a8e0c6c2418c9918e20ea48dc4b91878a46e25c6c6d30ed92dbe242838c969f0d847e641bb97962f845a781bb17061de60fc8bf283772f2c3bc8be1169e06ec1e38c8503f62fca5adcfa90a712d5e307853a8ef32f840ef8b5b187a2f845e58c7f0a1606ec1d491c116ae0c5c39186d317c22d6c5e58c7f0ef21db25adcbe103be2f2c0198b5a8cb319a432c917c96d7148c29c4b658b76408a5b0c1c5217a0c5a5acc26703890ce601a833896af0d641b38b5696a713c42bb4b4f85d20bac1768b4b83e246ec0f743038d4e3f320ddc30303761896312850b0a122efa312cc490a2e2f520ddcc7f17c20c0c5a781bb0ef2470432c82eb0cca0bb431286050c3a14645a58c3917222d941b084f116aa016c0ee4b4b808207142e586cd0d2e2d2c1b38b8d0a7d2d2e8e082eb05da46245ab853700b6166c5b5462597c20c0c5a781bb0ef22d843128041038a1b3434b8b4b06ce470417582ed16a6148429181dd183e012c8af4b5386ce40643048c22969706ec3bc8b4f00820714366869723820bac17691891696016c0ee84e709e22d4c2cd857296a714dc29c860906b2307a5a5c5c923822d5c5a585ca8c4b2f84181862516b20712312cbe123820c0c61c85230d9a1a5c5a986250a6d2d4e366869717c247041818c390a460bac176859b0c4a14ec1b08b5500b62d4c0ee4b65a38230e42918b6f0ade1b342cd86970a6d2d865f0830323822d845b24b9197c247041818c390a462dbc36686970a722e362cd857496df0bac17681c500662d542bb805b17892d965f08303169e1de45b2878d0da60714020803d17352d965f0830323822d9461c85230a722f8418181bb189a166c28c85db09ee15ba5acc03316b12d965f08303037647045b78b6518bd2d4e2738b5296df2f841818779169e01040e286d10d4e))) (q (q (ReplayFast.packedGroup 6 0x47fe6758f6f06c23d3a8fecf2f06b63d3a618c527186147ee7708cc906b63ba28fcce9b1d460d6c66151f786be3d328f1c0f323c5479e8f38492a3eb0ac413c51f38f7a18fa8f8c6f3234d47be15882d891f723ec14d88e894f32cec565829d14f1476e04791daa3db05040a582daa3d715945894cf18cf233c2722c14f059538ae7158e45075638d27f9cff300ed47a68f482f4a3af32ec8eb8e2ca3d31edc30b4c438b9e310c26851e7829e051416d51e580ca11041a851e38566094a56bcacb093e2b5a88ac62b2229478633785cf0c290e8600983a0a3bf097470351dd85622ffa8edc15b016547662389116a3af0d6c71d51d5806232e28e9c2b703e9474619884369f0318247c051cf804602ca678c46719e213428e6c1d10529472e0e89092a39317ac30b4e2b876e0ec471551c782860b1a8e2c7af0f29087e10f8598a387024405b51bd81de09428ddc05d069d30e661c8316a37304fc07c50618a1241825dfc509177d30d662e8c34849313f41244bb38a0e2eca0fbc50903ed2e5e1308b968d3700f434d45cb8a12172a3ccc2650f31427e0d1909e9ebf00f47af51b58a3215c25bbc41316ed322e01d8c8a96e70b945b941d78a2e46d2090c12103ad2d560208b5487f717e41fd4a41833e42223dcc1b114810c0618087b8a36b010418b51b38a46149473651ab85ae0b748d4c14305953fd62848ff48a8b14242a251198c02446260cc2591831469e2f58284a34305142485199835a135265ec26504d232f28cbc065069946360c4818102c145b600f811f22d946262a883a6a14314a41a74cd980c206620ebc1d7052931ce66c8c7321420d847964c7398e6336a66cd18918e633628c4d0a11e4546061ac8e3aa2ef3d441ac8f7097d3329c5f48ceaa213039c5af4b4f969e097c1358ecc969f2d3c6ea50a186ce0d6c7a64c7399d20d6466f4c578b82094a137c23104dd31562bf80c50e261c4435987330f2e428406e4c2f8b1e1402616c391220e135c0bf81830926197436d4c278aca19c42d14c15818a15fc1ec4c138b7a176a5ffc09103e92fbe264910897d706ac17e4be79f2204aa5f2c3ff09d6304a5decc73192e2ffa5c4c5b304692dde0748bee96e303a40738c148caf195c0ef8be48caf195c5f34b5f807a30b232bc657188231545af8361174e315c5e78c21184d2d7e8bd8b5e935f26bc4d84657974e195c5c48bbd18aa0d642848c57007e03a418c87230d7e1b4c7af810102ae2dc232bcbbd18aa0d642848657177201045bb8ba718ae0c6438d869703fe07e429c8c2f17d6166c601c5191ea52e265de8c5d171230a45d3803718aa0d642848c5706321c8c369803722ed2ef662a83590a1231745de8ba718ae00fc18c87230da6300c8bbcbd31ebf09940e24c03977a2f6662e8c28977b2e9c5de8c03007e31541ac850918ae0c6438d86970cae14ec29c86050b36306c62a83590a1200fc62b83190e461b4c5ec81c504ca30ba60dc519200a13dc2b84bbd980631541ac85090992095c5d38c57007e0c6438c87230e961b4c0e28bd917222f1c5de8c2b04e22ed2601cc5506b214245f28f5f174e00fc18c87230da62f3c0e2826504be07ec6018beb18360ac4822c091042207ba7afcc57174d303e15882da96df12146078b6e98f3005c7cf4c6d8c0a1f0262bcc5718ba316e2158c8e98b300c47e64c57882631e262ac4cd09962f948268c549843142c13291bd00121e62605c43103892f7601e8c56820b03a42068104973f10642ea4657974e14942918657173e09945ee4be7832a061c0994bdf803e094235cc6a30d712ebe01e80e922ed2e4e042813283ef01041b181f68caf06540c3812f2066302c62d852318da31645c98be7184203a426d81050d761c7c32b8bdf175e0c6232bc3730cae198c8bd8f5e97cf148c292841708322f7c8bd8be698172e4c6058c21807a2e7a605cb930cc6148c32b903318da302c0428b9f0d36411430e8c5d22f6316420b8bde97bb132c2668c21209a2f728bec04103ed2e7e26584cd173d458e04881f2a2c341340f0515f8d521cba5d4c40f07562ea28aec08506f1451e28d80472331450e26484cd01260e9a87bc0471f3d43a626484cd07863fba19cc3390f11438612882caa17f129c85dc4b11665420687d9018a0c30d8c8b090fb062d40fe01787c0a06f16c42ea50078a3231fa7fac3670f1131f629285389787153c0fa4baf86ce0d641b18c5516be31b463e4b9f8a4a148c5d7904d17852e4e26584cd0a4a148c5c9904d173d3f9632b86631ebf18748224c6d899613346364c61818a069461dd0bb01b92f7e26584cd0a4a148c5ef904d18752f9e26584cd17ce41346304f538a9e15c2720c47f0bbd30ae2428c2a866f015429383369c73011c28d91a699e340fc30b4ca58a860ec4242838696a7139c5a94ca3802e0ffa64cc4f304a1325e26484cd013a15641d34c938b7a094a1d0c01d01650e7e26484cd07420e7c00a84e90659324615882d698b7132c2648c5a99170ee418d4c8585260a5411e81d90a0131fe2de85e298eb031c8704c718766055c4cd4c6d86e231323afc46b0ebe1c6a635d0610b49318e31691472235317e3548fcc98bb16ec8154c5b861e3fd262bc26b0389314626484cd0a9a0e7a626c05d069926be24c89ae989318dc0a782c8988f019c8404c43a07e) (ReplayFast.packedGroup 6 0x49ba968d273188e0d2c8cb834d09e2018489c81f504454b3e1a880610db54b362a585708de30b4c5f5416b82da05ac37841738e1e1c2c37986ff02e60a1294ac67725294b2e0ef812a8caf195c641509b83623eb623e86851f592ebe33f909b05e5042628b8417175d040e084800302053b0e07480e71d854b266da83591b814ade8e28610a4f73b841b18ef280df00c4037421f8aa6087a901c517256d45b633b927aa167161485945f98bf245b28e3c0330ed908f62fd823c95f718c48e343fb8c02480a08fc11f07f50e5e319839695e32bc457d8b0908aa2bfa963cef51a6e0eec7704df383fe37ca759cd371d1a07e47094e99a57a3a6257dcaf108c62bea578caf515f211745784df79a463a3c6b181f91c99348669081ff03fa37da690cd2103f6342a6b6ce5b1d6635b295ed2bd1a1207ec68f52bd83fe4af2962d2c51e460d7479650a180ba4282962c35706c63d32961c7bf0816108c2048ddca583406c1e547678a360caa38ec7670e394afe1d58d5aa56312942578b329ef707e474b4b618a2e01045b04de79ef6105c6f34f499e924ac46c14f49882a10b46bd40ad82ae041c00780ac9ad300fc0208d789a4b34946b44eab9ec63d241b08ce49d1f348c755479d8f3a4a4210fc52b043d348e74781fb1a453a3e68681fd1bf134f670c8d3d03f23a3a95ec1fd1be934966928dfb03fa343a758c1fd03fe37e26b4ceb11ad207e472b52bba0ea1e763ce90d8a1bb022c86e52b98a2639726d4cda51b5a10546d452b78a1e142472d52b58a16144428b8f40a5674acc21684171df14ace77384191dc54ac620b8e529c5f38bc6ba84191c6d2bee22c8afaa1e743cc24052af9dc233241b38ef2a55b334478883671e013ace0fc8eb29a4b07ec69241339f2204ca7f9c789006a3fca955c35100ca04ca4ebc5c713ad32b601e8caca55314440e252a78a161e62952ce8b03f63842951c4751fcd4a8624d8b0ea4df49bc7c8529f825604c408d8480a53b3bec0ff8e16a53735140ff8e229d33351c74c81f91c494a6689e83fea52f006401280baa52b484c29a8c6aa52714d42d252918cfe0bd286cc67f0b453e1686c8f84a3a306fc0f050658cfa41928a0c1a70d0213447ed82f6990b14945c54421a49a32120fbc42103ed4456185830906ed2a1e0a4849294a719bc2e79291098a2a1c529845f1506445452c4a538bd2131433791410f6a1eac3ad9171150647445295291950a296c88a8abca51f443c47e4a87950e4a3c52f4c438cf2310a91dc13724754a3e31586f68de31bc48d346f785c217ac14d82310c9e1bdc383928da34e05ce0b982ac983b01540e746f1983a1bc2945c6bf0f194a262e792878cde068c14f928585e21edc8a0528388e204ba92fcef30c0e3bda895cef11eda18247b45055834e1342333c6690cce497c82a81dca20311d488049d781ee100a4e2c29f053a271247dc29913ad239e47388fb123d239e895829f053a239a895d12b02c9496611c9259058d47a62f5829d23d133c60d28cf09eaf19ec33b891c9203185c8e485e912010eb67958f6b075a3d5a940c35916d549fe6be803919fd4816334866701de481293ec5bd04a149ee33c867b15b547a633d91e8a4f314443cc525f80c6497a673cce71e960d847b45277944e1264512527599ce3cac1b38f68a4e714a41a542499b96374c1d68db4824304841244f61a21e08c45444a6f853e29ba5d4cf571e562ea47b049e588ce11744f2527188ce1174552526f89fe408a532caad15a62b0c8368a64a4bf19a432e86670caa497a936c08f011a0662935c047016549a6009801501a5499e030834ea41f17a4198920f086d49962a981f2a4c70de41bf847506a5498604c8198a4bf40a40ee525da4ba2d0422d8b0aa4bb119c22e8afca4b706a4818816300fe01e409f81410056070c139525983120a4a42cc1c1038621e47228858a4af154c0f847cd87063d6a154c1a10272484c3e682a8a38f0b4412091c6a4ab2db41ba5253866213443a290b2804300841a75251833e0bc43db8614a3e313cc27b85988d8747c4361524f8a9215c2926c1bf03860a42925c55322c530be2c98c2e8c2b19bc2e686149bb7376c2048dbca493006c01380baa48f47648dd87b8a3a3044c8e8406983a601a2922c1c3061e171c280423d847a428a921c465159149060a28402a47f05140b048d58342235291ec2b1169d48ee1f68494a47302540f95237a046125291acf691e560d647a55233818e41b6089906ca46348ac4fb922f8ba60592916c7af228148ae2e785cd139541b619885ef20d948a67798ee906b23b82631c4c118c5489e33c84d0a44b008c00f80d2852f049414b5223822610d28f9c6550cc218728afc62b22e247ca631c2e318c52d3e5a78e4f1af2098c7034071a2be01c2910c2cd04aa09e290fcd610c12359290ecca71ac20d9c6a6506da0da0f6290dd1811c95377e33b853508be167c384836a9b8b36e46e283591bbd3a8e75183591d3545de8bb8f30a303460471652198d461a5290bc493091a052481152158f1e1eb2909c67d09a148468268378850f1bcc143520f82ee0f62906ccbb1c5a0d9c725520b8a462e2a904c041063547f68fe8ceaa40f09e411f82d894db29b4555829d16154816079819897cf13bc2768be6a407049414a47098e121e6a900c15105b9)) (q (ReplayFast.packedGroup 6 0x1e6c613428581420dac3988285053629643758a5e8e63296c14d8a1086d719dc1b58aa1157a2a1452d8a110a6a08c48e48fb1221d0dae050857f14a60a1650686eb1429090e8ac80da81af06b486580b1015e466423e847b098e08b430687590e861c2406b847125a20f5400282ed0412114c050866d00d601e40ef84d70ca619448e587f10f6e0a1412b925b02b6066412180bf06d64684842840120460f0c13c80e10b921cc429a92291cee37447648e4b1e5a0a7401f86d68e6315fc2628677124e17a42b2915e86d719dc1b587308fe302843f5c0c522dd1cc65d7829d11f90dae2bf86770a6a16943ca873106d624e424f89428f6f15fc48689070aca377a179c535256d0a1633b88e705e61c3c37987af120214d449388fd11d6241c2f4811304620a123acc1270cd91d0e26390cb233211f423d822d035a050c0b182d107aa0014176847108a602840cc80bf042645bc84386770ca619448e582cb11ce08bc179870f0de61ebc4808535251e249a384c60d219608b48cc847b08e202bc05881ad098e03442cb83e72266311c11181c120363e4489c40d78c1a00141ea8677233211ec238845301ae24cc49189310bd214d438488ef24b60b4448485cd0aca18ac30892150c7d1c262e8829f0f6e184206bc60d07aa001426390cb016202bc8cc822d05da06b4336806b024e01e4384829f01ae058c92d813f108200aa06bc1a30142056c83a81990e2602fc06b47098346028494887130d66037a336c66d025518361ea8005035a432c8cc847b045a11c422980a1061a0f9c30687430e121fac44481a30a6a47a47d588508e131c242bf86770a6a16943ca879b0eae1acc399920f0fe2068c87c47438e86219a306c06b0c1a2224384c7e5018a4b52306c6770a6a1d0c30687eb0fe215fc1b587090b491d0e43b87e310de1bae2f492da8c1b19dc0d192d687ab00148cc847d08f602841ea88870ffe224c33f81a30c1a01ac96b460d86120c2c63943d5a33202bc05883d5024e19b21eac005219608b48cc847d014218341ea81c1037e22143fe916f017e031411185971145183600290cb233211f423d822d08e202844968aad0c1a02fc8b7460d95fe2be417681ad098e066489c815b028a04fc58283ff25ca0fbc78184291b610f5600281ad219602c4057919908fa11ec263822d05da11c422980a107aa247c5668ad30c1a066489c815b028a04fc3758ad88c1b2b4c05f821701a22b0c2bf92db14ca179c14a43d5800a06b4865919908fa11ec263822d05da11c4229867f07aa2514306815b033202fc10b80d1126e15fc198906b20da1d0c3a489050eae1c5414a85e50bce05b421b460da33211c423e8945128206b405880af08f6058c0c58143028a04fc375894a87ab068c17680a1035a131c83a916f0e2602fc35981992272037c0ad813f00d64b949564005835a432c05880af233211f423d84c7045a11c405083d5000a2c2c4678b4115be25444688f910c1a062c0ad8143028a04fc5a286eb87fe00ac1f780791e2e334c1b392e51e051836176819901a241a4596400587aa1834002466da3a23e42306c3d5219608b48cc847b08e211f422980b1014206b47cf83c309d6147426b83e70cda194c32891cb210a0ff456b860d15fa29b458185cd07de3be2306c60d093e2522306c1a320d217945948a730e1e173414e922c87ab432c116919908f611c423e80af016202840d684c7116e2bdc45a893f15963e448348b2701a2165c1f383e92272406c6238222800b131c86580b1015e466423e847b045a11c422981ad075200141ea860d25a2177c37585cd22ed1bae5558afd12564a2451446e9a5923742306c2ed098e30b4068929887ab49bc200830f045a0bb410480a102a2095c92d902702b601e40ef8199048609e482080bf0426034481185db17e64b44070850307aa18345608dbd03f6363a306ce111c6638146f5860d04fe298c84e890287ab10a41ea8d771ae635fc1ac8a6c87ab2d8402081c50d963e5c1ea83591b2207ec6e443d59b8e30c46c44005a19602bc1168759000a06240c5815b028604fc81a925b03be13e427e827303ea434c12a40058eb2131c86580b1015e466423e847b045a11c422980a1035a05440b183d5000a10a42078dcc800b095c0028db71dc610ac79c827117e6412476192b5007a24747af400584ae082420884131b7e36ec6d2827117e60a748248d991b7a4ad42da80ed03f608d46c786e90dd608447ce86cf1b0a00140e24ac1807a071448ecfb501fd1d668cc847d0eb224746db842b0bbe3ce248ec4110826177c6df4759884e10a420785df1bb90f561768aab15a2247444088830bd23e440cc80bf01a24b4456083310eb20f541c0848f207a370c2148f24a5cb02bc05881ad1f3e13a427784d703ea00ac32a81d304454b8e10b81e0a5b7031496d4f57922a244c48e8919123e15fc2f48f570a6a18443da875b25c31ccc907424389fe090c0154bf38a322fcc2b852df861a0c2427c84ed0ae20f22967d2cf07c541a606281a3213a036c320867b0d5a2d043a0906881af1acc06b52dd8a6a185a3dbc7b705e54b6e19892da9bcf379c7a1402189ea008296dc75920d54b662bf92baa5af422c06f4bafa13a24ac49185650afe2eba96ac7e510ce45bc44852d389ce13c42b852b7a56e1692937c115061e) (ReplayFast.packedGroup 6 0x6a491f5251896e267a921c46708c22b32919d24315b948be30d868ea45b046c23b812ea44f19ac24490d8a42b1764310520f82320a542968601235d480e6ea84171ecd47a629685f5235d47862c590a0a3a315242a5866aa38b09c431051b184ca108c88d519d8cc21954311439d81960e728bed2b5240638d42828e32a2bf39543048e589f033e047bf51598d0e3c5a8a4c41d1b7d44de29685f506a534866908d6096d30f145b44c13982609ca891c5090a4a30e270bce170c0e386a1cec39d0db5446e28b917ca21f1f2c7df4321864e0c84192506b823617d423b844c8e8b031422d906b0e8a1692885c1a5244d416e82d8102852f180414b508186ce42047fa50ff835e3eaa87cc63505954396118911b2292443a86fc52516ad1cb62988fbf03b915665ed872d1731027604e855903e543662e18402a1a714742f150a788fe0bc25c9c1b102322e4a836c5f7212541a60d180a525ad41462f4845f25b940f63438d98a07713a427b85e2a0430d541924ffd884e322a7e2c4cb21c93f062e082549f6316c407490508c2f11241a942b3856609520b7c56721b1037e1b7918481b303640b780de80ef19dc38787110f5e1e5c03b86169f13139c27985e29f0b028487a4f758d0e2faa792c1ef012a498278bc5f70c4531ae2c0867d18d61692750c67d21be16926d4d2b31b510eee1dd8d64920f24344834ddb86e6425211ac0ed0469354e8108e4287773cc41dd8f729a433cb41dd8f6e8e0715341d246f789f613bc2bb46ed8a124ae2309c3bb1c9915be27c84ed0add01a60e080688b3b17dc149423b84760a3a1fbc47b05e3021409842ab9a423a8471a81f91aa50a0e1418de11e7a105c7ba42839bb6108c2068f3684df1614919426d933212c4588417981d210640b9c5b107ed05ae28d919c821b0a6c118862b0cde173c78b86ed0f7a09b431f810d0e0607ec155410d8b9e18ac337823105363c5c3de863f0bd61eac30985050dda09bc8f0841f08a609b401e817302d60bc43798283234e14940858179021a1bdc2ce8f2512723f145644f57836204ba792c41f0962119c080928b0a7105ae14d823102d53c5e37786ff25193c0e17685950cd53b0e1698ffe89ab147426a84d302fe1a148d284910ca2134a6c2c14d1b092af60218abc9c0b077c1bc4377810a0dda096c11b035204b26efcddf0b591f1e3e3863e8e3b1c7425d4deb8c5e2d042494ddf8d06176a6e4c36d1b11370e14e92509b6316e42dd91a09b3306bc17e47c78f8e1c542f24d918bea11cc7e04baf975e0dd26c7c4ef09fe176a6c4c51d06492d06186851916811d6632a86530eb12ebe5d7832c9b0b052401544d983621362228c3e307ca19840c884509aff196c328861c9aef0f8c1f2865d21fd18ce0a790a68c5f18bc31985009aaf162c36d4d4f84562b1a669c0e123052ebe022837c968b152c2a6848c968315342804b2d8b5219aa3a9c7530f492ca61b891b08a8f1314260808b0a8e0e3a582c209237d2c0e2c58aff8d0616b257ec0931f912b661ee926695af0dbc19347358e6a0e3a568c3c5012602da561c26b238d299626284c114c92af6049802a950b007c8114a73898612fc206846b07e61d2c3ae4a6d811a024c36d4387898a13042a183868667131426183328ec31d842354a6581120e2252fd02d07e5296e0ab84ba87e7130426180e907e5294e1c487250ec9273e3448fd0866b014c19a42358b6a08d24a5c60f06d214fa4a4c5430719251623b80748d87484c4e7843681cb162c7fe912c81c7039407180e70d85250e17585f70cd50c8e04e8322923f019c48f49398362135249bc5f50c3924ce344858b09ae060c1f449318032009405b492b9f120772491cd4f1aae0d646b3491f8a620d3a48ec2b9224524662e0824e922b243451085cf15f124362e6922e8b87170c2df866a921309ac5af49079456173c58a49058b7216dc3354901834619ec94248ef833a442a063c0c7207523460d38f84914717cc2f8850090a30cbc89948418a9e2ffa3ffc6870de11fc62bf85a28f6f4714142475986763f040c883e88e8717dc8e5413f845a03442cb813e8b4b19f48a740778c96169203ac5f5089d000603b800100e91cc6168913688f31a1423c84d28e130d2c93986eb8a5a19aa370c51b1f3d035e22f80d680d306fc11140058cda08940d684d70caa466423d847108fa19b400290cb098e4b7c0b0918d00d2062c0a192cb027f0f9c80d822280d3059c0b0918d0316050c0a0813f05ae4b44813806900fe00ac27781c309fe176c13c406980f201a2030c06106991abe2c082848cdb432c82b822c8c1b068c2f243d5834619fc62a85e4841f160410786e1050b19dc9494005a0ae001206bc57f0cee14d42d287950f361d5c9704005a33211ec238847d08a602bc86581ad098e08b400283d50e124b4406b8285122e244c48c89150a6a0cc47ab842b1b8d0a1606b81ad219602c4057919908fa11ec263822d0c1a1d6438483d5000a0bb4238845301421abc1429139017e177c3368aa11576284429a85d11ee119b6375806b0cd90a1626381ad2332114c238847b219608b4176800507aa183438480b1015e1d6406b86af050a472c32990868d5f19dc050925b204e056c0358199017e1bac5508abb157a14d42f485cd01b218443d786ae8dd715fc06c836b8d66)))) (q (q (q (ReplayFast.packedGroup 6 0x3aec7418e01200a1f960fd8eb88f7b205440080fd104e18ac41e822b107619dc27c84ef09f606fc2b885650c7e1ef437f91570fca37bc13f8e188fcb20f4115883b0cee13e407e88270c56159431f87bd0dfe13bc27d8571102a1fe43f2481583860b4c13947f981fa209c01281bf003220048ab90d104fe07e40598d1a8fcb363c77e45d38386365c1308d7289f317240e188310ba609e441140fd8386070407e82cd10e503f641181c30382206440084ff09de20c42f180fd0ba6070c6d081bf1b1a4104412827f1b59053e0a784f88e0b164411142c78cb6194c1668a4b058d1b7e12282ca8db304f431682af040a1b7c38243038f9a0c0c36c47e38872311a3e9c01b0d06375a3dfc6190c3619aa3a0c991094e2c022b7c03f0add1c062f985328d2300fc074856f97f60c62205c40b0f7e15bc3a040b5816a010c7f346338342067c0ce891a89f3070c0e0863705950dee0c8812e861f0c3c66683611e090c3e1ad835919a90c3662a92908613069486b42ff8d022342013c5ef09f1006e00d8027061a19d41bd802710b6183438987110eee1e5c8a988cb10ee309a00dc30d06f6006c187906b004e0c3433a830910b6183438987770e66454c45e87d3113e0cc485982271071009e17f8027061a0dee34887f885ff1c0445b830d0952232a013c701004e0c3442d82ff110e12a4419430da136006a17fc01b05fe1a1c013830d061e2184319870706f50c2600d83090fca1f8c23e888f102a216c01382ff105a08ac4438890902b006c3f1847d111e216c7ed87e48fc7205442d87e5004e0bfc416822b1122221c3f14815826201ac00d88152136223a40ac7e50346216c34084d1102a1dd44448579255a1c5c416486190c220e483188ca902b031461d480d8e4a437237cc6f90d991e0e343868304591c1e1678bea86171744943430986120c2c8ae4615810a078227ec239214513b62f5829b0c290dae06290ea8037006c1b58893102a4a3c25188aa86d712cc00dc01b251e0dac44a849f112d0dae1b5928900370dac44984fd09da176c40a801b0b9a0c2442d878308f62034185917686d70dac94787071166127c4614707a51e12a424c88aa8c9f193c38390c491270544186830f06d6129c25b88ab222612340bf865109ad223690c80729117110c30148219a9a22346ae44f987de488a189cfa71759006e00d88cd06264a3c25888208627006c46688b9092e231a00dc88b0626006c44c4313911622e41898893118e4a3c27c489391161f4c4528309061a0e0c7934313862628e4449488d882a3592445d2df113212cc45c4819859e2062443c1a51d4121ae2e7886a91070694808487f8b0a494a3ebc2d1222113e61d484ed09f20c2418685770fad21ee115857090e70b0c162817f0ca20bf2203c4071b6d21be0d4815f031204ba42dc86f08a60c24185885b06ea21ec447485b90b6116c22a887290f74a4c45948778afe160444f92ad107121be229886f10b621ec22b845f10ed21ee44584592136224a42dc45310b621ec45e88a708a621bc4468465213622fa43dc8a708a61184437888c90e721cc4454877a13622e2439c45310df0c24185837490d7386c74881f91a7d219e061910c90b70c2c1878b7a909b063c335482b83fe388240ec5f7052120660a182c2871f03a4560401180221cf41c7480b8a4642023fac5f718791f8e7fb888e8f9b149c60e478386120c3c2058f3f0e83378c20b8f768d2312c424c86908e0308ac17f456f88a64b0a2b1c1a501b50bfe17f92b310fd1146341861c85ff0bfc405928f10f60014435887308a21f4c437838314721d02228c2ff10160014439886b251e21ec185830d061e220c2b785630f9a21bc228887707de3d9217fc81d004e20ac17287e30fea221c17f866f103212c443f884d10b61e0c380914a90b71304262887b185a21ba426c30f061a216c319887b094221ca40ec30d061e18ac95a4819804e20ac185830d0af616141f1886e8feb426c258887e8fc712e443547d7a4923f823e9c30b061a4a323a0c86b06120c3486388668d231f5c94787f4804f0894013444b8afe41921bdc37b094e12c4461437b903a126440c436b86d612dc25888b286d72054254881c85ff0c2c18785eb0bd221345ba8876804f089c17f401ba196009c184801b061a02cc1e542ff85fe21ac1b5886708960c4c439436b86d60c24185808508f60dea225c86b110613b427c83090ae6159c797436b85fe21ac3f192ad10de220c184887f0cfa0dac2b3907a86d71f8c0d2857f10ce0dac44383f188ce4a521b5c7e310ce1d1443b830f20d50bfe44192ad10de1f8c184830b06d601ac95b82ff18e6219a17fc06b05fe11fc88a42ff86aa21fc33e81a50afe1f4c17f8887089621dc2f4845d09a20f5c3b9876f0eea1d5c3a08579182a45440298089005e01cc35088730d22043c1f8843488970c2c187811b08ea112a95bd2ad10de220c2bf80c5000a4434405436ba55a21bc441857f0fc60314959887f256e0dac06e52b7833a001440552ad8b2e4ab295ac85b0c5218cc43d52b3893212c443d928f10154ab6185830d01a20faa949c30f08c2119422b88cd20d622f27edc68122a63f6c306528f828a444a946c58b07c54a2e8a890b918e94a2686592dea50b089c0f9526fa18205828fad1f504f549860d49138a47f) (ReplayFast.packedGroup 6 0x161430687130e161ccc7f590e318ea207c42f8827029e189c4608781090e05f240fc1e500d10d7e0348673105a450417b909f0e261c2c25684a909321acc3998feb0e2e00bc44d90e3216631d41af91ad18be1cf2402c06905ca070c0df829710e621d4442845d0bd2402c885466d884220a446444218cda108440f84b711691086336822b08421f5400882d9029e18a625387f2884319b44a2801104560b640a788650c5210842538810884301a4314842110ee1c4c24388608c5301a406188170cea22ca210c1a300d2161426282e509de13ec33a88770c521c4c3858b731fd61e040858c750bce05f42108804928b08ac16e801091a30d5c6ac48cd84560b72336c069041219b2463c01100d20b3c46388cba0c61f7a463c011059e01a445f81a5000a230e831885e917f42ac03448bd8d1a421a45cc06519b122de23f8c3c9167029484e48ab91420582320c651215d0e0e06281a3015243241c180db0c82439c35648a7819e00aa35ac093008e0f0c05b453f80822dfc312426f957e277c530826f159d14f622a9140850b1ad414244db8a7e136c29e46eb806201ca294c5290dd5006e00d8dea914b006c55e462f803618ba451c01b1b09228600d90ee913f006c4514899803642d2099c01b0265108600d8420912f006c92d4895803630ba449c01b202d224600d90428f93006c3e4488f80363e4a429c01b1f21048e00d81228057006c015450180361402424c53522cd1d663ac90668b3f167c3258610900b004403481e510920b440a78805094e214a444c1fb03fe3452440cd0303fa37a243fce6303f2346a426c18d10991cb6033872c90f319dc82844ff8a162d62090c4ff02411b7e0a386de90e31a0482a46178a5a185a42ec47b17250ace07982b29077144c7fe46ed8a2e1bb211dc50b1ebd047608e823a82d70f040b5458f812224721cec58f0739200e00d820900d2412a056c037015904862fd81208fa3116c43f46678b7630d22eec4b52561160e2958666861301a40f2883e858b04f488141c98cfa0c220dac0690277082411640eb8b0219f48788ffa802301a40e18025036a070400c85dd058a217441d80b3257a21c441288791102120c33a887703ca200c315870b0e1a3a146fa8d1f1fd61bfc3c7803918ea452c157863f0fa220440ba80eb02762e5c1c8820d03923a542c1801090e3177400c802510ba02cc41d8069038221c40f28d1f1112202405287e0911301a40f288770e163fac37f8c75212e452c40b8c2d102121c642e82c510e2201a440c8070962217a43cc809096221f241dc85d03824a5c41d485d80d2070443c80690bba0b14104822d2196217c254885c90f3079474b42c583860704161817f058a19440a1814f09ae2092432c879094e202242cc84910e62192140c6270c5218ac42c417d8e163fac38982e50186068c3d4828102f921de33a860d14821f52439c1c3037e2072438c4b710b9218639990e29027127c409480380d206fc0e081e51cc117760e185dd04ea40f46c745dd8456177440188468bbb13fc0e184ef1c0640f42ee480380d2070c0e088030ca20b14831883e90073ffc4228beb0962200a42dc18105f920ee37b8e988fd3070c0df90408fb3046c4a2419f8cfa15fc81c915081fb360412d8e0a80d31f6407e8069044a1f8411387fb033e1fa441cc57f034e159495d406980d21f6407e819f044e0894436888109de13ec0e085711bee15947c240698fb203f441c82f70e221e5c41d80bf00d215ec613483b8b3613bc27d81c122de028441d483990720314340909d0142089c41ec4ef09f6070441dc5711bed20e60cf822711411f663ec80fd033e227411388c9044a21f43fb81a30afe07043f58eb1257520de25487ec906b19d430648338aca43d2418ce071c26096c6bc482f89561fb2416c4a910e120a625488b4904f070c0e091a8904b209c46088251035209e4138817092e204a413c49b095622a2412c4a1115d0c360d1867f0619208e0d192908fb31f640028823004a00640594823904603f411384ef09f607042b88e9890471f6400281c3218619440e081bf01fa1954111818b05961a3416c48019152129c40947f983464b623ecc0fd1262089c27784fb03821ef62b98df6833f03442cb806881fb067c07e81c10dee37da0cfc93101fb03f40cf8825247e20d207ec7f901fa208a0cfc7f901fa208c07e88290fb21ef405088270cea183438986b3033e20dc8a8882f20fe194432e85ad01fa08b20cfc19f01fa20a48658c2d107620bc2b292d8833f03f441481a7033e20dc0028800904f20d4412c0fd094e200424c8837219608b23dec7f901fa1ef4411c80105b2053c25388348f7b13bc27d857121961ef441b47f9804a00643fc80b3038220623fcc1c10ff2206670f8f7b1a811fe607e88290cea1f6430687130d6608b43fc86f7219620dc2d480a1078a454441786db102b02fc84e47f99c3e1fe40fd8f128ff3070474b47bd895220c227cc4ff09de178a07ec1c3037e03f4820882481fb06bc3de80fd1046205427c88008fcb19c42b2863e89f312c47d6883681fb03f4413823109f2070c27d822b10761f9470691b50aca382a3f2c83b09f213bc27d87e504ca15942b881c31b3d1f960e184fb03823aec74191b50fc91ef627c80fd104e13fc0e181c1107a1ef441182310536)) (q (ReplayFast.packedGroup 6 0x116c59844c780122b0225ecb7f238d121e11281ee873f008c0fa43858e4a1d2c5b742df8a2e099416f43039292003c0b942df982e48220cac509007e0c6a0c7c6250a2e42f49044187865e0df2088c111030e127c26484c7096e12a44dd41878222131c26489af098e132485f41218afe19f483780bd0b4504460888c67024218a40888ba70606063c0c3816102a20ea42668c9716d2450c87484f7205606545e782df01d22fdc0fd8c9485bf00fc28b92090e461afc083826b177a07ec64d4195989e18f4625412182222e9c0c7818702c231740908413085231a48748c448243063c0c3816102220c0c09083c518cd04860c7818702c215cc0888195098e40ec8a18bc718de174c0fd8a3d17e247741cf4111979e2e9c0ca84c709920444254849f148e09945d3841317b218a2088cba7007a06dc18281950606063c0c38161016202bc2b98151098e132c25e84c9099a174c49e8a3d164a2ccc5978265090a0e14243812115920b7c088810f17820402090c4cb098e2cbc2648b33059e2a548728a77024240ac61445d3831e061c0b080a10992133424c8673164624ec06281a50b0a2cd484e8d4e8b0b03142bf90a8832b15cc2c2827118ba095c0a88c83174e195c2e981950cc7142c5604195832a198c14984c709922ed45e98bb9082609fc53a849914ed193e01e8b8a8b0b2e9c2c2864f0cda00fc34f466d8c9e323c2c2862902a219b434fcc4106e640ca336c35504ae144c82d464f9fca1612314cc5b174d179e22f8b2e8ba7132c26480e107fe2dc22c2c187032a04ba16fc2df018a20d40d18b948ae7061c0c781628a7b12a449d439f981a097c5d043038606131c264839f1636127c588439f89520e7a1fac35f1636129c4cf439f89322c3a1afc35f09564a821afc99d092e2662184c4f709d615ca181c30318ce0eac62083090606319c1d98e39170d0c0e62883028627004c5e84309860632241d88c66860713242668fef073e0c0c62583bd16f90c0e1db83b9171d0b962f79222852f0b1c92c82930ca2216a148c5ab16590a062b5856d0a01098e2ec85d70a0108360ae8fae84070c4c8c3417d84d23ec20a7c0e9082e0fd209ec25504a209c462440eb841a191c862401981d6053c0348209045a053c0be87e7027a1f6c00882d3003105f6034813d0fb60044104822d05a612e43ea414f82fa053c101814f0fce12b43fb41b58316060c0b0414f82fa20dc3fb90cb185a18a43ea40eb829e04f40be801100d206d4115826305a60b3c423883f0612159416280eb108630b44224263829e00660128019016605f427784fb20ae20941c8887b079d06d60da8263050219d40d185e50e261acc03480c3037e2e7406e4281905a21f2131c14f02fa30b48658263102e12dc4004263894e204a101c6f7139d053e37b8931038237da09ec13d0456080c09e825700220b5c865814f04c6230424f88ae84c7126425488a88407095c00888cd027b04f418181c304063aec70d825f0501080e09e81c30ba6098c1358e00827b0a5c09e817d00d2070c01281bf03820064172827d103a0a4414788cf0cb606241658859058a080c462893120fe02ca172c30300d2070c0e0853d05ca215c11881e506be099c6f842e58a7a0a9c2c24203827a0c0c03481e505ca3fec1af855d0dc6099c101458580d208241168257002213bc27d858505b514f60348209002213bc27d822d05f614f438388630b0b15c417280a1118e24c229ec4ef004a13ec00c80b30ae20b960e181c105ca099c12e8d051be207f470542e586060d7c17281f909f307f472f42e58606070c27c8d2e852f070c14b82e504ce477a172c29705360c0c3f48857053606fc0f082e5010a14d442744f98606096c12c8d8286bf070c0e08e8704b237fa172c1c31da2096472e42978606070c2e78ebb1c36097c6d6413d80d20b940e181bf03821fec2c082970ffa19dc1af87f3098213e43ee8291051e179c32d818905961f7c316813d0c9d13e61af87f30ff60a5c3fe867700d216041818011041200940e08019053617ac63187df045a0b3c059886a86bf0a5c3fe8069038606fc0e0814f0fbe41043ee829b04620794741429786be11f423b87f70fda1fbc29e829688431c1c116435f8606188214bc2970ff50c0e12b84f88503070c6c18da104b236b20bec28102fa20da14bc7e1052e12c43ea417d850206940be867d00d2159486b80a10b3620f2140c303050205f41af801100d2206c16788c286bf05f414088bd00d2418c403814f1026205a181c069027605f214bc01100d20b3c465413b8b3604ea140c17d05020a5c3ef906300d10a5e0be819d014a22fa140c17d029e01a42c088670c5105f6140817d08420c0c2588297100d0c0e42f8297829e2092140c28102fa10843ea882f0fed0a060be842100d20a0444e881b03ca06740528c7521724352140c069018605f4336822b05022044436868111650a0603481e5251631d40528feb20e220220bec17d045619b20bec42102fa20dc3fb417d80d205f414b84bf0ce60c0c436828110961614402430385ee1c4c38584ad095212643998feb113601a487190b318ea031c8d6873d0d3e1f3214bc06910fa227433a909f0c1a1c4c38586b30e663fac38b90b3018e00bc0df81c310aa0a5c45d8331060505f603482e506be21f444e8675098a) (ReplayFast.packedGroup 6 0x36de9218aad08c62a8a6d0c4cf095a3682264c46108ce13226d5c6570fc13686254826c979f2f3c2d14d9ba40a09326cbc2b5049d009e3ad802699ab228466a45878b0e162413191f29b1f456c2008c428c5306ec3144d8d8a5230326c2c3c118092dee1b08cba86870d041a18b7a9ae7228c247438588260e126b5c189013e223a5bcd19316f135661b8870097db14646974b7997762de40fc8bec9aa712c44c54d518ac21db26a7c2512355352e75481f91ac135266a681f91d3535165589141162113f616e84fd05b134f6072912d1a7300741a94d2f8dee176a68dcae31a362baa693c03f19e917f62fe85329a3f354c6864d1d9d1634cc0fc8e109a371174573485585d206623a0c8550e8134567448e0f03f63b6a43fc87f1bdd2f163298bc49a2301048914d0583f607fc6934d038c3a45ec3114cbf996e07ec65f4cd984ae177a66ac84f05b1333e27384f30bb505f6018817c999b099c88d4cc39d3638b40fd8f2e9937330c0fd8cba992f214c0974c958aae07c2647c5570b4532260ff8e54916b34440fe8dfc8223044445a81988dc735fc49b86e2990734f464181fd1be5320e68381fb1a39213608d860285830b044264c758a9615da5adcb5303b900065ad8000919f233c637c85f04ce3752634c54d0db5319e5be829298c72df48514c5f8a9618e262ec09923a518d604c81f48c630b2c318863498b708e416c4c578cc2195430f4bd18ba62f4262ac63105952c6e58d87dc98a33b843048f30829f369c7778ef71dc23eec816814e989f1464625c7e90ae13116827861d0bee0772620c5571881310e31b8e4481771c2405d44fb89f613bc2b84c41857207c261dc5c3204530e61ca86da986b285c2e78adc985f443c7db4c299ace18246b54c1d814a25b260bc6870ff93036088835097bf2f7c1a74bfb8c521a7a5fbc5eb1b852fc690b83fc825b11d40964bdd85623efa5b8ce1916e236aa5ecc429100d2f4e2a58bd18c6214025e7cfc50bfa14025e3c4b112c521ce4398adc978317ac14d8c4291a323446a5835d1aa123461b188d0977b2ef4714835d1c652ef61b183571c7d250624f8ad491ff245c4a0829d11fd14f624c853c8497092c16586358c6a14025dcc24b059618dc1fe4bb59ee618247b74ba7a28a3e025d0c5c3173b195c8114b979a72181c69d4b95885210ac7734b93967212c44da4b8f895227025c3c6091ea20d846764b7f99923bcc1b08ee896fb17fc2fd8500856f082403482ed03ce0adc429819896f718bc5bac8a309252dce0fa84f704a915562aa85a296e3097c75c4b6f9aaa35341ac8d6096b3395471883591c792cce2a78500965b168c16585c10c052c8e15b809917852c6e15b8198961f171431c4a5994b20a6c5564afb8b22224c57d81f4889301942244ae9812a034a498c93115d23c843058f1895d318243078f1c957b06a40af48af807622ba53ac6091e1129ae7808f1106b23c2a528c123232d293e7518ea8949710e41a6494599a2251478848d7815602a446b48c7814a25fa187c30f118e3bfa4a2c3611e15250e90f8d3692771b6c48f8c7292633b7476c86071dad24ae3f4857692330de4220837e9213023c059489d913a3512482c1c70376170414587e90a0123f60c5818302c5110e221852f051a11fc30148cf90be35e2466c2652305232e28c8576919303a448448c79e1a0d9c66748c5885a09ac88d48c383521d42460c4ff21b6136a45fc523115d1dfe3bf8f149177214c3ef48b9808e0f1c05b48b588820d32457c509187122a60938129033122763048d48901b20343c3489b8e1202da442cc3d0c42146444f487d9142066243dc51d231d21de4298fc290eb23f4496829d122521ce14d8a6090db0a740b2486b85ba47bc13c486591461242431c26504d23962430c0e70daf09fc36b485f84ca09a4727485b8a2a2f7242ccaa9053a29aa3bfc26b1b5d1ade2e08250874f15541d3448b8916213234cc2c103e913963178492870b03a40ab8037070a1adc08343038a1a150c18284850b621dfc27287390d320c0a265c4cb08ce117c521485790ae099412c8d9a90af369c12f8eb687330e642474855896212644c7484f8296051c015484b88b62852224c449149d211e04d83a4908b4b1491a4843830642da41fc2eb0232066241ec47d0d0a3c5a41bc2ed023606a43a8812b00fe228214bc239059a0a5a417c36d0fc520b60d8811b250520a61668ffe904f145c90448259006088a40fc2110139018e031805f033120761b3911a829f16c40a7481780a60d843754813806e055c7dc48118a0e3e52404c3fb0801201e4038ddd084e36da403c40f082236fa402c58b0db60f9c91c4801813206623fec5f70c391fee0d58143059e057a3fbc5650ad22ba23f9c519184640ec2db85b9052215c23f7c5f508e6188a088c111117114a608885288523044414847bf82221efa3f6c11112311fa608891d08fcf044491347e1822243623efc11124c11f760888f248fb704447e047d582223c0a3e6c11125311e060888c568e13044493645c38222170a37bc11112091b8e08887088d3f0444495466d8222250a2e0c1110b8119ae08891388caf044489e405982220162314c1112051174e0888fd48b4704443354199822206622b9c1a9231a04ba266c3e714a10d7e256835e8997289c22e8a228993))) (q (q (ReplayFast.packedGroup 6 0x3a141274da39b46055c6984d6b9ad60a4a53aca751e09388e7118e26873f0e7c2d14d3383a208b2683c0a911a5211e699911b1a0d088611092388437086c1164703908e3b743814f9383a20fea7c8c1df2421204630488109f17020403d802a9bcf194c6f34f85834a23a27c0d12b24be182c3078f7091ab069446a4e238c12388a628c51b06fd2f4e5e982c8936b3144796497592ea26d414e89829ef70de4334d1bf03c1065e0cb86690db53dde19e859307c52c5e2318459162d3d2636d83e50b260d42751cea30f952f3e5e7842b082237327a1c8a71e7f225436d4e37a3c6058201cc0391c6700dc01e8d0c807335e401c8cfc979f37542098f66928f247c1f383f48a7b14f44a346ed979e1bb471b85071c6536ae21e843b1b553ce645383e8849b0ba41264c398056229c61c4b939b6a37441b38cb0928f251c49e41a1834213424a3c49f128d2e3e5c984b7171d3836706837893ab00d401f8ca8893b2c544ea8b0c87eb311c7db91be86bf0d7c24e83f49e6b10e42004665887241320afc18b0306057a226d00d0cca1132792d2751e4a0d8c1b48cda9e4b3cb41b28ce887b70f6c1bc48a78196229a6cdc05f07d12cfe7b88f3106ce33b23f6c1a5089517f653787da88af119422b8b3e8bf30d142fe43e18fda17e41f08d9a857f066415f8e829e4326cc4c188db0ff226925e7c6ed0a2a142c7a145dd893228ea1fac35f0bba0fd225ac49915e5113608d844d0ca62f3a24ec3f5093a12d44dd4f1f828a123a6ebc49f137509b66eb826c979f196c3308bce8bcf179c5784f1d814e03626a1cd431c59379e32d86610cca2f3a423c54d108d215642a82508bcf13242f347558eaa380a6eccde71e6a376420a8dba9e3726c4052893c8d33026434c439f8aae0af41cf87da90b32164584436b95462b84492836b15d93c665138b09053e2aa2768c0510a4a3b4278bc45305fd25c64b8829d132935be305860f1add36866d0925096732b2453b829d167112565b284949e1b21cc0b28a17053a280a575cb1f08be2c5a53fc1b11f5521ce4398299053e29fa533ca67153e0a745754f0996fa424a490c05324f10c2e54f8ae112422bac571830b14393c0e4299026900302544004eff9086088a77dc1fb1b253bb600b91ce9dcf48e458d4ee5816202bc4294edf91ae40520bec6090a0e05f269cc39d1a711f9e21d87e69b5b47f48fc81fb23ad161e2c385ac918f231c4894da58db6395406783508f8f19d43e34cbf997e335a5cacb951b4a109c6d6439ba32a323c5ff409f8736027a6b5c1911ad53b7604b819899973b741db8cca9dbb3b941d58eec9db32d8472884171b012d0e2538b429daf3b845b08e129da74a947724e0f9c1e2d847694ed1a03e14e2665c3b11dbd32ae665826b19551be60098350854b0a9437c81c49d8f3b1c05580a911b53b1e4cc80a5125d34ee94e8d3a9d63247c7584ebf94de0942224c5690db109861308eb687d711241f54ebb85f631042d141eb83d6088a75cc0c3202136ae6d58198852b2df414a4eb187f60d2c8cb852d052937fe2cb8dfe9d4f39247b581fb1d4d3a760fd8e9c9bff03441114d138b4614a430144f99a2613e46ff450f8a12143c77d4ea38b4e275a404c809233d2ae62b28ab896970bec17c8c411696495c7c585a3051a2c6a750ca6f04a902f63f880bd18293a5e3888d3f8f2e3a225cbcb971a7d0c2628c83090bc13a566f88c229d230244746c21524c93a2e7468ef503f6384a130cef704c2384a743c5f51879309e7438c269d1315942d04e878c8e1f923c9c5650fca1e4c2d04e8581e60b22741ca6f04a5398e7ba80b89cc334c470781ff1db5395644a83e29c8b35841ac8d5488371b5464244078836107c2034d679d8e3b041ac8ec89913359c6448f7e9c5f4a6c78f4df189ee37c26a1c3631c9520ae78d882b1a851dfe3bf8e1e9c373d247174c0b8a1614946054e039c36380a2eec5dd136138fe7258d6103fe3dba71ec64f1ba538a67898d4103fe387a710ce43076a393270dc3b9257d384619e83930a0138361f3904c9c03228c24a424b828e092a6dfc15d02b606625dec4e720b129be0778dbe8a6716242994807900e10ac5374b59977a2d6269acebf1c020eac69a4dab891636aa705d27d0b7a215607980ef10aa093a2aac55507490cde19b81d68aab15442aa4e039a9a0ecc79343af9e5a0ebc7ac42eb85d617dc3f44df59bea0272700cebf1a6533ee0208cfa875f0ebc6b04dfd8aae1efa62bc26318ad37d68998fa498b709ec62d82789a4f00ec6934cfb807200f467d4df38b4e0b6219bcfcb066d37c627585709b2f2d041e54d0f912a0fa2528d27f006e343a0bec41902f90c2e22c830a8d23105c348437b83060dea010c02114a104f62de813c909319dc42443998b8a365a0a6c14d0731295e08c90268eb3010452b428180320a0230bc46f0eb1019603286169bd7020c03e8de9803200aa314c1c70c51378e20c8fb081c70b8c071464f8a4a193a6eec8910a65375e6d084b9136136e66dc841f229136e679f842b1b71370e467916a98cf09e4159827a911f0a4c926888e97b3319c0df828e94df104c5ec8f389133493444c4a5994b20a645374dbf81e606624eac45d1621179e2f38b388297008c0a590e0858708fc16145f9849a17e4127410d93aa27ec4e6810d13b1) (ReplayFast.packedGroup 6 0x10842c68323070516368d590f90cba3f7c1f14421a2b60ba400c8c47181a139c27884f31fbe3d0c02181e087cb050c1748401215e0ffc8118637188642142798c0d1be90e0e1f1822107c90446066847708fe06a4088840102860584857831307fe0d3431b8c431bea4212088c0cd08fe050c17481a9084222a441f816305d2050c08882d1059e050c937915b18e60dac5e78e0b10620e0a210c0cd02860ba40d4819102c2226c0218842819b050c00c81a9019a19ac772913b107e1adc2c682150841163600c81a9019a19ac77287fb02860ba44548abd22761adc2c68115107e245c32881e10422353c6f88df6922f0ba441f88a9122e3a543df82b91bed245e30e8d7f0be2353c467c21103c11636341908f0b1a1fcc79346b7828600640d480cd0cd63b9489d82e911521e0c0f0904f1c1d108632e91f30587382c16540cd819a03443c182c3019a034421042c3819a210c00c86830b1603440a182e91fa23c9c072807f0fe6229c16882c2819b050c0d48161015e2c6c0d4814302c60b3c0b080b1014211dc23e847f08a61adc46781430352058423f90bf0199233e5e7822d04262ccc40146b78d6e233c48b8ac9159620cc55d48cfa28224f459b83d516491ade75f85651545033623e847f0352050c0b182cf02c202bc058819108ee114c17488cf1d7e1594551821b045a0334109880316661adc5e782b50f7d233e23f81a90286058c16781610162064423b82e902a2086c11680cd0426200c1a680e1166646e491486e9056a1efc90d8807119e1bb45af50e59bee084c116504f9f12413a58dc843044e015a0c6c189031a2c6a871ced51e22182478a4c0f84ae303c3bf41eb8a02224c0f54d598cba35648074b9f8b622e7a870c8cb16c615245a890dd8a3231d43df40f18bea03c21c1c3831439436642291bb1e494346623913315d9431e1e0908c924f24b4493845d12514316011801503ce209285fc51d21ed42f65de834ea1731cb462350b784ca042285ac151224942ce28d91789f533ea47e64fb59f6a040a835c32b09ce46bc594906a8137026c4544d059a0a14447b750af8032005c00f8bd7115538de71b8bd704a538de71b81668707287c50688eb0706289237cc325064e139c37c41d383a608b2855d2e30459425e5ce819887d706441f55081a35e35b272ec1df1bfd385e70b860f0c16397283dc1a51f1d2fde0c5814317ed41c60b4915b223d419e5d78324925724ac2d6407780ee208a830c5f508ee188a793c61d0b5a17c42f982809a030e441e591051eee0c743174cf783fe384a67accf71a0207ec67a4af19e5e0ec479345e78b4e0b6a264c6b101b103c681180f1025d115e2f38af10992115a3efc1c110a607d40f988030fbd416e49680a51329366e91c86da95db46fc6cd81dc80af015c06940f9831603e2551caf715462bb43fc8924957315a455c5059831201d25e9d2d31ea62f4a82ac34f08de0d4a828d2d30a3613ec7a98630a09733b47b883611ea1410e27b8fdea073393c7b981ff1ac940ce2b491eaa05b0d846aa502b8ad215945905029a5a613925cec43d1739073e29281ce8b7f111429685bf0c05407e0ff8e78a02f383c0f0501589ce383a808c115025d2fde31a822288cb11945fb45298a520d42286c5110a1940360448948a017100413c4a7194e22c5414e8ab094d32a8c534829d15f14016910827a9ffb3ab40fd8e4e9fdf258451384ab14412f4e0088bd29d7f2aac8a08b069c1f071c0dd8fab206a1a7a5b9c3fb20da12021d1c4f707450aee04c8a6f05762dca603c0990576301c7414bc794de3afa516ce0f178e28b2540c299053e2a02436c86d14093f9608d812e9d7f3afc8f8824c9063215c4184fd598b60b725a4c26916913f2e62382231bfe49ca7e0c65b0ca2313a6b6cc4703c114366828e5b0a1a3972682c50b0a0e141472f484b9096283203bc53500ed22d66b688b51a0a35b27ddce4b1ede07ec7544b3d960e2cf422f8b4681f3064407c88a69a5307ec6944fb78ce61342749c1fb1d2529ee8528a7a9f6334346b28ac784d633f2482cac7094e260a35bc01900562414059424d849a1ada6a4cd491c5917fe2ff87d49dc7104c7714d6b9ad63c22314c62903b93eb607c817f025d3e9e2928f858c1e4182711cf85142d383e25684b912d5375e3bf81649ad7070c6314d1d9a3a28f42598a2c9a3b12b42548a2a843b08745744c13913e11425dccc1304f50cf619e8d0e97371a9c5cd4b4d83be0dfa2eec5dd0952127c5234905914203e22c2c1c112090c0e1d88302849719c42c240298052092a599c401177117e62c985f883d703240f542218aa60882596c1c116652bee1748b2c92770d5449d46e3969a1b8a482cafb24c90c0e20883028387070c482401b8a32006a5dcc0f5177129d653a8575078e0ea41aa8d1c94eb29d428d8f53103126be4d784a91bad29d653a82251ad602147bd4d6b810a43fa53ac575010a0ea41aa877f045a0784108827b14ea059268ec77f1f4917762ee8a3c96fb3a341cf4b4381120e324e0cb7d187126f65a189c1093226f25bec33f1e7125f6831897c94eb383c5b08a751a392cee5be8d6a953327dc54c90631675383e7118e0e913b22746984fa59e022d8470f4f9583aa088a782c0a512d53b768e6819122693a160e88824968712c45a14e2784a2)) (q (ReplayFast.packedGroup 6 0x6143e64781830a1e02384c1850e11170e0c285c28def061437b469f830a1a7a3a8c18517dd199e0c287508caf061433345c1830a17022d1c1850cad01660c280588b0b06142d14199830a06622a9c18517410e7e34490c287370da48fb4263830a425a11ecb35094e26ca0fac9af094e12dc85d41f3812208f4892839b11de07d45fc88cf03e508f61cd88ef03ea2fe45ff809101621f7c168823f04e507d60c280910382176411e81a91dca03342c2812f1bfa07d211ec23d01224494098861b0c3206141318553191d098e0c285d90bae02440e081f304c6224c3ea839f0b1e09ca477c0910bbe40ec5ff81f3019a4494467439b81720e6c2ef903b019a2ffa1cdc091017202dc021813111de033430d86190bb216141cd48ef812202dc02180b90352333c4679016907b36f471a838f1e6d11462148cf8861f03144774247924a2bdc5458af3058a278a088c30f1e66091c11e8c93002e007c01185bd022204648368019184640ec0fa8f5910fa3c4c77692bc848f091c187c111207a1142123cf33048e08f42f1830f03be41b2187cc370a3a044481e80cd107a41b42fb8d330d0622dc61e8fd308ee311c1878740986f04448ce847f107a08f4066851d20da11dc62381df061e3fbc79f8219061e197481a82c924960f4461b4f3f9e66091c83680191e7e14ac8f985490a32140279fc23d1e66091c7c58111207a41b479f866c9f17308c6bf4f3f8d0634ca088cf3f035e044279fc23d05ae17dc06684fc98af033416b423d823241b411e81af259508f683681d918ae3ccc79f906d04f61a0c00c823d0bb222440e185ac9eef06a49654f5983064b2a79fcd3320d9385e1b191b098af3ccc13884518bee41b42288d328b23164462b4bd18cb62f4270ac0a522a137760c28c3d21ba114264bc1851002325a43ec185035221f26c2c13100fe325a447cdc3232220c2308c6450c21091600b8245111d34c680e863e820f039c12d81069a13384479f43ab876e0eac7ad4383a26602741c14cf9884e37523ebc7d7237d30de76f8cf91a1209946984bcb830a37725c1c07902552de620c8b828cb3385c8af8e1485d301e403f884e837718246ea4185830a0ba40dd81c703c2011437086588ef31b3c3c28b9e85db09ac5cd4233810a0df20c9c07900fe00aa0c2cb790326061417682330cb236143bc8bca9777142487e4b79846602845bc81ff17752de65bc8c369e87146444288910f7d3c1e1118dff21413bee21c8b64975b18245d64e1d9c3a3c1a375c3690dd50e9627b83a48e3f0c6438d86970e3e1e142ea84e120313a4e1b391229c3b3a4c70e46e59ba63bec6bc44f589ea35e40188cba850f0a1c3724c95a4ae0b9a1f5c09d0fba325492b83eb0b453c26291835d0a753b9e8bc84e716513afe1388c929d7714443cc8ef2973700f442d918317361b42729c3b11eb102d608d87090169164e214859283d700940f5418d8316063232fc50925010afe32f82be9b4b04548dc43eb8cc20faa10ec05f043923562a79052834f069c46a4895912a36923f3c7e718750b9e1738eba928312a44a042bf8b8a0afa705ceb12231377640081f29b4325ac25b8a3c9b072584512c4a714492dee7258b7b1c7535ee6bd8d830826394a6bdc411085635ea6cdc841258136162a791931dcd32667f4822c982748547cf4c0d835222aa406c51b1b091ef67fe8f728b270eac0ca44f5806600f46584345868a19e433d8aa8868b2c243408aac832f3ddc273832b0b261b6c0658197068a0d2689283ca868b2d4c3de41978b260f8c1a487bd181a05441a286050db6032c296819707ce148427a84f309e2139c1e992d30b360a440728d4f18ea0ea464c80430056304c0708c2304ae20326a7cd4f1c9614247164d4f8a16145c796480d901a2b046e88db50a6e436c2a2480d9c9637e4721880d0a6d32662c983e3181a13c427383cb0aed1ef61a285930db6032c0c8818307c63ddc3de812f1f9241ac1e447bd9eee1ef42c983451eee139c36d81830652062c0b0909b1fc2310e6d0826c951f27ac5899063151d158e8b985628f7b139c19583cc868b164c36d8183032204bc2c983e31eee0d143de8480925723ac05289608f7b164c1f186db0196065c1f38c431a9e326429684f109ce1ef4344892a9a9f139c7bb859306561b6c06583cb193344940218005016d310e2c984f1013a366a606c4e7236d2d5e807919d0ab52cce0218ad0963709e48fa919e9547329c8168d60922f12e4256899090a7062c75a8f488faf3efc0e183fa8d6f1464033853106a210fc1a791c1037e186c3f485010b7216f47e285970e5913762dd8b9c80c3311c6ff80611f9510862b68ddd05010f961b38ce485d306ec0e3861485870da427084dd16ad086e0ec8f08820f10a401f810720060c6a0f6c1a900322af489f8f8b20110336066813100fe06a4066812f1436188480781910436467416186830032214c0f688850b590b0e066813100fe06a4066812f0262286c310900f0322086c161886f0ff60adc11642c38032010c77291c28437050c39882c2822341b40ef8faa819b06a423f8477019a04441f2814305d205843eb8163215e456c16784210436311c606906d1931086e18981a9215e11dc23f801904363f7c45284f10aa23eac2c6d0d103c1086e1898f4907c64a3410d4421a2b6) (ReplayFast.packedGroup 6 0x2f3229fc5130e3d0ee65c283b9187d05ee0bd853f191a1e4c3d4857507522fd463284270a8e1c9438c882717991ea62ba83c7187d1e4e0bd8ff08e070d64199417b9c722f3461f8c810a7e2fd4646804102f6192c63285470e7a1b4c326c4ff1849192e1e290cb017105ee61f8c8d097e05ec213893c82f70284113817b02e2036c3568feb187e16ac2cd8c250082323464085070c9a12fc13386090ac2172c2928c5317c61ea40338c4513f514fe89780a10aba193426284c102e205ec321864b0aea0f141f3853f126a3fe4595464b844e44ba29fc5a71081026e04b809a816b196c15f8292813f131455784c1156a130c55984bf156e21a400284710362046c05a90110f7201fc03c802b114e228c64b809e850f0a1c3d443ef83e232543ed84f109ee046442643bb963a450455c43af8cd62e821d1cbe507f90c8e7298f6e861711fc310424391fa18420c2c143059e058a09ac61120690016121919908e200148658185233204d400281270352192c8cc8135000a376c121847b08e211f419183a320ae0c2a1d1c1a9000a466409a81271bb60e8c19190cb048611ec23e85750bbe4b1c1dd8b490dd224521d1cd210e060eba191d0cb000a04d42ba9199024e184476190e4826b432c121919908e2001409a8185828a421c91f90570ca24214248809317ae08b48119133074504d68cc84710352432c0c2813510861f320c2c0050ae904d60028323233211f409a8bf91fbe177c761825708e211ec12190cb1396241c0a8917d0fee08b4899836b107a061476c8fe30a7e014c7a74135800a466423e847108f6090c86589cb120e05443fb81351d8608b4899880706d504d609a89150f263df43488f44864700141f783231bed0fbe002919908e211ec12190cb1396241c7f08ae115c62b941f789589397241c1938321211a005c1ff89598fee3d92483cc7311c2328c19348e198e60c847554853979637da185c5df0616241c8bb48398c5207822b0c6090ac213fa3c9cdd517262452121d19908f611c400281a90486049c02e91af189a13c442981610c97010c44d42438352135c328919908f611c4002812b108640d408b91e5231a465c27884f31e922e742488fde83db068c1214141957a05040f6461f9b660d746dd4611803201fc225c07910f90fb62f8861e861b3a5c41a40f1808604c206bc0d701e2426c4f940f18c22274c06b88e1034a0c344fa85650962256424c84ad13e227ac3c989dd0d0e03c422984770b4a112c83289ef0ee627b432581130eae0e4421a83ed1e3d03c60d4900f0c42188c8d08db101e11e4e47084ad13d612c44ac849913e2035c41c8fdb20fe114c807430d861a278c06b822b13ba4504229845b187a17d44f746f182363f0a308c11101ad0c3685380d7861a1bc4186861113e628e406b461181ae18443b8cf1705e1184630889eb061a035c4fb8a3913e61dc44ee829d13a6021452b84af12b11dc6115830c8c230c3406b8a3913e60c3437889f70cf20c3406b88e1053a274c0428a5712b222cc24d80bf018a27c482f89ec861b08b406b8a3113ea27cc0d780d7010a0c34258895905a640d40b1430d91c227dc0d780d7010a4a8c4f7845d0b4a1dd43cb87710f1e48c461340d78c2227b44f189f701ae27cc3c9822b13ba238433c8467018a0bfc630829d00d6274c52b830c8f2727dc4f189f308ce272a186c8b312b1035e186847113de278c30889ed13ee1e4c06b822b13e91e4e47089dd0c2227b4062879321d627aa3c9c9f70cde238430889ed018a00144ac905711662772186c61113ee27b44f18ff709b2277418689f501ae0a744f78e0b13a518464f189f70c22114c233893913e518463088793139727d44fb89e313e614d44708679229e34fc3ba47938c2227cc11588e113ee19e48a7877b0e2a0bdc4ee46f184562772308c611073e27d2308c9e3139627744fb85350cee1bc474492310f2a1e4c3d786108de31a343788959094e27c461684b913d5272e47089e313ee01dc14e81b113a63eac4fb88e113c601dc14f89cb053a274c08c81b100d201fc03c8bdb10fa229c965811c97b72384035867720d2256241cc83913d901c65ed805300e10e9e1d38af3079d35f610c822c9ae333d40fe81ff1ae133fe6f08cff03fe35f2697cd2f045936ae4958d8d91d6283451487eb143d34be2ca8f94861b27744fa89ed061a2382689c1df21252e068e38033170128fe4788a3f14261fac5194bab9286344c5d586091c263acc0ff82b117863bd25d5d0391c9e07e45d58eac9a2738fc72581f917563aa267cc197235e4a32647c3dd115106166c086911ca102d60c280b4989f06147a143eb830a0faa625c1851d4113760c284dc8137061404d4801830a200261dc18521c12d2e0c28b4a8a53061429442bb830a0aea603c185180d2f1e0c28bc6973b06145ce4bed830a2fb25bec18516f91c0e0c28702986f06146d543e1830a0f822fec1850bf91f9e0c287e69137061444d4bfb830a344a5f7c18518752e860c28e828aab06142aa4a6f830a29ba57bc18518952bce0c28fc0951706146df49af830a313a477c1851a5d230e0c28d8c8177061405d48a9830a22a23f9c18517f51fa60c288c280c7061403147e1830a1fca148c18505211efe0c287be8fbf06143f447dd830a1f823edc1850fb91f560c287da8f9b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e2122c2450055190e68d8aeb08b6119c58c45ff806632b22f1c1a9253d17861e78547813a37da272c27905a21f52245c01905ae2f448d5443b98f210ea0bcc03d02f110ee3f38bef0fba139421d848a82f3216c36886bd0d961d2c1358179094e3ee21d5c3ab15e113561468198898b06942338eb92215130e0489124898316f413885e0897f2b3c9388ad2892b0784113862883d717fc0f544799eca393477a8dd3216e3cba235c21303dd11a630890268887486c56086e888430064448441d841201a4449440d842a495a121d031205e090a01bc03721d9038e01b80e2880f00dc8b84405806e1b1204bc097107d04d60d48161231a062c09a43f3823221f21decf8903b90ee62288db88767481c16e436b810a00642d4880d06f2078403385ab04560d0c406854d06fe2d4c465847f08ea40d40248c0d05ba0b64435827918b60ad457d4343901a15341bc81e10b522d8c11585ab06fe232c05c8b9116d205740ad83dd0332110c7e982d704f204642fe43339bd646ba171c03702260b8c3b9876f0eae1a7491d82e482e305c44c884b715e905c62548d52827b05c428c8019027a30f48078885233a17c42f985f50a9a15ac05c8bd70666101471c903b068629b444a8fc906fd0d0e3ff925521b20dac2038ba88667051424a413d82e2146434180190c321f7c2bb83330766077c09e8343015e3c0a1a1c13d02e2146434186190fbe15dc1e28333050238e400c83b303b6313c11383430a62077c7bd8c7308ee3bb45b28d7308fa1d0209ec68302e2146400c86190fbe38e42bb83c506660a046278227045644bc1a183b30a62077c7bd928d18e611dc00b80b124d20ee41de85a7027a05ec13985e2877b11f40b885190d0618643ef857706660a0400c8c4f078a089c71c83430766077c7bd853118e602c43a043b9831206048678657091e1d021d9c0190d0605c430c87df189e0a041e281e1084235640cb847718990d0e140801903b20fec0f084211ab233e4626433382e21864180c5b9052105ee54582d882e316a40b882270d063114793831282e335fc14885f10be60a0431081e10153075c7e4403782e2314c64080a9066631ec1a18c3f06ce2f34285803702f60c0463b84391df610045d280e110622d8456083a902a22ec2180c30117490e1e13280e90826460a1a1c03702f6011c19ac36d216102a66128b5d066631ec640833502e205ec6298bcd06e22e9411d86cb0e9602a463b8b2908723bec62680f5191e065a19ac17b066a2d748bd8c3e8603105c52f8300866b31ec199cc81174a0ccc211803f098612fc1b1875f0e3d0cce61f8ba5006e05ec26184bf0a3a011c20f834306aa11ac3ae832d1c723e1c39283a9190e0e1c63241d7811a023c4544171866605ec61f81710a32321c6408bcd06b21c0c3498719076e075a0b8c333187e1ea40b886930f0e0cd463b8333187e320429190190c0a46940bd4171866605c461f433386660d0e0bd851d21ee00da199c037008e05ec28e835519020ccc71c8f9b1f0e1ca464383a90c9a319219ac3b318f600dc1a1804702f645ec85883b916ba0d5439b872706690d0e1a18c3e87670ecc2068ba487670d0c61f83b30e9e1ce41dcc17b006e14742628e391f0e321c6528c6486870d0c20b8ba486870d0c1d9c3f317490d0e3a6872702e31c0c64040a9882e0fca01bcba5190200dc1888b85098212fc28483b90852055c38e8c8a806f2e140bd803706aa30fc28e8171174a32048c28f9f16ba02a45e6801706c231ec6298efb18ee104c20e8c6507821d820b8c17b187e1474810803681532d741b48c80813f493c3df8bf280e31efc5a84037970a05ec61f8ba5006e055c0388d89170a055c038817b098a1304261809f015226a44d3846f09a902a65c2815702f61304261861718e2266c4db8c65077a13546438dc9126605aa04fc15702f6147426284c3097e267c4d5881b13720ecc1de8c65190e15346f3910080e305ec28e84c50982130c25f8071063e027c4d5881b137626e41c883431aed027e0bd851d098a130c23c91a518ee104c4d28617135901c626284c1097e26244c88c2d131d00de038825702a22e145d2803702f6059c13882d105a62f3460880e70152027c0b884690e7a1afc07f4171a1322e1204fc1710c86027c2f2870d0f1e1d840bd85c90c92190c2ae863e81530ecc1de8c65101a321a038c151170a2e9401b817b098a1e4c63d917b16ba151c6e48c5319021cbc39580710ed202a439d454787521cec3b2872508d2151a39dc17b098212fc25d84130e751e4e5d2817b14e61cea3b0c1ff190d1cee43d8c768e5f0ccc19a8b668e3f0d8c28483188c9b1ce41c34335898a130c19a417b82f6321c31e8c8c8a8f321c0ff8bcc883b022426284c10766294c3c9417b991a05ec20e8c3f0c9a2e1220ec71f06aa323420e837306da32045ae8c5306661cbc3698ba515862f32234c3a907822994632441d8e3e0d540bd8c8d098612fc5c28c7b08d20ea41e08c6514ca10743b0873a88d331ec28d871f191a2034632883b08d2181c640446986aa130c25f84690eba1c942a38b8d17e920ee2128ba48f530d646404793898212fc1d98a5a8e3f1c7c0bd8c8d170a319426084bf0766299439d8769174a10ac52d471f82f632345c2864d218e30fa326cc81007620ec39186d30c9a) (ReplayFast.packedGroup 6 0x31d45c6832d00260774324828b17da09e48d548778aea16ac2d4851b0456089c196919b00260054022912d03c215dc5b18b530a9607740e1866d0bb609e48d588188e771cec6e0486f812249aa436cca1196e07fc66b48699f7a2472426c0230122209241ecf1311f2387a41dcf61142d20e677884231b4d206e13482671b011c7e05788768a13142438f47fd91a2248a259c4b30ff9203e40789c511f60592407c9d1138e0a6c4f047fd94c6286414d8ade89672a04436426d896609b23fac6850ff917ce67d87f48a6717cc29947f59a4e38b201dc03b16aa32e40178d0a8fdf033c1ee819706a11f9e3418f268fbb49fc01e8a508fab0b743c0475f8a3a16f4210464b8a462eea075cfeb0dfe03aa1dcc0190ebe44921a1cb33078a302435a8ff10686192c3ea87dd07722b842568af48fbb0f147f88b5301722ccc1a187dd15b2479454547dd878a3fc405c85ab17ae192c59983430b5204f45c887dd0522122487947dd8cb61f9c8d047d5878a301427383551e4a31cc56c91e5151602e23e8c6190c362bda239c34f08e60d4a3a3c5f71131016600e80130e8e476c02c42ad81620122118c62b04620ab23d4c27b0f2724c43108dd68f0302143c04393872639523c0c0450dc23c4c8c2863d1e291dee3bf8779a1c605923b7c77910b51da63738f9704fe2e2400481ce8ecb3c3c0d78fe51ffe40f422b4761961212c44ca401182620044437875f808621da202c27118fd013e133860924150136026804f08091c7e1b190df21f61c7a3aec11923790b063ef905310022f0c10a82c103311d3e14586288e9b341c04b4749834e18cc4c24745a4f63bc239ec4291dc51cde8fd8ed689df01044ea44a3807e00f48ea43f987f23692237d18d204d100e6b88cf51b0207e46ca40f581ea49020adc04708063e6c13d815a880702e4023815d0e6e06448cd8ddb1f3613ac0ad82d104f229bc12a827905120782131c585056a1e020adc46f233613ac023815b17aa100a0adc46f02b61dfc5e784a282b702e4237919b09d6011c0ad815d0e6e06441318bcf1b86128e51d84a3145511be86080b9028a011c8cd8f9b09d613bc35a80b706262f5c6b9808d2046098c237815d0efe09ec68e473b86c2374239bc15d11351be61b6908d0df21cdc7b2836d06411be61b684390df11cde1b690c106420c94273832700260d4421c8d5d03fe391a395ccef196605e4679420b9a6a082a394c77f04f624c40b246318aea4b4c6f88d9682f718c40bd47158c7a3c4a33dceed1f5e2092306c477204511ae4868a1288c3222443f445586da04c217ac2570fc1086e00c84e709e2086a147c5a90b562fb20c2c1ab0309094e1588bff012213dc23582531742005c106423998ae0b7201dc03b006a010464f420f841e31bc655420f996a32f4654420b9b46025a0c3cfb70ce634c2075c13903ca03aa04bc20f1302025c22a84611336061c4cf845d05fd061e1078981030e28e4230809708aa266c2f488d90346261c22f8bfd0b9a26620c3c097041e260422a867b11b2068c17a870f0f5e11844cd89a110f2261c42e808512e6061c22c8998830f11844cd809708aa19ec46c81a305ea1c3c3d789a110f2261c23d8757030e429204bc097041e260204bc46108aa19ec14e829f12e6258c46c8715133e1cac4c387291342089c4ab8097047241040e38c4704163fac385860c8417031c4998996812f23644c387291342089c4ab80c30e2a267c0d184550cf625ec2f2870b1fd61bfc04b81c703ca082a04bc68903620464230880f21260a3c08e865b0cc208bc7eb899d17de078403f80791c02228c04b802a8e53236422a87278a6a0c3238ac45508c2266c381c45d2281118610787271301083e22a8605041d11564d181110e6e268c22a89810d0e06bc112872908a612542308986892b021430a9009201e1fca22ac9730e6e11544d088d9034a133c4d187031336044c2f78715130e12543a286c3132e0cbc899888712ad1c5685389a288ab08ac22a873c892b1cdc4d1845b0e2a266a22ac455132e268c22987f50d061cdc311900f0bea266c22d898712de021424a44559302268c34187370e761fbc4cd84550e7b1cdc8a089808e771cdc34088d9034a261c11389570fa21c9c4cd445588aa266239cc5250ac11cde4d1909b133d1cbe32392ba841f083c397899e841f268c115820f035e0214951899b08ba1ca611589a111b2221c394472f8456268c518820e8e570a7442e8972841f1cac4c389a10a6a19dc11288d912ae030c357820f0f2a071c3d7887913360fec4b985eb239233c42298ff7133d1cae4d08987044a23644ab80c30d5e083c3ca8791038e1ebc7f58ffb0e5607944bd472b8e563ffc29a8677059a258c14d85cf12e6459c1fd899a8e57267c46c867908ce453c3ba87970456268429a91650e5308944ab47278e3a261c38a89a3105a267c23391408e2b17d423b8c3d0e291c76042847502611c564d0909b0e071c0c3bd8715106a2362381c11b11b21f64197899f0e3a265c6c88703130d1c7633f8c150e921c54306470390e211862308998893b127458b8b1908aa2c7a362c40107f605a234ec1af14350bb628382ec8c0f181c01e826b10b62e2c36784e10f0a30ca349c411206d18be2488f890c5d091605880af0489195e11390168c9b132488546498cda)) (q (ReplayFast.packedGroup 6 0x29e2299c47123b2194c269435989d213dc2a68e54823f31cc2ab913306b2162c94682a5003201fc79c81df0db2047c4e780050a9a232c377411f8a66155c8998359108a31cc0ef869906aa0e0c22184811bee155c2c5801918e601fc79c811f0bf21ba49468b41085645da299c55722660d64639858b003201fc79c81df2452486c2b480e10dd24a3415286830a662bfc32186ed15820544377c3b314d51b662ab858b251a006449986d90d0614cc3f3864315fd1b662ab884506aa110c24085f9023e0a041e8469998e648a490d85690aae44cc1ac858b003201fc79c86e91a9e334a2abc587044e211463985570caf0064093812900fe01e43ed884f15d222a2316c3a90ea9161e15d8359854a08b215dcc7303be486c2ab8209088621146398213245215a46a785f3038a1b2c7cb83591e9a39b48d981cb04fa09fc6b382bb11510d666188e7706b239a22bdc44316dd155e90d84430aad0f5e2bf867d07ad0a9691482ef088615ec30286e92436353c2f98265054915ee3748225045648a46a782ef088617cc2c3921b054a18b48bb89b5085a18242bd462d888631cc4228129024e2fe45f988528b0f48a4132921a8af73cb416f83a90aea34822b4c2650dd1110e9148c73108a075c02180b302a2006403c802b01c2486c6a786e904ca110a2acc86b04f5155e5278d4903f2391227cc5570d3113b65b2900a89b33dcc27c81ff1a511126343893687f307bc5ee91be8417059c105433d86960d342798a84862b11d420042e19a12343a162c06b0c9902ae3a680ab09b10aae17c822c84db0ea405c8e0284bf457428d816b249e0f8a12dc26d188508063018af68227227c3114037880610a41554027800a009c0428aa9006e2384564820104b616ec8c28113142e006409a804300f2225c1388b5104be02bc38f802b09020fe44a0425f956e02a457e83ac84b708040028113142e009c0428aa9003204d40218079006e23848c2889704e22fe46d288a5005602bc0eb8ab711960eb2100c0050226285c0138079026a010c01b8add02a2006413c8201015e1c7c01580e101ee2b242e688071af637548bc85031581080601380050226285c09a803715ba09ec168827903522adc0548bd70ad2286c12a8b6311b1044e089800504ae009c0428aa9006e30d46ea820111c2218c7784201822600dc0028257186a37541008019026a009c0218079010a075c01580f71592096c43981df16e5096e2098ef8840300dc0028257186a096c089c257006e177a013c02703c6001409a80a10032044c5448bff203613dc2ab9027206a045408d8ee5246e2adc2248ad48227001401381e303523eac01b8add026a0284564820104be285c089894084bf0b440f9827a82272b7456485cd14c2095c27685df0f5a375436e81128403114c7f390468227285c100825f20e23b32013c843000a00dc0d4929f000a06a47d58a61006e04d400c812d159e0b147868113015e02c477281331176066456484531076051437a802715a9044e1788005026a056c55b8005058a285c01b8add1592174422981a91f563c34530812d159e044c2f581350142246c1708adb22da08b42b38f9904121ed43d587b30eb61acc3778797086e03648a685a10fe21562170c1a91f56089c7bd42c5826a00140988019204e3b940ad8ab71592095c1aa8151058a2b6c2ba85671d16330c3728ceb1c9a0c542638798858b04d40988019204e3b940ad812d0352078432b833d1f2100de12190a7026a033401b858705ad00de002891b15b60334544891515aa18b41708135014206a49168acf022215941628a610ce21b644ef85ef03c600dc030857b0afe44c455f4915800a033454482e1026a06a448a8a17245a2b3c31590a7022229842f7858715b61594338803720c615fc4ef8abf2266311c09f4915828a06a40b1825718ad05b63ad86b3086a05dc0b680da920f13c469c47158e2a3c523f3d1f30fcd23ee39283b1129123e62cd8ed091db3dcc7b78d6319d63d3c283903e91c336dc91948d9a28a2e9c778458780321a0c09e85868ed31824727425d84ba1da2468c65117a1229e0c88f58822f045c5c148a3806a3a4a44dc507175922661088b4a867b139c19e484d802a21322ffc0410bfd06360bf818c8577062c15d487b831621ea44ac3712179224e1aa90d89123497459e433d89e60cf22a9cc370aa513760c884dc857705fc15d487b82fe301a358c0c5164d098e16e82d9056a09e2126c24d0516098a2dbd10b0d6241ea130cc5d1151096e6ea8ecd04b60982180c5b706011c063808477069910c6218823a8ff737c457980708c871bdc5a044d9814a23b2055c0ab0e990e8e0e480a10ff50c9619280b90b36056c37884d910f60c2c1198fb322d2190c2818e491ed23d2c7b68dcf1de200f42918560864b0e8c43b8327064a005427492851bed0e8e4488373206a04d443d83a31bea21dc6fb43a3912211d426c88770746123c1af43a38c82124c1d1489190f608cc444d0950261136611384d91bb6078451c81b1202a0c9243dc87b03be1be4098487b83c2011456b430b861611fc43d430b8616147443d813106de2eba185c30b10f721ec6ed887b11121be4192832709d6005c448860d11c1224657084a915cd222623e887b9b121882297c51b18ea0a442d585a90456089c0ef852f0a36) (ReplayFast.packedGroup 6 0x99c6a781df19b6471c367878505863ca45cf8db485873b8479889b51c5a3cb40ef8cdb04ce471c366869711363c8c36787850da21d8c0b282c317660efc1bf843920150efe0ef8c470fc610bc7958f25095211b2161cf2d1a9e1384161853b1e560d543f1438983f638b21c2c27d04fe39a48df81df1e46205c66d42a184fa0a821b0c1d722490cde24382d8855f39843078e2e813f2bcc28c809e81fb03f470c429984ca09646cf40ad8a3645e4056420f923e07820fcc36d067902b667680ad085632c2056c877041e32ec14c83c1015a07e4658838519c907e6657817919c502b643b83c7041e32ec28a829907820ea422980ad195e055c8848cc503f2275c66085a70a9e1ec440440ad9962022464e820f0a2a0714368876b0d561af4365872502ae02b48848cc713ae120c1c484bb0c76318214cc877078e329a13bc57d1ba108c61b08b80839b09ec13c82cd233d05ee5848995125a2ab41df8b0a82eb18847c08b4f02c905be2a788851ea50566314802b008a0782047c37b10a900960128091011e02340bd41399dea384c74581ff012234da05bc047016d04de39e8da6825b128c6ba40fb9dc23ba470983371cc9030665d8e3b18b235e2036c145159224f40368a95106a1c2c37f87130d6618ac060823d0cfe068c0d490a701f648b457a8a77165e0f542f78b25080e160406b80d1025a0abc0f18061226504b60d48175026e2f840cc80a1231903ee7998119045e409c8aa806b02ea0372060c9b1047a05140368a9501f628f456490770e161bfc09c9157046208bc06040fb828a2b2411e806d152a26c483b870d0f1e1c2c37f862b22ae08bc07d82770b921f9207dc06d028a0b62060cf3314ed01b611e8145127a03344d88ac90cfe41a4036847f092901b649e806d01ae030c11e8145159219fc45980cd136101b657a823d127a0514564867f034622b4458820902de28f483a870f0e261d5c37986c1019a1d0c4d88f1b14ee41a4459829900d63e84036817502ee03040ac80fb02621a5422984771f3a2cbc8a6812d039905be57a893d028a2b2412b823d019a26c40b783d5012e2c9483c81f484970e040904145a136116c06681af003208f433c8a95121615940d28499095a2a4c91f8097028a0284772824b039206643268a908cf3089411e84c9a0c6035a24ac06b0261116e26481af0d0e089446d89b1047a044406b888708a612544c5845b245a26b22f6c32b03c1132684d823d044a035c2c084b110ce24f211ec4c9136624fc052819d0bda08f4565822501ae030c86a86ad01d62a5c2538b351fee169c238809d1b1d08f62f684c9136624fc052819d106a08f438986b30972025c61686b101b517b626489b309622cda264c005166e17b433984c90269193606880d68c87064c09544c9815e02c4050893f00321c7c781845300d613248a745ed812e00142568b368bd70f1405c457d9c963dc40bc8f62892f25ac4b3849712d10cf621c833c837b06dc0de8e068aaf3cb47348b9919b5149e42782c8893b14945dd43a380ba14a217fc225139104b62f68527086d025e04b83a301723b1c69b4097800a025c55883a30afa2b843b88b10812f04b404b8b12825b0e8c2ab822b156215f4570808514722c4409690a7093a0bfa1d1c5eb15620e8c1158b12874717ac5588097844a035c2c0892f0186166c8198a8f221a025c1d18005162117ae497864316260bbc2be8ae1147217ac6a2464385de190c04b857d15c2021485381a90cf1190e2be8ae1077e0fdc588457d8c862c4c3268ab1125e15f43938b148cf33eac538457da13615f2326c92f0afa190c589822501ae030c2c08005221a025a2bec64316262c44497864d162a14d42338c6b0afa035a326c64316262c4449786791562089434380d70c9a221a33cc2ef162212c46a2809708a6116c0d48fe51619190e11586430d06426c5888d450c9b114c22d86230bea2c32321c6430aaf025c1158ab114821c4c359892f03463b1c86a85568c872c5411580051622119c6a2457d844a0c3455845698c1e26f2252d1af2555044e343811284671afc119430f825220040c942338852040a103c0e1158104ee1038a7904662ce409d8556846723fc119806b061e15a43409069094915a647f8233010a01ac1038a79159a36dc2db8557844e035a187c8ff0466021403580a1061e2b346db864c8467081c53c88ff034a155c566867903c2089c06b91bf0ad2028486a85790eea134422982331b6d15a609a84b112e9155e18788ff01420294252c13512e90c3e1038a790d0223fc113909f01ad081e47f830f040e2ce41df8975094a114c17886f108ad1296187820722822ce21dfc67f20d2450403584530261081e187867f11fe00144ba90770e1e1c443ab879720d201ac3dc83f714d204c42298e890a6a0d8453d8b3082df41dc38887970e1a1b74389873f0d6602943f5867f0ace12940b790c9040e3c742d0857d018220748e38735077d0c3e2ab830f0276035a2abcb39061e035c2c08642833f45440cf85790c1e1dd42d2430f959a19dc47f85650ad2190c59c80270aae25d41878aba8c87159456688ff034a0fc48328a690bd7114c178456994ba2b342f588ff0afe2aec068855716720694258898308d2042c08d8ac508ba21443614557800a25d44828c2d097229c209dc13b073e))) (q (q (ReplayFast.packedGroup 6 0xa40bf818923da190a0c3c14d030e429c5f94187829a061c23f82f4830f061c00c856b110a0bd20c3c2270b5616a40a6851b20ce0cb41b7801316a60bd40f081dd18ea19b20a6c14d0b5216ac5f6909b02b205342d485ab17da45ec85886f710ee078435b87bf0c4e20348a385c9045616a41f1828108a616ac2ae822703b249a40cd87c7030e2aa43ec826e8337066c2a99035026a123c0fa4159829a16ac2d486f7003236242b5888516a1053628d832b15e6493c5f987bf026105268149059242d03ce5a782571d2a095c2d485ab169e1bdc61140d3a59e0f8c1f3872c805b429c0798f332136034c0098015002e00b402380450262210c095903508a611dc8c68149029a35fc13c8b4f1ada0fa40ac8a2111d6288c5148a271402287c4b08bcf033a484c06283d70f9a0e041714159845235fc23b860516f614540e286cf0f0a1a4c75587cd092605ac31e88ec829b3ccc0988843206a052423b8b65029a35b41f4414d82621efc6c4851d206a00641d3862f091e09cc0b588691bed052623b86610caa19748f985290a3a36245b284910292462457b83ce8293197432a801922660562069c0f321363e7c19390b109ce13ac8f986211afe11dc0a6845b01a64b3c1c883fd1b4a07d2069c115003e008c7cf84eb21620c9c079909b169e2f9c2ee8751242e052406983c3044a05843ea445b829a114c7cf84eb2162426c3068b4f179e0514036914114250536858827881e711b423084770802426c24a8ddb1afe116c079849103e903ce84d801901e607d40a6819288b7118424a917909d611b423b8401019a116c0c581111895116e6bf91a108fe11dc229909b1152058405f80a1179e116c036853d0ce2158a24ac46108fe00640959035092a0584772926e892b210c7d5846108ee100481a8495213607d224ac49122b6171462544878a2a1dba236c46108ee100423f909b216216f485f917b02563eac00b918d04aa456c0fa44618c4204c402290a72161116e023823d218243dc85883c309d62f3c6bf8bf085db106417644519c3631bc6d4443d88a201c2206cd431c91101e1888fdc87ab00d418c40f5887a066407a84f717ed0efe5cf875302e50e2643f846111010e1640188a103310c061b98cd11c7235040178ed506da3c2c78883551c3e013c78a82f58a36176c1808bf2858718142d785da857b20f48e18e28854f33a43048cc8846f207c6fb422999da3d4472782311ee1016e02d806706f907062828e4c81db1a2c74685ac80e300cc7978e2d00e200cc79780ed0c7a3cc2076c0ed03e63a6a0dfce9122c62bfc5fc407183fe3532019cf2d1dc200cc3078f2b136a06fc0768e9b0a9e46d42d485ab0dee01c2019cf011dc238b46a783d501da3a6c0e082b11d8200cc770823702ca0b347968d4f0d961b3434b82a70b3608a42908536854f3b840768e9b1e5a300c1168f3104220974734423781da3a6c71682591e020ac476041c19e5a38b477080ed1d3623542a78841219a406c2068bc30f6217cc11386db1cd207041338c031e61070600e8c8506aa047c969834e837f00cc77080ed1d3638b40df8f31136a099c0b28235108200cc7968e2d1dc206fc4da80ed1d363cc41338165046a353c0e084e70be61db436686970452366c2ba4235857a0ae413a42298a9e166c942822709b600740728355069e047a0e0c2290be64b340e0859b044e1584866852111a108a627c854f012221042c7928517a506fe32e865117da00ce7968e2d01da3a6c6a78605037e00cc6bf8af30b7214642cd813d165a17cc29085370f1a1b4c17a81c4837f16a48f98519249d00ce7968e2d1dc203b474d88d50a9e07040198783225e44b404e85850be6007436d889f226e1464791811f009e3cc2019c0ed1d3607040198f310a321efc0b7403381da3a6c10882091dc223542a78f2d1c5a17243108033108218d42f984ff0d963e5c4548556806717243108ee11c5a099c79680ed1d3608447348525041218146a790c5006617cc27f8c850ac21b2c367811f0b363e5c3c292d30aae1a4c5948f2880673b84716826701da3a6c1088e690412181479688d5027a4b4c2ba83c5099a00cc27f8c850d960d5408f8f972376155a019c0ed1d36084473482091a9e3cb471680330daa336c1aa91bb023d03b67708e2d1e5a03b430281bf1e62099c6da823b0d9e1bec11a82291dc23cb47168db504761b3c3c280ed0c0a353c0df8f3104ce1dbc79481691d8210ac8ba423584fa0a8a114c1bf04f23b8471680ed0c0a353c79882671b6a1dbc79480f70c42171c30641bf87123cbc7808519037e101476041bf9dc23cb47168db504761b3c37d826501da18141518db501ce08bc1c48f2f1dc23cb4716823b0d9a1a5c28c80ed0c0a353c13f8e69037e2bcc92787bf1e56107c46641bf837e166c2d485ab09b614dc37b8355023e14845a0891f07ce42e2076c3891e5e3b847168f01058614642608ec104b23cb46a791a51e5216d40768db504761b2c36886e70d4e08d411b82a7071e054416c8bf304520e12161cee11c5a353c79889b504ce059416181e1077e1e3436983d59ebe36d21dfcf2d1cd23cc41c48f2f1dc2204408f805d136a353c29285370b360d541df8f2903c64b4c8d7834f07f637fc0e6822c877f3b8471682671a9e1dbc6da42c39dc238b479689b51e62) (ReplayFast.packedGroup 6 0xec09e809b00ad04f62c5822903c1026e05a8355211a047a02bc039007602d4946858b07d2015c28c804f1b8606d476f80ab06d609ea02bc0b5007600641ac8576807702d400c80570136146413688850ad62ebc136813d00ae006404d851902de02d40a68605110a15ac2a6803b065217cc0388c3d0be2166c13a8e4b1c76347c45f427580e2352c26d878d0da6151412b8c2284db0a3c04dc057016a026c1ba80570c4205347c0892d15de00ec035826d04562ab2136c1a3106a41cc3e7409b80ae18847c0814d007601ac115822710ee016c556892d13d21c5c8398834809f34dc6aa8d611a1a013c6b240578076026c02b80a9026a026a02bc03b044e04d400c8043015e015c093844a813700ec1b0809a838f075c059409b807642cc2f98071029a02d42cd822b038e146413a81410c5a026c136427584ae0b743bf41c7807608ac2d581c72166114c0a68c051c0609d20a0cb610282392a13ac08521862a7c8a08ae6838f053402d85ab038d053601d80b5029a076e859811e829b02d4422851b06aa0cac01dc03b016a0d54639914715462dfc0a6904b03b606245bd420b8736337c1ae8ce883b71cec658418984ca055c2158fb510b500ee01d818900b60f1c2d58135038f430c0b8418990ee00ee03880b50b3600ec1d4815f04ae1f846e1415f96c232ec7258035028100ee05a8379007604f405c814f800a178a01dc0b506f2089c03881e10b3600ec0a38edf03523eac08b8b5a828f35546538d611f52197a0a0cb61117e38ea05ac14700b6050405a8b5306e20db40f0806724c5051e05a891f03c202d48dd81410a5a13cc8508eb1028e16ac11582270522053c13d8c6704c622a491284e4829f02d48dd8141123e428402e8701199d051e0a0814f0a360db48bc8146829f1f8405a814102be078402e83710b5216ac1158227069e0d3475880e50dc613cc5a9842f088210e41d4847100d6114c0948189169e05940a788e7101e16dc786418984a2489415f415f816a050448f84752099051e10780b5816a077c0a080b500ba0dc42c580190b5603942a5815f05c60d4467c87ef0aee13cc04d905f18be064c0a388a882bf057c05a8019038e06246ab41c7828202d40af80190136064a0c4c0cb0325057e0a080b506e2005c2c585ab0dc211dc5f685f907f610e4115805d0032201c09d815f1152335476a415f8282162c05a80e50a9600640c583dd01f2123c2e08b0f05020ad4054820a81cb0dc42c2843f074502d60f0814101ca311c21f858b044e08ac0c48291237e15b428c8ddd016a295c13140b58a62479413d877f02ca229c05a81a9017202ac44e40e58b56016c0728a3904b503960728d570322409a072c58b00b6039432d8c750a3237740f08227237e0dac3bd82750512409a072c1e1044e46fc2c580e5045625bc2c286490516057c28c827923561dfc8d5877882bf078411391bf00b615dc2a68d5703063eaa0a0c2f5038e076c02d85a90602057c0a0822994da3f220afc1db06020bd4114805b038e31441bf8577101a241c6ab88b902bd0c060ed805b16a608a418042f58452076c02d8b5305ea0c06826835300ba078217ac1db00b624e417a8c5106fe31d44068d570316124c1af42f583b6016c49c81c705ea403c63a851906010bd60ed81c700320bd42748519110a016c49c83019262448217ac1db00b608a449c85770a9a241c6f58a8706bd076e0e380190b5216ac11482e305ea15ac44281da85eb08a45a9908085c7139c8404229838e3a1c11485190e5108a62d485ab038e3a1c0edc8ef17721e4a0e3c1db010a076c0ef81db0ece0b8c37885ab03b60bd4171822907f63a1c8f0822b01720b7412b8bed08163b1c0e342f585c608a400c856d0ad61132171c5ab03b608ac02e8529189a46bc8078cf909ce13cc59981350bb6098a0edc22705c6078462381db07e90b8e1bf81e100b614ba114c445052216ac1148589045630f43788bed04c509be3a287408453111422381e123c216ac11582910b861f7c14088cb06f6184413141db888a08ac37884fd044e46fa0e3c13b0e8a211a0cdc50b1aa1016e02d82270b5616a42b5856d003202140f083791ef614c46b5405b803215ac2b6805b113e22da02dc19b06e628e402d419b8ad6006449c8885010a016e0e3880d0b4e016c115819b05b20c020e3c1f503370f1c09a405b901a0c7c2b68019078e15ac02d81e0831314c42d485ab044e1f5a02dc5ab0b52016c1be8531044e14040ee85c11f7e34f459d41878e5a4132079cc1d11ed02b60cd80ad018f0dcc17840ad8312066c0c3827901e6146c2d580ad06fa0784298822b044e1cb469e848b0f5102b640685ab10ee0db41e387e7251a0594113822b015a076c4a181e1038e035411481650cde24349158a331426031c7f685e483b723c425484b711ea421c469419b831221dc2b580190a36318c1138187033602b403581e1030e06240cd80f304f209bc056806b228e21dc3f381651286247c0ed918d045624ac16e894483b70624137891f030e066c0798279015a01ac8a388770fce05944a1851b0b5608ac171801d03b644b4245881885c718a4813892b04c62512137c877078215ac28d928d07ce355c0c88bd9237e17b20cdc18704f205d20c4c575078e04d42ba851b030e09e41e38f5310324b4c27d82db20a2)) (q (ReplayFast.packedGroup 6 0x333c5944125816a00ec6b0804b194e077c68b859b020634341888fdd1a21012e05a859b0206343428b83110be601ac0258d171ac24874768404b809602d401d8103062237dc40f8d611fc23fd2025c06b016a00ec2cd81031a1a145c18885f30e321c8c38d87250d521a5c6fb8d61243a3b4426d853900e6345c302822b09be1484003804b103e34dc6ad8fe10136045e1c583d324c503766868ac7022e329c0818d0d0282037208bcd37022e357c686810304ce07dc6b041178b92045a05acd370206343428b83110be604946b28267038a1b3434b86cf0df602d46b0894303ee45fc1518d5f1aaa09f433481179a6e34346b08943022d049609280b502060c442f98d371ac204f46fb8e29013a31040c681df1fc2345c2928f85045a357c32b82fb11520e0c11080e4827b049469b8d6102060c442f991b50a9215d40ef83a90ff6345c7d38d5e824b04f404f80b5027a040c1888125045a37dc71481e11ef6226414b8e40824b049405a813d028e14640f0853121721adc2de84c1165a20620a3c0b502060c4490e8d631bee02741e687f6827b357c6b0813d0206329c6af836506220dfc6b08125016a051c0288d17237e311c08886f10f723fa40bd414782060d946868517062217cc03983390d521a8c391878d0d9a0f5426d81c50812159c12b8d5d1802358a092c103194e343428b83110be635546b08c6d028d02d669b80b51abe34340818d611c2e33f205ac0b50c0a08240818d0d0a2e0c442f981251aaa35848bf87c10f0e329c7cb81df1862345a092c0b50412049469b8103062248740f088cf00ce14c423983e71bee3434081854d0ae214646b28427199902d605a8d370412049408183111ac2487467e8ca7020634341328c2116c210b41d48d651876101a092c1031a1a145c0ef8d371ac2345c67e82651ebe149408486cb1aba3e5c21c81cb04fe049205ac20902060c44112814d023e34dc02dc069016a016a0a3c1030622047c6b08d551a1a145c2f98ca7028e1f047e6805304621aa419c82570e460ea42b387591ac617441848d64829b040c188915c822f040c6b285130082099c27f85cb0d961b3c6aa878506e2045c3f184391a2e0974092c4011a55045e6b281030622357441090368207040c6b181170c7a3592081ccfd009e357c08b8d651a1a216c36886bd1f6210948d1800f02061b3c3c286cb0e4a14546a6803b1a6e182c2ea84e302d6129c6ad838d075215d208bcd0d19fa013c6af8d3704ca107c08b8124809f353467e804f22f635846538d0d0a1605346aa8aa300a61e6469b414d9a6e33f40278d4d066a005c77d8d5d1ac234342858386809f34347d88d611aca05340278cfc829b33f442d8d4d1c661b4435e826b16f235740a0814d08722a8c31e90b31ac50536200869b1a5505062158cfc809f35942158e33009e35943038d5f1a9a38cc3b686d10d7a142c5bc8d5d1dce2e6c65341179c66002407481171aba0504653814d1abe10e46b08aa3254e34da0a6cca71ac21db47e786ea828335348bd80df230a357c6aa83551ac2482c09ec60f1a6d04968c1850b1ac1045e07080e916ca357207dc03b0ae9037640e8d60819f01a404d822c80d3009c0e881e1041201a406e802700d202d402d81d1023a04648e581b10cc2033c00a88011d09033e0e8811d0326078202dcf19004e3e4c0d88005022e016c0e890412396198404d80cf01f604f489a80bf02820a7c0928aee8283244c555897f154215fc886413d804e410443d8213107d049614f892d1616416c3f540fb81a237fc43d883e819f001404d91331b5502d6034809b004e133c05a81d11f2603ec820822f019e05ec0928dff03c604f48a0829f099504f69388aab12fe0aa424d84af15062a9c83c8a9e824b36ac14f89131556231c0cf8aa0819f03ec01384cf239617ec0e8904102323e4c0d4812f075e114c05f9141019e244a07dc02703a2472c33084cf01ba233c77f40dd804e074408c811d01f6026c0bd91cb0cc2410403f8e85061e3e0406e82711e1d03ee81386110192064a06ec0271f26115a05ac9db13d2450423180d68137026c05a80dd044e03ec8a089da81f727944f440dd816a0e7c11389e6816b02d41cf8345004e046404d80c3019e068c06e806b21163e3a06ec0b5073e0d14061809b004e046406788b3204e26544c687031321033e1a28aad154a2aa422e81a509a21dd42bc80dd01b601ac81388c6816b0e7c04d89131252249c8a0409b804e0fec0ec8601013600ec4e792468137009c0b883fb024a3dda02dcc4706a214b48494027804e026c02d8970813704d40028859003202d404d8468816b02840138675102a21d204dcee50169009e013809a816b12b4533409b92fe016e25b813a804f009c254813a80af06740d1897e8077015c01d80b5251a016c4068e0480b716ac02b803b016a162c1f48191226600641ac928d0b36016c1d4856d07820f1408f80710be6026c57684f30282095c6118dc281372f640ec81c280b7026c01d80b5251a162c2d5805707d2033c899801906b2166c2bb880d0a3201c40ef8c451b86057c02d83430be6013c0a78ede80b7162c1f48183031624cc0b1891680af02d401d858b07d2064400c8359251a0f4c2cd8057075215b41e083c5052a047c03885f301f60504115825700b629643f087e680af) (ReplayFast.packedGroup 6 0xec41e80250d6a1904023803f03e9009628e803b0d12415c86590cf0b5a49ac0c085890ebe009201fc01916ea42141d0402f801a00ac01d863d0f790036000803b178a003404891631d2213c457f802f06aa00fc0ef809d00de01c42218f2521022cfc95783670fc60fe4153826719ca121c6d7406fa2c6462c048801910de02dc037809b23ea2dfc5c38164813b003401d81be807f003401d8e9115fe458c5fc800d2316458c01d8e9115fe024404d84e9013a07848fa8fc902ca3e048bc83c8805f003401d809123162f148b185d30d123a4457f84e9013a1904017809b016a130c7e483a9007e42143c082b105a2282c0ba837324ed02d6000802b007605342cd84f52552302c36586cd1ce2361c3a586970a72138431e8b771cf64694739409b84ae282c91e877e805f003401d809122c63a4457f84e903be00bc01f804710de022600c8f0280df019c12291be807f00040388b6104ae370c8948856805f003401d8091013a0ea405b83aa801b000401581ff0095002e1058ce6800300ec01f80b5197601bc038800116f60da472486f9079e00fc113803b0a8d00060378d7900e200fc02580b5197600bc015803b029a166c7098ed11bda022429c800103fa1e1c3c58df90d7a1a9c40f80731c86002c0068009014a03fc12b885f0a861df42d790d2811301bc01f80b51976166c025802f007605347098ed11bda01c42918e3b08aa040a037c03f016a32ec025802b007605342cd83110c260d9c3c488a303fa1c6438d8ded1bf21c9434b8b6b0a72207c7098e3b09be1484721810300ce022408b403f9af2049401d814d00de01c4214809b1c8e03a401f8cbb177e387c34882570456480201fc59b024a01bc038803f00560edc0ef80c6813704940378071085200fc01d814d06321c6c34b87230d52026c2c5803b029a166c06e8e13007605342cd8cbb03c2252c06086651c91026e092806f00e210a401d814d00560edc5e285ad15fe1a2c70f8e130136025c1e480ed06fe0c54851813a81db024c00c912500b20544452810701ee381a037c06f0076147407685bb0842377a076c02b0d6a390c1d8854300de011c092803b029a166c72384131c3e03b43c38b6b18fa38ec6f6833505e2251a076c48500761c943a591ad071a30ac6fc80871c0e03b409ec271192101be037802a824b00ac1aa8125241a42fc0374125824a0d5401d8bc523c208ac68985ad15fe384c344814100e2103409e8d7882830d5409281df1bda14940dc803b23c216b43448aff0d6a390c709805d008600ac01d864100322dd41d883250282392438f8568828345ec7738e4f0606391a092c0a1005615ec5bd8e3b06ba39248bd806f8c7a393a015c03b1c9a00ec6e9803b028233ac0378125005601c4285816f029e39e20a0c06f00763bd4092802b00e245ec0ef8bb51b8638f473c406f80763bd4092802b00e2142c2cd8dd3007a01bc675917b03be3dcc39c8e7880df00ac038806f0076374c092850b02c6057c73c412580763dac285859b028233ac77a81251295050601d8f6b0a16166c0ef8ef51cf2183c2928537024b1e343698146805700ec0bd802b1ed60d8c8d88dd2805705ec0928141003200ec0cd81e1008601740eb802b016603846e9815104ca198a0cdc03b03360d9c0ef8cea833705ec09280410076166c0cd8f73176a2302092c03b1e9e148c1888e4d028202842bd814d0b3604920cdc03b02f6040c1b88dd3007633ac726814106220534132879908f2131c77d81511dd905ee01d8ef482df00ec0a68e4d02de3dcc0bd8f4f00a61e6477a417b86da42fc037416f8076166c42d88c50d9a01c434b8b6b1e9e0bb44178f6482c701ac1aa91ff06ce1f8c0388f65217e05e47b9415f807601ac018859b0a4a053c1aa91ff06ce01c485f8f7304d605e40cd8f650c0a07e421c89cf0901053e01888f880df00ec02581ff1dea00ec71f803b016a2fa402581ff1ba60994017859b029a08ec11886d10d9a3d3c35e869712963dac03780a5071e307c7b28f351d9501be02581ff007638a46e98265016a2fa41188f4f0b36053411d86cd0d2e252c7b5836d0da21a9c1138df7013a01bc0848d6d123e0fe41ce88048283012c0ff80b500763dbc6e98ceb06ce05041328ef482830c447ee8b60820700ec115891f1606026a063d1231bd902d601d859b0096031c1aa810300e201140ef8e3f016a0424292814d029e050429b414f844e00ec6fb809d009602d43c686d3028e07fc71085e10649053628581c0828f39347af8dd2828318248589038820700ec02580b5018e0c4408f803b06aa47842d6868b0d122bfc5e28e3f03be0d8c0818e491af2424c09ec13d0275040e188803b044e37dc04e8fe1009607fc6e9810305bd04f620b84810872391a081c03b1ed612046e98439082e3d92063c0c7044e00ec0258df71c7e02d404e81df0212149409e8e20818f00ec5e282270b36012c0818e3f016a02740ef8109037214944578071064a04f47268e430a0a0c142a18c7d0f0e1df42d7822b02822bfc063809a828319542108d03063a026a09ec03b0b36142c0ff81258862374a084d01f1bd9037663e80dc820700ec6fb40dd83be37b205accf71de9012e0258ca701ba359405a803b1a1a040c1888d610c8204941aa811f06c647846af87bf19fa34dc13281091aba)))) (q (q (q (ReplayFast.packedGroup 6 0x401c6e1801f007615c42a680d3259a479c82b85dc81a7007c07d808f05ba034c8598121878e11ba069c033200e00ec07d85710a9a370c1e580a11d462f3c51f40ab817202aa00fc121011e00ec00f847f14e9007e097851b00e200ec6f892d302421dfc01980d302d20944012801f069e047c51040d3825e146c090877f1d62047c06987f50ef104be01d8df1024200cc9278571259a3d4c7138149025e451c40c4149807629d417585f71dba1e0a097c03b1be200cc9668f531c4e04843bf8eb1023e23ac50f80d3022e20640628fff0ce2028484e8a0c8243401c019c033024204bc0a48165000a415c0acc2dd21c50526019847d011d04be019808f08fa00ec60d412180662d3c84d85de80671f84090803301d90486019891f169e02b408f80d3811e114c01d855d022e23ac51387ed143d00ce047847f01f60ea43f08355169e05941538b61015a00ca047c7e102ea00ec04780d31be20942079c03b1be103b600681e081a703bc17881311eae0032047c2f11272003401d81e100533f64699400d801a00ec6f880e5005206a4097875d0fc205d2014c00d00764b4c6f880f301ca0b7416d82f90052306c04780f3001a00ec07292d31be20b7416d802918360652047c08f02e900a617c803b0c42403c8ac85191806052c04780290325003601d80e5001a18145f98f80801b00ec9698df101e603ec0068519180609c48da817b249e03b40698dff04ea08b417d89af23d22fca076c00d01ca05640198d6900764b4c6a791b50a8203ec1d4855d2376224c08b83170e321c94076803b25a637c40bd8af30a3203940a480c081db24b45848aef093204845a190f4801b039407980ed032a003401d81cd1636397411640ed80764b4c07280f3237600340ca80e506f603b20cac37b0d3a04643088fd481db00ec0e68b1b045a06540ef85710a3603b20cac22d03be1c12079c0e506f600ec0ca8519249e3d4c07281df044603ca0cac0e50f5103ce3b2822c81cb027c094812703be42cc01d92d301ca089407691af237610fc23b8dff0d1e0b02076c0fb07520aec0198dc31ad22d8415380ec81cb077c01d822d01e609ec13c82cd032a20240724195807608b4079827b059a09e46f8812903be2dcc625418b93ce12c44aa40e5831600ec11680f304f60b4c17d82cd1be2077c85980fb100e2dcc8029225032a424412390b318be039408f40f3807608b46f8807f00f2077c079877f169e1b145b9824f07320b3c0ec81f481f3220c2d240f388a600ec0798117139223ac4438a2681e700ec11692d3025201fc093807903be42cc079824511fa0bec16782a5235e2ca48dd920f07c203e2079c03b25a601fc85981c703b646bc594847702ca0a8c4108dd90a6a03ca151c967096228f2055c0ab00950a7e01d8d3284cf4abc9068b3f04ce10f40c7420f972e35bc61441bba376083a04fc03b013d06e601d8571249e31a204cc099115106561ef80cb069100662ca80188313056c40489d70786169a0b9c15124d504160068277054e0a8c0dd400d979e370c00181051c9e391c7258507173e0c1c2d880e90f3e1e943d083bf0d7a1c8434b8483090a204c721804b172239340ef8ded0372149429b877d0abe15040ca800d1fbd0416001857d0a16000c01e8dc30eda1b4435e81731ece0a7c0828f6c82e700f43b686d10e42121c31e8eef1eca05cc0c4804a82e7010c8a38ad100e2164c7aa4003979e370c6ea8dd11b9a35e428386930f3e1e9c3a586d30eda1514001803900e205cc35a84851b950a9e14c8e4a85473e046e182770a160a7c30481791ddd0a7e7b3838f02a2055c1b0804a837706ec6d342998ed2384a14bcf7f1cae37843278e7e83e30894167903b03e2348a14ac1a311b904b627785ff0259006600c8590829300640a4429180320e12147c019061d0a2e00c86428227006408941938032064a140c0190c6109f600c871e84eb00641c9426d803210ea12ec01907e5091600c887c847700646c2422f80320b82114c01905d1089e00c884e8443006468040f9803203e2105c01916e907de00c89c083b3006443241cf803230e20e5c0191c21070e00c8ee48383006466a41bf803222aa0cfc019106d006e00c801a83370064452417b80322d020bbc019114104ce00c813282470064091416f803214020b1d04d123e0d0482a40fd96e20a6407e415f9b8a187c1ab83631b8d053e2b2814d8002045a02ac27f00aa073a0a3c22d030a462a0a0c0bf02ee2eda02bc1a500ae001455440c181822c0424f8af4824b1a1c8304117822e264c25b823c822f08f400284a9160d041e3478bfa820742fc03840f786c601c205dc043017503b66f6849d1c95037612b8b611975031e64d8cea818312a425a40b788721fbc2d1400f801e021c7e380b2816b00640218faf0a4d02760938610813706bc1f7406f972a2d9409b402f9e823b1434d8dbc8057108c2844025a40610542168dcc800300047888001007638fc000803b044e08ac7b78fbb1c96462c8b18e910a220ac457f8dd11d92215c0738ac102a22fe4435400d878601c2000c227007600346fb8025001a0004015803b00e21b941db8429104e1c8c369823b1d150096017800d000200ac01d814d003214740fd8d93004a0544037838f1d4a16ec3e991a480df00ec015800103f6364c1328e8a804b) (ReplayFast.packedGroup 6 0x286447489c70186160435787950f5e01ec4af819d050a0fc40358a170f72285423588488103284403d895f02ca000450c815908f6020404785651ed5020630b8a1508b2284a03dc00501b228341788a1701b22834044845311d2000450c846f00d6020403d8127048a02fc07c408981b2283423f816508a6285c47480a102d202bc05882c50111036650b817101b206a40358fab13fe04ac08d8a150bde19cc71184d10ee61d5c085843706b60b940b58355064201c20b8c3550352114c7f2884a81b3285c3398e2311d213443ba857901b202842b9800111d2285c50c80f9017e05a404e816b835204ac0e1846e82d3283c2568a1682c7257c0acc4b1142d052605c804a828b42ac697412f822a3eb2090c0010459045e1158144820f049c14740ed816209f200fc419003d015e0d1805680cf019c0b140e58aba143206ec3f70019034e01d8f5281a300ec92740cb8302137205ec03b180502b601d92d281070034859893880fb139413d4075801a0f42034cc0f169d00a601d8280804f095c447402580ba225200fc5151191006e2cb85951125005e84d800c802b24e4006c00d003611d400b400d8036009c00f801701f600ec04f800d078e146c7cf8571015a09ec00a8bab03ea2e3c2248158801b006c04f800d08a6009c00b80fb007615740148c73065e10e4034823d0ce200944d888db110e02f406b89a520fa07d2012c00d0036027c014801718e610e40348025096224f2034c071167e376420a83e4804b01c400d8017001a00a46398439013e00ec96980270aba02940ce804b0bd60e841a7802507ce08f433890d701ad00a601381708037005c08d82f1002e00a403a844f0ca619845f6800d004e006a014c07d001a009c00f80fb01da247c041851b1e4a00a48df822520fa01a41374029807600340144083801a005c01d8c99007615c400b82250d1e2bdc2228027168a07d203ec621002e17d4006801f0bae188c34381e100ce247c298829f03ba05ec1f34027803e00ec013822d05a6225a013c0170e3a03ec07682170432003400b8121004e140c28c82ad00fa0fa41a381770fd101f6006801f04ae005c21780fb0752247c03882bb16c232ec7258e3b0532080a013c00d003e095c00b80fb075200ec2b8854d12760f2c05880af02462a2c7d2401f802e007c01d80c10676097a00bc03b002e0304047801f04be0dc401388430371009e00b851901a5006e7c0800b0c421d8200bc03b1be2006c013809f002e00ec23f80e514ea0b340d78117108643fc625402785e2006e00b801b004e12043ff81f4804f00340984017807608b401d807d001a009c30281e11a66233c006825701f60ea4030801700e20aec5b08e3b1c96202c65d4017807637c400d851b015a3e7c00b92cd04aa1cc40fa407da14e009e01d868f004e01f46f892d30a322bcc20e8f5315ee180c0e8811d226a07ac6f592e2804f00ec347825701f60ea400680ed188e37c49698d330c062bdc28d8587004e1cda03ec07d00764b4c6f8868f0c2a3e44699851b040101f601d92d31be21a3c07d80d10b2e44cc36d839500fa04fc6ff81e1046a0ccc08e8bfa80fb03ec0688597007637c411784e92266006c0838a750c720b4413140358c6604ba00dc035003609ec01d92d31be22bcc0bd9216803700ec9698df101f6007c83e822d220e0bf4069817f003500d601a80fb007601f4041837122c241f415580fb007641f49699016810700d406e8379010a00d203ec0dd06ee03745a6808f00764b4c03e865d259a18dc6288b6d027e3e3411082d30196449203ec0dd00764b4c0a48c5116da020c03e83910415052601d92d3249e15c42a68397079644141d0835281bb00ec6f8816b0a364b3490b4035807637c401a854b0a9a485a01ac0c1007605240068571236a146c0f08c4704ae003407d83a900e20a9406e8b61006a38ec72582a70c95052600680fb075200ec11681490182095c0f08c4702b215c428d8737023e01c403480dd16c200d43028e3b0c96392a0acc54d072e37ca0a4c00d007637c496980c1007608b40f088cf1a66312413d8af302f612348cf8272825f069c14a8748822f09e406940e5810a0392069c08f018200ec0698a75022e007c12f837103c24b4c1f382ab1c1d045e060801f007615d412f80d314ea37c40e58391022e400415a8b4f0bb9045e04780c1003e00ec2ba825f06e20db41ed83c5009207dc0f0881f067e0cec6f881071ef60aac36f81bf05b5041e11281d1020d034e047847f0183023c019c03b01a6023c019847d003e00ec01992d3022e0344060851b0371030601d8033003e03ec969811701a200348f983a91f1a01c413380c0822f00348f9803b045a305c224858c806700cc6e1811702ca056482b803b025e2934258896c825f19bc04784530aba14d42d0879b0eee04bc8a781a111a504be07d896b11ea0294253804b1e22291c1e285e6822f03ec00f8dc3022e25846c184b1185a289a08bcdc311d6059401d8117011e114c09788bd144e221c17f412f8076023c96980fb003e08b4871913301a241f416b91e524ee06b433540d38a321f442ef4033800a06a4006929e803f00cc803801f0a3601c40698d69025e03ec1d48b611c9e35e41538e4b085a14fa097c51b09d6139c0198355023e3ac45ef40d38066401c6e1401f8066)) (q (ReplayFast.packedGroup 6 0x1460458176806305dc47a8077139a1604061803100f619fc0d191270f3a07f40f64031815a210c81a81af0256199c08a8031005a01bc0364031815a33240d7812b021601dc0bb89cd0b0223d487f8a03108640d43338a430bde0a1c02880c30262114c6d3803102ca020403986a5011e1aec60f80ff234e03a407186f501aa05b2040c7b710f101de11288f502ee01ec41187130e1e1d5c056813108a6369c66480b702ca01dc5138475148628f42f489010832020421a8433021e04ca05bc177001a08e42b28eda815b28f403580bf0852369a047c17711ea089485689cc8117418c043c2251399018e84d816480bb0bbc090405584320742029cd87236239d201fc0bf0a1e369c072905c8077415c006403380e2012c2f98e3f093a0422001c0dd002a000c0198e390a36034c40c4033800600cc12b803b01f6047c1d48fa4807702b406081bb015a03cc00680031ffe04841f3817b04f5000e0069057001a0fdc00a809f0182095c07d83a9002a00fc090800d000601c401d8b611c26426c067403b801a00ec08f403f801a02f401f808f2332156201fc12111aa233c59188a8801f077c6f68e4b1c26003c6bc8d690056392401f805d001e35a46bc83111a9e010c0eb81291bd20384029805506361c8c35f90b5020101561d48fc880a7409405b833c807f075c0078311023e35e400783111a9e064c070912502a210a42b7400f8206393c00780711c7218f4726400f9c9e392c283800f1af2010c1888d69007e0d548c08535081a075c02e8de90252370c6f18e471652292c2d183dd032d00fe6bc8e4f085a392c1538d691b8614fa007ce4f1af200fc038800f1c92109411e403f9c9e35e4216823c800f003c8bd84f5001e45ec0038cd1000e00fc00790bf06aa011c19a8e391e2636bc78589211da9001e01f800f217e0d54023833522f6056c1e18e39000e3d6c6e58ce11dd624847a34007801e14742028047106200fc0db90bf06aa0cd48bd8e39060a001c6758ce919be14442a192a90a46482c36982c30d91001e007851d080a00fc85f8355008e0cd471c8831000e002425e8054800f38e40298f4f1e9a37047748511255230843cc8ac10d96128400388fa80a738e4029823100ab3dbc75d8dd0807f003c85f8355008e0cd48bd851d02b60f0c6bc8e43197638ec18280531c3e10140de8e0701ce20c409981531119003e031800f1c72011c3de8faf0422051a007c06302b60f0c7ae8dd51c723dcc7278f15007a011c6e192a90d961b447cb87250d7a0154043808b001e49ac7568bcf02ba3a440a382130b1e168c07a803f07fd01560318ef71cf638e47b9815b07863d742a183a9071a0e2c24283d31ece07e40c48f511d9a01547b8406382b60f0c0238e3900c61b946e58d791ba63ebc04881470422084c0db8d871b5e163c1068a8b007e048c3e68dcd0606149413b406382b6011c71c842b02aa341413581730c7a1c548ed814502a202bc0ae8b5f221203847658de900c606220a2ce391ede0d84675814504623d3a0b9c1790c7a3d920aac15b0c7a3e8a0a9c08702e505161b687e303c1007e6f28e5b1f06007c7bc4133806203fc35c8fcc809b3c1447a401d8f121c8c354815502a63fcc02680728027004c00e8079026500060008144828f00040a3402d800200b2123c001245d08f6000823c80db0004036424580020aaa11ac001096508be000902a845b00041dd422b80023632110c0011af9087e0008a3e843b0004699420b800242aa0e9c00103a5080e0009032840300045e341f7800222420fac001153104fe000813e83d7000410f41db800229520ecc0011639074600085988397000434741c7800225b20e1c001140906e6000890e836b000451b41a7800226fa0d0c0011299065600088de830300045224177800229320bac00113f905c6000895082d70004481416980022a6a0b1c00113f10586000895c82b300044bb415780022d1a0a0c001138504ee0008b208273000451741058002292207ccc6f1036397a072c839017d036e43683691055034605c8a8b088235b2041c21d00c6135431440178182005c0678eb2807711c40304003802a0304056800d0076020c4068e390a36415c11680d301a20f9c072810501f2146c068800d20ae036c056803b0aba1814342826d179e000c0ab8f20820b034406980f3001a06b40da8161226a319a07cc00d20ae03cc07c8a7f179e04ec75940e5923e499c11140df801a027c49c40db9c72012a05fc071009f332405f804f0106036c0a88e1303fe04e4892804a81b73bc406f80db0c7a3bda06dce1303fe012c6d3803d1de6141404180db038a3a2c12b883104a61e0206fce131b4e3bcc2828ef10c0a3e0428e841f0f02130475b88312211036e36686971de63c2406f8ee8809f036c7098ddb078607fc02740dba2f63bdc6d3917b01ca036c7738ef31c263bac77481b710b60c142a185230d961df42d98eb713ae077c2d3880881f3430c299865117e1036e1b9917b020903661358da6817f33240418ef481130ed48064081814a10440b6407b91d2000450c8081018a15fc03d910d12bd0206040909b02b201ec4af40819422020403d8089142a20b40b14089941a05940448a0d08be17a403d895f0002286429a8e890f361acc3ca875711d206742cb8141014a036a044c1650002) (ReplayFast.packedGroup 6 0x11f42ef4009842204841668898800300a4004801f042204848df88990562000433090a2800300a4004801f0422048444c82b1030e46fc166801305f6310400086db0cda414c5058dc2801300240068e28805300340048e29002e007e006801d801237da00bc211070631040c68121048a07ac17d808305cd002600b801d003e00ec004803105f60be444c805f00522f5c05c8ebf05a601540098da71da603f421482028053007c004801d05f60be4014805f89ae0032004c03b002e027c0908211042e077c00f803b003a000402f80b91516002448c8e0c801345f409680a101a236b4745807107561b94214800880bf0074014c0010791007e0148031208a005c01480670b7a077c00e8fff001a45f401882ef1c3a34546d7805f075232fc00f87890e461bf403982570466054477682a104a901ce0188c931dda3dd42ef406784e63af4009405f83be40c405c4029802e048410880df1079007e65f8e1d06ce3c4200ec0070075005e02681df0002005c090822103a6087410581d5042200a40a88a8b002a03bc03986510262001c02f80fb002a156c28f9245100e025c1018ccb1c561cac00f801d01f2207202fc0b1015e37a2024cf3d1d3a38c2014c017024208440ea822103be00040988007005203cc131804880530b6400a82b50052090416e4049824208440ea82210002000c014c55b0a3e05ba00bc1df1086005a00ecf3719ba3d046de817d1e89005e00a82f905f600c4112801703320a242c185fc802f077c81a401584f22d3c00940018002207c00e800d078a20340149057002a013411081d303be012402f83b3039e019c1bc801680bf06b40df401d83be000411b83c300e20074214881f0dc9007640f86e5000208dc1e1917d075204b402f80a1103e0b7c906800985be0c6c39186bf018e2f2419c8009003a040202fc81f1d150156169806e8077077c0984017878a00ec406811f002d000607d881f000202e46fb4001800208842a8852b043201540d58eb50d3e0f7c41f400180fa077c03b80010416085c02f82fb05a601ec32d86290bee177a03dc001030601dc03e81df04160bec37b82cf05a638dc10b805f03220a4c1de400180fa077c03b881f026a024c35a8a8b02ba01ec10e80010cb619442aa84890102114c00280fb045a11e2040c0930475000600080810476001412340818dee161411d8619111501ee03e813515160c4c11282fb00f6196c146862880f701f416982fb012601dc2aa8585091201ec80785de80f701f403b82d3103e01ec2ef407d81f6207c74c8243017101ee03d80fb17ae02e435a80311d7e1ffc009806f01fa04dc101407b81f6398c74c407780f602e45eb8afd103e01340ae807d04420874105807300ee1944009873104f2467c62591a1208501f603d804d01720b4c036407781262f5c03b407b81f608da03bc257169e094483883a480e701f4009824d169d01be03680310bbe045c2ef801300de1f2c065859d004d01be00980072092099412c800700e2177c2078d9d02224642036cdc30025018e2c090a880a3115c753403180a21a1c01882cd00260b3c0928111035e0894016806306c2045c81a806f00d201b2037c1e11f121a7a036ceed00da408c403406d802631542e3845080c73bb4078900f12123ebc05982cb029649f41f6405180c643fc0288031059e0e841668013169e078415a822505f618a2031c1af00a200c41668013059e0e847768085045244940cd8361169e023434e822505f6199c7a4820080a300c416685de806300c411281430e0e194416491631eea2fe40264031a07a013401886511b3101363bf827b002500c611283a1016a01348b1803103c2282c329874f058d01361d080b5206a0b22018c3a122c607842788a0b24b20772009c0310026415c03d401380260fdc01840138062018c026801303460bbc018805100da287c2bf80c5000a258452087f904561c4c05186b30e661f3c84183d91f9a1a8439284a7011101b6009872700990146009804d0e4e00c40028961097228746168a24802701440a6803100da086c009818100e601bc0da834b0662177c11e890d1ea101ce08c8031000a071c0d8804d027229fc05380bb009501be0188005038e30b408284a10479004e0d884710f7230bc009837b00fe089c41f406d806200140e381650386119411e4051a13600c2026c031000a234c25b88f0806300c4028804d0aca0034789404d809a12c4018404d80da01bc0188499009a25a416d90791459013602682cf006212a403984c9140d01ce112804c80df00c403784a911e101be2ee806f12ca00c40e382db0aca092c2d3406f806201bc2548a3280df01bc050923e80df01b4419803080db00c4028c4a904790136018807b05ee1c4c359804d05aa01440368497093623cc70a8a3480db00c403d82f70e261ccc2d3838100da12ac47880a5043d01b646981c720de2592028c04d05aa014483c80aa80a300c424b849b095628ea026c03100f60bdc3898777009a114c438404d84720594018807b05e2450437884ca806300c402688f500f6068c0bb867f061a159484492bb0e1a191c3c7863f0c12059411c82431b410136043804d02ee23d42c080c30f76418c8868791141225ac7f58beb02863fec32887a2809b05dc2b2867111ea014450482cf12d601340ce90d7010d))) (q (q (ReplayFast.packedGroup 6 0x54004862b01ae173425b804d02c101463e287970f861ebc29a859e809b1f9400a87c512aa1e5c29a8e88806b00e44ec8035000a254a025c605008f000430a8008807b0b4c00940398952035a01ac4b701ad009600881208037313408f400f801e006c0b3400f859e009400a8009001e181404d4025804a0b4c009801b004f000c64184d904d2100a012c2d31c821b1c004401b844a006c018918b000601bc745401b8062462c00182d3107900660908011002b021401440118022003c11280090c0a006410480030002005400d8d25191214d47788609004e04f401290410469009600480031a4a322477880010c12009c09e802504ae33fc3ee80e7006a395c36b8e7e806b000c67f87dd1de2392400081ff0079009e00186591ee607fc1074025809a382200dc0150032000c00081e100d6006c05f83631a75006e00a800103c2006402580090c1e182c8c28034802b003c00c8001002a00941dc801b109900960078019002a3c92010c18f1e7614d411e4015802a00a400c800908be119c188800f044a1814000806b0772013c0648091109a3c1c3308655222e424c26984bf053a29f200ac0150d6a003c00183e71d4e011c0088213012221bc0108a8a802b003c00c8ce7001e000c1dc80911d4d00460088009001e009401c804300060052012c003055e20aa00ac0ed0579004600c800f1e4a00640078011217e000c717800301b5004600789310011003e0138015001e0d84014400f844a004416880150032000400781e08023005400980070012181400c800103c200446ff811f004a370a01ac0031745005600a8034804f0054001883c803308940a780090c0a00640018ef48033082402d40158052004610988a902fe0044109806714de041a008c213013a0894109826103d20b62004c027002a004411c8015004e048400880010032078403f807903820024109805111524712004c001002a009c0f08009000600d47538361019a003a028c0150002009c0f0807f002201e40e0801904ae04841048003042622a413c8ef1182607cc8be85f319fe39240e2803d009a1b3c0ff86fb183239fa026c0031d9e07fc6964019802a0484000802708a600641bd822300120784310918503e6012e00180f71c7d00f669688611a3100de2b281a0806b000c6fb4023859a004a00ac01105f2009c0168023004e005400481251f12420408f40238052009c00a8011059a17643ff8117004600d4001803700b20d840cd8b57022500d6112801105f2009c343800903de1f6c64a83eb007a019442240238006008c7768337006d00ce1b08df6802b004417c80270d0e00246bf84490c3a305c2f880150566230c08f4011804e002401a80290086019c026801106c2075c003861b0c323dd408f8033024211dc0304011806a00a40138001233a40f40908039109a004201ec095013100ce000874716f9009e00081e1004e00cc0908003000201fc01e84c306c219ec6ff86610caa428488b90c300a100f60018df70096009c01e80330012000402b82b12082015202bc027007a00cc16c40558242084c03f822905620ae40f382b71152064c0d880e1025e048410a800322fa0b740e582570b0a16fc3fe8b5902be404c2588ac08097009c01e8033000637dc16c82b1230a0052013c03302420024001807900fe06a4025800f1bee009c109832b230a09742758c4b0029009e03c8121000600046fb813f023e084c0cf8c4c801f06a403f807902a204840018001001e04fc02a917d023e483c8dd8c4d004e13c408d8bff0522081c3724055800e03b4444404b807a0b4400980090066048402a804b23762ef46e14055823e46146e1404b85a200046ff82b10bbe005201ec033024200d4121803980ce01342de804300023bb41d0867b0cc2197484987c8806b000c7144033844a00cc82b8b8e8067415c01c8033007a061401a89fb095207d201ac0c3009619f40e48035045d012e8318a9c807b23948318185122100ce0ab817102ea030c0198673095a04ec01a8039814204d201ac56308a603b42b940338962050200ec8290025005e018804a8013002482b800921360484004814f029a00044968aad00ae42243fc870d15de1b746ff81e3040a001482d4009803a002400b800103c200cc12b81210412053c0a88003006a06a4916802d22fa00e420d8de51e822b041c788c501c23de45b28f728073000c8be80011d02399c6c58e6b007a0e3c2e591b1171639f473782970a422ca201ac009003a005c000803304ae053c0018def1cb636042928e5b02a206a4016917d1c6a14ec119878c8067053c00180130472389476d82651b5d005e34387070ffe053c0098003022200ec8c880fc801300e40a785c900aa000c00b82250316002401885e1003a000c000830b0065005e0a68035002e1cbc3e340398052015400e91f30c420d84039803902420d840018001029e017c12b827b076621ac45a8389104a127464280451c6901ce112818b0006053c02f827b059a002202fc03b002501561d488d7029100ee07c8e1901b23bf2014c00103c1007657c84a91611005e4bf84b1155100260a69063151a12c44bc40018006000400e8211001204847ff80292172005a014c0010422048434681b31ffe31040c6885d0fe50026000821100123ffc090400980120ac444c8c90803f) (ReplayFast.packedGroup 5 0x3ffc01f8031003e01a4013400b8032114c0078005002e0024003800b029a069c0d284c5178201ac87f81588017006400380090b9e19bc00b800f08a6001444385651322014400d86450fc9001e00c80071fee0064003909b006a3ffc00e8045007a000c000803303c1001e0058007001a011c2338463002a2492006c019006a004c005800d008e18140088023008a0094016856503ca06e2003c0370096253c00380151251001e0d0800d0a6a001a005c0150015008630780068017006400980350012002c01081a508ce0534014806b2239002e00c8009006a004c0108887029a13140358fd90015008600c80170eca006401e802312fa069a009c019006a00340d7801500960004007802900120d840938021002601340218e99190601541c48041007209fc0ed81e51d1d004e00c800f06c2008c0338e990026041a010c0191c5e22d4011804480170784582800a80230824010400580220012026c20900ad007e12b801e8093095c0f840458412026a021c2090fb5004e11f8012808309c4009403f84ae0b6a003c0071cb500e60038e06805f001c70c402d800e37ea015c0071cb100960038e568043048400a8764800f00a40428039000e177c0368007810a001c82b8024803719dc2c082f2800f001c84a8257000e01c431286d10e420104006806b004202a457e8fc9062602e40ef808d0de23d2400d8b61007e014c1d6824900560c8a010c02102ce0b4c012402184b6001e006806b00420c44027802d000e03b443780091f76183c753402d804246140128021005a08940358311009e003413d82cd01360152010c3a9001a01d4012803100220024025918b004200bc66780430eca003c1b04043806200448c5804b035e010c006825705a6476c89283611dda02343338457094a13b4024828316c207ec0af84171d5d00be12b806b031e02fc70e82d304e20d84017804903f6183c74f40218022012c0048031035e010c1d4800d04ae09ec16991db224a0d8402b808d11b20734333814f0816115c01040398c0a0022016c045182604a40164017800207840428016806b08940024017801219bc008800501860094052819d21aa12c435680eb002e030c0318168800b00e40908a310072048401a88290182004c018909b000a01342ef806909b101360048039024200d4414922a807300e4026805d13be00d44718163001a15940188d47014a06144ad404d81ae01744ef8035059e12dc4ad4035809a00d400782f10d3a00243b2860500720b4c0864057835e000c00090410232424c3ed865305fa0b6c138811d05161c2400a8c8300ab136445a8609001101360028035806a)) (q (ReplayFast.packedGroup 2 0x2400386050006336401d4001802a0064000800b1fed000600b800b00121814008814d000207dc23386f1034d000600c8011029a002c3b280070012173c00b800500060004012802b03c201ac26281a703b203b40244011801215940088003004200ba008c5650016000c012400b8032001c007800b001b) (q (ReplayFast.packedGroup 1 0xc00381a1000a24e2003c019000605340048001000e119c0058ef105361a740b5400b8032000c000800f09620652002c019001e003400340038aca) (ReplayFast.packedGroup 0 0x150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28292 : (runProg 6 (evenMask 217) (s28292,get4 s28292 0) p28292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h46 h62 h72 h74 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4130,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z5511,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R Z2133 u106 106),(R Z6402 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z182 76),Z4542,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1361,Z5650,Z1361,Z1361⟩,⟨(R Z2289 u106 106),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3274 63),(R Z7395 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4832 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5779,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6899 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,(R (R (R Z7690 u30 30) u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z743 79),Z5139,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z6070,Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R (R Z7051 u74 74) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3771,Z7848,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4184,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1171,(R Z5544 u106 106),Z1171,Z1171⟩,⟨Z2150,(R Z6460 u92 92),Z2150,Z2150⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7243 u30 30) u82 82),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z247,Z4638,Z247,Z247⟩,⟨(R (R Z1415 u12 12) u20 20),Z5709,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u46 Z2355 46),(R Z6720 u30 30),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3351,Z7451,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z555 79),(R Z4859 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1754,Z5814,Z1754,Z1754⟩,⟨Z2594,Z6936,Z2594,Z2594⟩,⟨Z3639,(R (R Z7731 u30 30) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z762 15),Z5162,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R Z6140 u74 74),Z1919,Z1919⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7106 u74 74),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4390,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1268,(R Z5570 u106 106),Z1268,Z1268⟩,⟨Z2224,(R (R Z6544 u40 40) u104 104),Z2224,Z2224⟩,⟨(R u63 Z3234 63),(R Z7263 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4694,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1493,Z5729,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6785,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3456,(R (R Z7590 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4887 u72 72) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,Z5860,Z1799,Z1799⟩,⟨Z2700,(R (R (R Z6985 u30 30) u40 40) u104 104),Z2700,Z2700⟩,⟨Z3680,(R Z7766 u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5188,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1956,(R Z6198 u82 82),Z1956,Z1956⟩,⟨(R u113 Z2953 113),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4500,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1297,Z5604,Z1297,Z1297⟩,⟨Z2253,Z6600,Z2253,Z2253⟩,⟨(R u127 Z3257 127),(R Z7296 u30 30),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z406,(R (R Z4806 u72 72) u106 106),Z406,Z406⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5754 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3536,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z5105,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1828,Z6006,Z1828,Z1828⟩,⟨(R u62 Z2761 62),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u62 Z2761 62),(R u62 Z2761 62)⟩,⟨Z3729,(R (R Z7818 u40 40) u104 104),Z3729,Z3729⟩⟩,⟨⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z5462,(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z2022,(R (R Z6266 u40 40) u104 104),Z2022,Z2022⟩,⟨(R Z3015 u106 106),(R Z7165 u74 74),(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4146,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,Z5528,Z1129,Z1129⟩,⟨Z2138,Z6414,Z2138,Z2138⟩,⟨Z3086,(R Z7222 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z201 1),Z4560,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1381,Z5659,Z1381,Z1381⟩,⟨Z2338,(R (R Z6648 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3298 127),(R (R Z7423 u30 30) u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4841 u72 72),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5784,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),(R (R Z6906 u30 30) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3613,(R Z7696 u30 30),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z747 79),Z5149,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,Z6080,Z1893,Z1893⟩,⟨(R u127 Z2837 127),(R (R Z7065 u74 74) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1217 88),Z5548,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u46 Z2154 46),(R Z6472 u92 92),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u63 (R u62 Z3127 62) 63),(R Z7248 u82 82),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4654 u106 106),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1468 u30 30),Z5713,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6731 u74 74) u82 82),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3359,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z609 76),(R Z4864 u72 72),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1761,Z5825,Z1761,Z1761⟩,⟨(R u113 Z2632 113),Z6945,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3645,(R (R Z7748 u40 40) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5167,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1924,(R (R Z6158 u74 74) u116 116),Z1924,Z1924⟩,⟨(R u88 Z2889 88),(R (R Z7112 u74 74) u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4422,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1277,Z5578,Z1277,Z1277⟩,⟨Z2235,(R Z6558 u116 116),Z2235,Z2235⟩,⟨(R u63 Z3239 63),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4710,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1497,(R Z5734 u106 106),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3465,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z657 79),(R Z4895 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1810,Z5954,Z1810,Z1810⟩,⟨(R u113 Z2727 113),(R Z6991 u30 30),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3688,(R (R Z7776 u40 40) u104 104),Z3688,Z3688⟩⟩,⟨⟨Z934,Z5421,Z934,Z934⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z6205 u40 40) u82 82) u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2965,(R Z7143 u74 74),Z2965,Z2965⟩,Z3880⟩⟩,⟨⟨⟨Z139,Z4518,Z139,Z139⟩,⟨Z1304,(R Z5610 u106 106),Z1304,Z1304⟩,⟨Z2263,Z6608,Z2263,Z2263⟩,⟨(R u127 Z3261 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4815 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5758,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3555,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5110,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1838,Z6022,Z1838,Z1838⟩,⟨(R u62 (R u22 Z2773 22) 62),Z7029,(R u62 (R u22 Z2773 22) 62),(R u62 (R u22 Z2773 22) 62)⟩,⟨Z3746,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3746,Z3746⟩⟩,⟨⟨Z1064,Z5471,Z1064,Z1064⟩,⟨(R Z2028 u104 104),Z6298,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3024 63),(R Z7173 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4158,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1156 88),Z5534,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u46 Z2142 46),(R (R Z6423 u40 40) u104 104),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z3092,(R (R Z7228 u82 82) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z226 65),Z4580,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1389 u92 92),(R Z5680 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2344 u110 110),(R Z6662 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3317,(R Z7433 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z530 15),(R Z4847 u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1712,(R Z5798 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2548 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3617,(R (R (R (R Z7715 u30 30) u40 40) u104 104) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z751 79),Z5153,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1899,(R (R Z6102 u74 74) u82 82),Z1899,Z1899⟩,⟨(R u127 Z2847 127),(R Z7073 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4342 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1236,Z5557,Z1236,Z1236⟩,⟨Z2191,(R Z6490 u92 92),Z2191,Z2191⟩,⟨(R u127 Z3163 127),(R Z7252 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z291,(R Z4659 u106 106),Z291,Z291⟩,⟨Z1478,(R Z5718 u106 106),Z1478,Z1478⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3395,Z7481,Z3395,Z3395⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R Z4876 u72 72) u106 106),(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨Z1770,(R Z5841 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2636 113),(R (R Z6971 u30 30) u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3654,(R (R Z7753 u40 40) u104 104),Z3654,Z3654⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5174 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u46 Z1932 46),(R Z6174 u82 82),(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨(R u49 Z2920 49),(R (R Z7122 u30 30) u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4440,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1285,Z5584,Z1285,Z1285⟩,⟨Z2241,(R (R Z6574 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u127 Z3248 127),(R Z7281 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4724,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1532,Z5740,Z1532,Z1532⟩,⟨(R Z2479 u40 40),(R (R (R Z6832 u30 30) u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3495,(R Z7631 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z671,(R Z4901 u72 72),Z671,Z671⟩,⟨Z1815,Z5978,Z1815,Z1815⟩,⟨(R u113 Z2738 113),(R Z6998 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,(R (R Z7781 u40 40) u104 104),Z3703,Z3703⟩⟩,⟨⟨(R u84 Z948 84),Z5432,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6210 u82 82),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2981,(R (R (R (R Z7155 u40 40) u74 74) u104 104) u116 116),Z2981,Z2981⟩,Z3903⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4526 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1321,(R Z5618 u106 106),Z1321,Z1321⟩,⟨(R u76 Z2275 76),Z6626,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 (R u62 Z3266 62) 63),(R (R Z7370 u40 40) u104 104),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4819 u72 72) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5768 u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2530 113),(R Z6881 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3574,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z730 15),Z5117,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1853,(R Z6036 u82 82),Z1853,Z1853⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z7038 u74 74) u82 82),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3759,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R Z1071 u86 86),(R Z5489 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2087,Z6320,Z2087,Z2087⟩,⟨(R u127 Z3045 127),(R Z7189 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1162 88),Z5539,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2146,(R (R Z6450 u30 30) u92 92),Z2146,Z2146⟩,⟨Z3100,(R (R Z7236 u82 82) u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z237 65),Z4616,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1395,(R Z5691 u106 106),Z1395,Z1395⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6710,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3324,(R Z7442 u30 30),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4853 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1736,Z5805,Z1736,Z1736⟩,⟨(R u113 Z2572 113),Z6927,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3632,(R (R Z7724 u30 30) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z757 79),(R Z5158 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1906,(R (R Z6122 u74 74) u92 92),Z1906,Z1906⟩,⟨Z2855,(R Z7097 u74 74),Z2855,Z2855⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4356,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1262,Z5564,Z1262,Z1262⟩,⟨Z2217,Z6534,Z2217,Z2217⟩,⟨(R Z3175 u126 126),(R Z7257 u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4668 u106 106),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1482,Z5722,Z1482,Z1482⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6754 u82 82),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3413,(R Z7576 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4883 u72 72) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1789,(R Z5848 u106 106),Z1789,Z1789⟩,⟨(R Z2670 u20 20),(R Z6977 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3665,Z7758,Z3665,Z3665⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5179,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u46 Z1942 46),(R (R Z6188 u82 82) u92 92),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u113 Z2943 113),(R Z7132 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4470,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1290,Z5598,Z1290,Z1290⟩,⟨Z2245,Z6580,Z2245,Z2245⟩,⟨(R u127 Z3252 127),(R Z7286 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4759 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1550 u86 86) u126 126),Z5745,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R Z2505 u104 104),Z6839,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3505,(R (R (R Z7640 u30 30) u92 92) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z692 u30 30),(R Z5095 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1821,Z5998,Z1821,Z1821⟩,⟨(R u113 Z2745 113),(R Z7006 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3721,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3721,Z3721⟩⟩,⟨⟨(R u84 Z952 84),Z5450,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2002 u40 40),(R Z6228 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3006,(R (R Z7160 u74 74) u116 116),Z3006,Z3006⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4534,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u92 92),(R Z5635 u106 106),(R (R (R Z1338 u74 74) u82 82) u92 92),(R (R (R Z1338 u74 74) u82 82) u92 92)⟩,⟨Z2285,(R (R Z6632 u40 40) u104 104),Z2285,Z2285⟩,⟨(R u63 Z3270 63),(R (R Z7381 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4824 u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u88 Z1646 88),(R Z5772 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2535 113),(R (R Z6890 u30 30) u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3582,(R Z7677 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z737 15),Z5128,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6058 u30 30),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3763,(R Z7840 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u22 Z1082 22),Z5503,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2122,(R Z6338 u116 116),Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4036 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z5517,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R Z2134 u106 106),(R Z6404 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,(R (R Z7216 u30 30) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u84 Z183 84),Z4544,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1363,Z5653,Z1363,Z1363⟩,⟨Z2295,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2295,Z2295⟩,⟨(R u127 Z3295 127),(R Z7411 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4835 u72 72),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5780,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R Z6901 u82 82),Z2541,Z2541⟩,⟨Z3593,(R Z7691 u30 30),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z744 79),(R Z5141 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1873,(R (R Z6074 u40 40) u104 104),Z1873,Z1873⟩,⟨(R u63 Z2821 63),(R (R Z7052 u74 74) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3773,(R Z7852 u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4314,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,Z5545,Z1181,Z1181⟩,⟨Z2151,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2151,Z2151⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R (R Z7245 u30 30) u82 82) u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z258,Z4642,Z258,Z258⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5710 u106 106),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6721,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3352,(R (R Z7454 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z556 79),(R Z4860 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1757,(R Z5818 u106 106),Z1757,Z1757⟩,⟨(R u49 Z2597 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3641,(R (R Z7734 u40 40) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z766 15),Z5163,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1920,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1920,Z1920⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7107 u30 30) u74 74) u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4402,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1271,Z5573,Z1271,Z1271⟩,⟨Z2225,Z6546,Z2225,Z2225⟩,⟨(R u63 Z3235 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4696,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1494,Z5730,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6786 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3460,Z7591,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z647 79),(R Z4889 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1800,Z5864,Z1800,Z1800⟩,⟨(R u49 Z2706 49),(R Z6987 u30 30),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3683,(R Z7767 u116 116),Z3683,Z3683⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5190,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1957,(R Z6200 u82 82),Z1957,Z1957⟩,⟨(R u113 Z2955 113),(R Z7139 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4502,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1298,Z5605,Z1298,Z1298⟩,⟨Z2254,(R (R Z6602 u40 40) u104 104),Z2254,Z2254⟩,⟨(R u127 Z3258 127),Z7305,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4809 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5755,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6857,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3538,(R Z7646 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5106,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1832,Z6010,Z1832,Z1832⟩,⟨(R u62 Z2767 62),(R (R Z7020 u40 40) u104 104),(R u62 Z2767 62),(R u62 Z2767 62)⟩,⟨Z3730,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3730,Z3730⟩⟩,⟨⟨Z1023,(R Z5466 u106 106),Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R (R Z6267 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z7166 u74 74),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩,(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4148,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1150 u24 24),Z5530,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2139,Z6416,Z2139,Z2139⟩,⟨Z3087,(R Z7225 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z213 1),(R Z4564 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,(R Z5665 u106 106),Z1382,Z1382⟩,⟨Z2340,(R (R Z6650 u40 40) u104 104),Z2340,Z2340⟩,⟨(R u127 Z3299 127),(R Z7424 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z512,(R (R Z4842 u72 72) u106 106),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5786,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6907 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3614,(R (R (R Z7698 u30 30) u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z748 79),(R Z5150 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R Z6090 u116 116),Z1894,Z1894⟩,⟨(R u127 Z2840 127),(R Z7066 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4328,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5552 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u46 Z2155 46),(R (R Z6482 u92 92) u116 116),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u63 (R u62 Z3128 62) 63),(R Z7249 u82 82),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4656 u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1469 u30 30),Z5714,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u46 Z2361 46),(R (R Z6736 u74 74) u92 92),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3378,(R (R Z7472 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R Z4865 u72 72),(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R Z1762 u106 106),Z5829,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2633 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3647,(R (R Z7749 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z787 79),Z5168,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u46 Z1929 46),(R Z6162 u74 74),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u88 Z2900 88),(R (R Z7116 u74 74) u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3858⟩⟩,⟨⟨⟨Z88,Z4426,Z88,Z88⟩,⟨Z1280,Z5579,Z1280,Z1280⟩,⟨Z2237,Z6564,Z2237,Z2237⟩,⟨(R u63 Z3241 63),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4712,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1499,(R Z5735 u106 106),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6828 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3488,(R (R Z7616 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z658 79),(R Z4896 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1812,(R Z5958 u74 74),Z1812,Z1812⟩,⟨(R u113 Z2731 113),Z6992,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3697,(R (R Z7777 u40 40) u104 104),Z3697,Z3697⟩⟩,⟨⟨(R Z939 u20 20),(R Z5424 u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2968,(R (R (R Z7145 u40 40) u74 74) u104 104),Z2968,Z2968⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z4520,Z141,Z141⟩,⟨Z1308,Z5613,Z1308,Z1308⟩,⟨(R Z2264 u12 12),(R Z6618 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3263 127),Z7360,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4816 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5759,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3559,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z726 15),Z5111,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1843 u40 40),Z6026,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2782,Z7030,Z2782,Z2782⟩,⟨Z3747,(R (R Z7825 u40 40) u104 104),Z3747,Z3747⟩⟩,⟨⟨Z1065,(R Z5474 u106 106),Z1065,Z1065⟩,⟨Z2029,(R Z6304 u92 92),Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R Z7178 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4162 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1158 88),(R Z5535 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u46 Z2143 46),Z6426,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3093,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z227 65),Z4584,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1390 u92 92),(R Z5688 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2345 u110 110),Z6666,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3318,(R Z7434 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z531 15),(R Z4849 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1723,(R Z5799 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2549 49),(R Z6916 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3618,(R (R (R Z7716 u30 30) u40 40) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z752 79),Z5154,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1900,(R Z6108 u74 74),Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4344 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1256,(R Z5559 u106 106),Z1256,Z1256⟩,⟨Z2210,(R Z6494 u30 30),Z2210,Z2210⟩,⟨(R u127 Z3164 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4660 u106 106),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1479,Z5719,Z1479,Z1479⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6746 u74 74),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3397,(R Z7486 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4877 u72 72),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1786,(R Z5843 u106 106),Z1786,Z1786⟩,⟨(R Z2645 u116 116),(R Z6972 u92 92),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3658,Z7754,Z3658,Z3658⟩⟩,⟨⟨(R u79 Z794 79),(R Z5175 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u46 Z1933 46),(R Z6182 u82 82),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u49 Z2921 49),(R Z7128 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4450,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1286,Z5587,Z1286,Z1286⟩,⟨Z2242,(R (R Z6575 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u127 Z3249 127),(R Z7282 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4754 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1538,Z5741,Z1538,Z1538⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6833 u30 30),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3496,(R (R Z7633 u30 30) u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u46 Z678 46),Z5090,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1817,(R Z5982 u92 92),Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6999,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3704,(R Z7794 u116 116),Z3704,Z3704⟩⟩,⟨⟨(R u84 Z949 84),(R Z5436 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1977,(R Z6212 u82 82),Z1977,Z1977⟩,⟨(R u62 Z2984 62),(R (R (R Z7156 u40 40) u74 74) u104 104),(R u62 Z2984 62),(R u62 Z2984 62)⟩,Z3930⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4528 u106 106),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u92 92),Z5629,(R (R (R Z1335 u74 74) u82 82) u92 92),(R (R (R Z1335 u74 74) u82 82) u92 92)⟩,⟨Z2276,Z6628,Z2276,Z2276⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R Z7377 u40 40) u104 104),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4821 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5769 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2531 113),Z6883,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3575,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z731 15),Z5118,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1859,Z6042,Z1859,Z1859⟩,⟨(R Z2802 u86 86),(R (R (R Z7041 u74 74) u82 82) u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3760,(R (R Z7832 u40 40) u104 104),Z3760,Z3760⟩⟩,⟨⟨(R Z1072 u86 86),(R Z5490 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2105,(R (R Z6322 u40 40) u104 104),Z2105,Z2105⟩,⟨(R u127 Z3049 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4174,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1165 88),Z5540,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u46 Z2147 46),(R (R Z6452 u30 30) u92 92),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3109,(R (R Z7237 u82 82) u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z238 65),(R Z4622 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1398,Z5702,Z1398,Z1398⟩,⟨(R u46 Z2352 46),Z6712,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3325,(R (R Z7446 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4855 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1737,Z5807,Z1737,Z1737⟩,⟨(R u113 Z2573 113),Z6930,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3633,(R Z7725 u30 30),Z3633,Z3633⟩⟩,⟨⟨Z758,Z5159,Z758,Z758⟩,⟨Z1912,(R Z6130 u74 74),Z1912,Z1912⟩,⟨Z2859,(R (R (R Z7100 u40 40) u74 74) u104 104),Z2859,Z2859⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4358,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1264,(R Z5567 u106 106),Z1264,Z1264⟩,⟨Z2218,Z6536,Z2218,Z2218⟩,⟨(R u62 (R u46 Z3189 46) 62),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u62 (R u46 Z3189 46) 62),(R u62 (R u46 Z3189 46) 62)⟩⟩,⟨⟨(R Z298 u86 86),Z4678,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1490,(R Z5725 u106 106),Z1490,Z1490⟩,⟨(R u46 Z2370 46),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3417,(R Z7577 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4884 u72 72) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1796,(R Z5850 u106 106),Z1796,Z1796⟩,⟨(R Z2671 u20 20),(R (R Z6979 u92 92) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3666,(R Z7760 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5183,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1943,(R (R Z6190 u30 30) u82 82),Z1943,Z1943⟩,⟨(R u113 Z2946 113),(R (R Z7134 u74 74) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4472,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1291,Z5600,Z1291,Z1291⟩,⟨Z2247,(R Z6590 u116 116),Z2247,Z2247⟩,⟨(R u127 Z3253 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4761 u72 72) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5747,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2509 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3506,(R (R Z7641 u30 30) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z705,Z5098,Z705,Z705⟩,⟨Z1822,(R (R Z6002 u40 40) u104 104),Z1822,Z1822⟩,⟨Z2750,(R (R Z7009 u40 40) u104 104),Z2750,Z2750⟩,⟨Z3722,(R (R Z7801 u40 40) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z953 84),Z5454,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2015,(R Z6230 u82 82),Z2015,Z2015⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7161 u74 74),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4536,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u92 92),(R Z5636 u106 106),(R (R (R Z1340 u74 74) u82 82) u92 92),(R (R (R Z1340 u74 74) u82 82) u92 92)⟩,⟨(R u76 Z2286 76),(R (R Z6635 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3271 63),(R (R Z7382 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z465,(R Z4827 u72 72),Z465,Z465⟩,⟨(R u88 Z1647 88),Z5775,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2536 113),(R Z6891 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3585,(R (R Z7685 u92 92) u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z739 15),Z5129,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1868 u116 116),Z6062,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2806,(R (R Z7047 u74 74) u82 82),Z2806,Z2806⟩,⟨Z3764,(R Z7841 u116 116),Z3764,Z3764⟩⟩,⟨⟨(R u22 Z1083 22),Z5504,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2125,Z6342,Z2125,Z2125⟩,⟨(R u127 Z3057 127),(R Z7197 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4038 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z5518,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2135,(R Z6406 u30 30),Z2135,Z2135⟩,⟨Z3071,(R Z7217 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4546,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1364,Z5655,Z1364,Z1364⟩,⟨(R u46 Z2300 46),(R (R Z6646 u40 40) u104 104),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3296 127),(R Z7412 u30 30),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4836 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5781,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6904 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3594,(R (R Z7694 u30 30) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z745 79),Z5144,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,(R (R Z6075 u40 40) u104 104),Z1886,Z1886⟩,⟨(R u63 Z2826 63),(R Z7058 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4318,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5546,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2152,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2152,Z2152⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7246 u30 30) u82 82),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u22 Z261 22),Z4644,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5711,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u46 Z2357 46),Z6723,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3355,(R (R Z7468 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4861 u72 72) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1759 u106 106),(R Z5819 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2598 49),Z6941,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3642,Z7735,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z767 15),(R Z5165 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1922,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1922,Z1922⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7108 u74 74) u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4406,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1273,Z5574,Z1273,Z1273⟩,⟨Z2229,Z6548,Z2229,Z2229⟩,⟨(R u63 Z3237 63),(R Z7270 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4702,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1495,(R Z5732 u106 106),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6810,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3463,Z7595,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z648 79),(R Z4892 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,Z5866,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R (R Z6989 u30 30) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3684,Z7768,Z3684,Z3684⟩⟩,⟨⟨(R Z888 u20 20),Z5418,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1960,(R Z6202 u82 82),Z1960,Z1960⟩,⟨(R u113 Z2956 113),(R Z7140 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4506,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1302,Z5606,Z1302,Z1302⟩,⟨Z2256,(R (R Z6603 u40 40) u104 104),Z2256,Z2256⟩,⟨(R u127 Z3259 127),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4811 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5756,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6863 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3539,(R Z7650 u92 92),Z3539,Z3539⟩⟩,⟨⟨(R Z721 u110 110),Z5107,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1833,(R Z6018 u116 116),Z1833,Z1833⟩,⟨(R u62 (R u22 Z2768 22) 62),(R (R Z7021 u40 40) u104 104),(R u62 (R u22 Z2768 22) 62),(R u62 (R u22 Z2768 22) 62)⟩,⟨Z3742,(R (R Z7821 u40 40) u104 104),Z3742,Z3742⟩⟩,⟨⟨(R u22 Z1025 22),Z5467,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2025 u104 104),(R (R Z6268 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R Z7170 u74 74) u116 116),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4152,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1153 u24 24),Z5532,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2140,Z6420,Z2140,Z2140⟩,⟨Z3089,(R Z7226 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z221 65),Z4568,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1387,Z5668,Z1387,Z1387⟩,⟨(R Z2342 u110 110),(R (R Z6651 u40 40) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3300 127),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4843 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5796 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3615,(R (R Z7702 u30 30) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z749 79),Z5151,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,Z6094,Z1896,Z1896⟩,⟨(R u127 Z2841 127),(R Z7067 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3800⟩⟩,⟨⟨⟨Z35,Z4332,Z35,Z35⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),Z5555,(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨Z2156,(R Z6486 u92 92),Z2156,Z2156⟩,⟨(R u63 Z3140 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z269,(R Z4657 u106 106),Z269,Z269⟩,⟨(R Z1470 u30 30),Z5715,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6738 u74 74),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3392,(R (R Z7473 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4866 u72 72),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R Z1763 u106 106),Z5835,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2634 113),Z6966,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3649,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z788 79),(R Z5172 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1930,(R Z6166 u74 74),Z1930,Z1930⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7117 u74 74) u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4428,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1282,Z5581,Z1282,Z1282⟩,⟨Z2238,Z6566,Z2238,Z2238⟩,⟨(R u63 Z3244 63),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4716,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1527,(R Z5736 u106 106),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6829 u30 30),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3489,(R (R Z7617 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z659 79),(R Z4898 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1813,(R Z5962 u82 82),Z1813,Z1813⟩,⟨(R u113 Z2732 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3699,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3699,Z3699⟩⟩,⟨⟨(R Z940 u20 20),Z5427,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1973 u104 104),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2977 62),(R (R (R Z7152 u40 40) u74 74) u104 104),(R u62 Z2977 62),(R u62 Z2977 62)⟩,Z3882⟩⟩,⟨⟨⟨Z148,Z4522,Z148,Z148⟩,⟨(R Z1310 u30 30),Z5614,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2267 u12 12),Z6622,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3264,(R (R Z7363 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z426 1),(R Z4817 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5761 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3563,(R Z7665 u92 92),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z727 15),Z5112,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1846,(R Z6030 u74 74),Z1846,Z1846⟩,⟨Z2791,(R Z7034 u116 116),Z2791,Z2791⟩,⟨Z3756,(R (R Z7826 u40 40) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z1069,(R Z5481 u106 106),Z1069,Z1069⟩,⟨Z2083,(R Z6306 u30 30),Z2083,Z2083⟩,⟨(R u63 Z3035 63),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4022 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4164 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1159 88),Z5536,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2144,Z6428,Z2144,Z2144⟩,⟨Z3094,(R (R Z7233 u82 82) u92 92),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z232 65),(R Z4596 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1392 u92 92),(R Z5689 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2347,Z6668,Z2347,Z2347⟩,⟨Z3319,(R Z7436 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4851 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1729,(R Z5800 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2550 49),Z6917,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3619,(R (R (R Z7717 u30 30) u40 40) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z753 79),Z5155,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1901,(R Z6110 u74 74),Z1901,Z1901⟩,⟨(R u127 Z2850 127),(R Z7080 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4350,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1259,Z5561,Z1259,Z1259⟩,⟨Z2212,(R (R (R Z6506 u30 30) u40 40) u104 104),Z2212,Z2212⟩,⟨(R u127 Z3165 127),(R Z7255 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4662 u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1480,Z5720,Z1480,Z1480⟩,⟨(R u46 Z2366 46),(R (R Z6752 u82 82) u92 92),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3399,(R (R Z7567 u30 30) u92 92),Z3399,Z3399⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R Z4878 u72 72),(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨Z1787,(R Z5844 u106 106),Z1787,Z1787⟩,⟨Z2664,(R Z6974 u92 92),Z2664,Z2664⟩,⟨Z3661,(R Z7756 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z811,(R Z5176 u106 106),Z811,Z811⟩,⟨Z1934,(R Z6184 u82 82),Z1934,Z1934⟩,⟨(R u49 Z2932 49),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4454,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,Z5588,Z1287,Z1287⟩,⟨Z2243,(R (R Z6576 u40 40) u104 104),Z2243,Z2243⟩,⟨(R u127 Z3250 127),(R (R Z7284 u82 82) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z364,(R Z4757 u72 72),Z364,Z364⟩,⟨(R Z1547 u86 86),Z5743,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z6836 u30 30) u116 116),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3498,(R (R (R (R Z7636 u30 30) u40 40) u92 92) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u46 Z684 46),Z5092,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1818,Z5990,Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,(R (R Z7797 u40 40) u104 104),Z3706,Z3706⟩⟩,⟨⟨(R u84 Z950 84),Z5439,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1999 u40 40),(R (R Z6222 u82 82) u116 116),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2989,(R (R (R Z7157 u40 40) u74 74) u104 104),Z2989,Z2989⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4530,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5633 u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u76 Z2277 76),(R (R Z6630 u40 40) u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 (R u62 Z3268 62) 63),(R (R Z7378 u40 40) u104 104),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4822 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1629 u30 30),(R Z5770 u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2533 113),(R (R Z6884 u74 74) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3578,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z732 15),(R Z5120 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6050,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z7043 u74 74) u82 82),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3761,Z7835,Z3761,Z3761⟩⟩,⟨⟨(R Z1074 u86 86),(R Z5491 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2107,(R (R Z6323 u40 40) u104 104),Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R (R Z7191 u30 30) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4176,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z5542,Z1167,Z1167⟩,⟨(R u46 Z2148 46),(R Z6454 u92 92),(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7238 u30 30) u82 82),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4634,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,Z5703,Z1401,Z1401⟩,⟨(R u46 Z2353 46),(R Z6713 u74 74),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3327,Z7448,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z550 79),(R Z4856 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1750,Z5811,Z1750,Z1750⟩,⟨(R u113 Z2575 113),(R Z6934 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3635,(R Z7726 u30 30),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z760 15),Z5160,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,(R Z6134 u74 74),Z1913,Z1913⟩,⟨Z2860,(R Z7101 u74 74),Z2860,Z2860⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4362,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1265,(R Z5568 u106 106),Z1265,Z1265⟩,⟨Z2219,(R (R Z6542 u40 40) u104 104),Z2219,Z2219⟩,⟨(R u62 (R u46 Z3194 46) 62),(R Z7260 u82 82),(R u62 (R u46 Z3194 46) 62),(R u62 (R u46 Z3194 46) 62)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z4680,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1491,Z5726,Z1491,Z1491⟩,⟨Z2401,(R Z6763 u82 82),Z2401,Z2401⟩,⟨Z3418,(R (R (R Z7581 u30 30) u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4885 u72 72) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1797,Z5857,Z1797,Z1797⟩,⟨(R Z2672 u20 20),(R Z6980 u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3670,Z7761,Z3670,Z3670⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5185,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u46 Z1944 46),(R (R Z6192 u30 30) u82 82),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u113 Z2947 113),(R Z7135 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4486 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1292,(R Z5601 u106 106),Z1292,Z1292⟩,⟨Z2248,Z6594,Z2248,Z2248⟩,⟨(R u127 Z3254 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4764 u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1552 u86 86) u126 126),Z5748,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2511 49),Z6846,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3528,(R (R Z7642 u30 30) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z711,Z5099,Z711,Z711⟩,⟨Z1826,(R (R Z6003 u40 40) u104 104),Z1826,Z1826⟩,⟨Z2753,(R (R Z7016 u40 40) u104 104),Z2753,Z2753⟩,⟨Z3725,(R (R Z7802 u40 40) u104 104),Z3725,Z3725⟩⟩,⟨⟨Z969,(R Z5457 u106 106),Z969,Z969⟩,⟨Z2016,(R Z6248 u92 92),Z2016,Z2016⟩,⟨(R Z3013 u126 126),(R Z7162 u74 74),(R Z3013 u126 126),(R Z3013 u126 126)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4538,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1341,Z5639,Z1341,Z1341⟩,⟨(R u76 Z2287 76),(R (R Z6636 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3272 63),Z7386,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z478,(R Z4828 u72 72),Z478,Z478⟩,⟨(R Z1655 u92 92),Z5776,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2537 113),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3587,(R Z7687 u92 92),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z741 15),Z5134,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6064,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z2808 63),(R (R Z7048 u74 74) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3765,Z7842,Z3765,Z3765⟩⟩,⟨⟨(R u22 Z1086 22),Z5506,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2130 u106 106),Z6346,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4042 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4142,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5525 u106 106),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R u46 Z2137 46),Z6410,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3085,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z194,Z4548,Z194,Z194⟩,⟨Z1366,Z5657,Z1366,Z1366⟩,⟨(R u46 Z2304 46),(R (R Z6647 u40 40) u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u127 Z3297 127),Z7422,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z484,(R Z4839 u72 72),Z484,Z484⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5783,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),(R (R Z6905 u82 82) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3596,(R Z7695 u30 30),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z746 79),Z5148,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,(R (R Z6076 u40 40) u104 104),Z1892,Z1892⟩,⟨(R u127 Z2834 127),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5547,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u46 Z2153 46),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3124,(R (R Z7247 u30 30) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z262,(R Z4652 u106 106),Z262,Z262⟩,⟨Z1447,Z5712,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6724 u40 40) u104 104),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3357,(R (R Z7469 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z600 76),(R Z4862 u72 72),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1760 u106 106),(R Z5820 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2610 49),(R Z6943 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3644,(R (R Z7741 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z768 15),Z5166,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1923,Z1923⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R (R Z7111 u40 40) u74 74) u92 92) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4410,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1274,Z5577,Z1274,Z1274⟩,⟨Z2230,Z6550,Z2230,Z2230⟩,⟨(R u63 Z3238 63),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4704,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1496,(R Z5733 u106 106),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6811 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3464,(R (R Z7598 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z656 79),(R Z4894 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1809,Z5869,Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R Z6990 u30 30),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,(R (R Z7769 u40 40) u104 104),Z3686,Z3686⟩⟩,⟨⟨Z917,Z5420,Z917,Z917⟩,⟨Z1969,(R Z6204 u82 82),Z1969,Z1969⟩,⟨(R u113 Z2958 113),(R (R Z7142 u74 74) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4516,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1303,Z5608,Z1303,Z1303⟩,⟨Z2259,(R (R Z6604 u40 40) u104 104),Z2259,Z2259⟩,⟨(R u127 Z3260 127),(R Z7341 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4813 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5757,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3553,(R Z7651 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z5108 u106 106),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨Z1834,(R Z6019 u116 116),Z1834,Z1834⟩,⟨(R u22 Z2769 22),(R Z7028 u116 116),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3745,(R (R Z7822 u40 40) u104 104),Z3745,Z3745⟩⟩,⟨⟨Z1063,Z5469,Z1063,Z1063⟩,⟨(R Z2027 u104 104),Z6292,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3018,(R (R Z7171 u74 74) u116 116),Z3018,Z3018⟩,(R Z4014 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4154,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1154 u24 24),Z5533,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u46 Z2141 46),(R (R Z6422 u40 40) u104 104),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3091,(R (R (R Z7227 u30 30) u82 82) u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z225 65),Z4576,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1388 u92 92),(R Z5673 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2343 u110 110),(R (R Z6652 u40 40) u104 104),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3316 u126 126),(R Z7432 u92 92),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4846 u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5797 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6912 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3616,(R (R (R Z7713 u30 30) u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z750 79),Z5152,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,Z6096,Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z7072 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4338,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,Z5556,Z1235,Z1235⟩,⟨Z2189,(R Z6488 u92 92),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R Z7251 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z282,(R Z4658 u106 106),Z282,Z282⟩,⟨(R Z1471 u30 30),Z5717,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u46 Z2363 46),(R Z6740 u74 74),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3394,Z7474,Z3394,Z3394⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R Z4869 u72 72) u106 106),(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨Z1765,(R Z5839 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6970,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3651,(R (R Z7752 u40 40) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5173 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1931,(R Z6172 u82 82),Z1931,Z1931⟩,⟨Z2912,(R (R (R (R Z7121 u30 30) u40 40) u74 74) u104 104),Z2912,Z2912⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4430,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1283,Z5582,Z1283,Z1283⟩,⟨Z2240,Z6568,Z2240,Z2240⟩,⟨(R u63 Z3247 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4722,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1529,Z5739,Z1529,Z1529⟩,⟨Z2454,(R Z6830 u30 30),Z2454,Z2454⟩,⟨Z3493,Z7625,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z660 79),(R Z4899 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1814,Z5970,Z1814,Z1814⟩,⟨(R u113 Z2733 113),Z6996,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3701,(R (R Z7780 u40 40) u104 104),Z3701,Z3701⟩⟩,⟨⟨(R Z941 u20 20),Z5429,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u62 Z2978 62),(R (R (R Z7153 u40 40) u74 74) u104 104),(R u62 Z2978 62),(R u62 Z2978 62)⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4524,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1311 u30 30),Z5615,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2273,Z6624,Z2273,Z2273⟩,⟨(R u63 (R u62 Z3265 62) 63),Z7368,(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4818 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1606,Z5766,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6872,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3572,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z728 15),Z5113,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,(R Z6034 u82 82),Z1848,Z1848⟩,⟨(R Z2800 u126 126),(R Z7035 u116 116),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3758,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R Z1070 u86 86),(R Z5488 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2084,Z6318,Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z7186 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4026 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4170,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1161 88),Z5538,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2145,Z6442,Z2145,Z2145⟩,⟨Z3096,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z233 65),Z4604,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1393,(R Z5690 u106 106),Z1393,Z1393⟩,⟨(R u46 Z2349 46),(R Z6702 u116 116),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3320,(R (R (R Z7437 u30 30) u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4852 u72 72) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1735,Z5803,Z1735,Z1735⟩,⟨(R u49 Z2551 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3620,(R (R Z7720 u30 30) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z754 79),Z5157,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1905,(R Z6118 u74 74),Z1905,Z1905⟩,⟨(R u127 Z2852 127),(R (R Z7095 u74 74) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4354,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1260,Z5563,Z1260,Z1260⟩,⟨Z2214,(R Z6526 u30 30),Z2214,Z2214⟩,⟨(R u127 Z3166 127),(R Z7256 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4664 u106 106),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1481,Z5721,Z1481,Z1481⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6753 u30 30) u82 82),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3412,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z618,(R Z4881 u72 72),Z618,Z618⟩,⟨Z1788,(R Z5847 u106 106),Z1788,Z1788⟩,⟨(R Z2669 u20 20),(R (R (R Z6975 u40 40) u92 92) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3663,Z7757,Z3663,Z3663⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5178,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u46 Z1941 46),(R (R Z6186 u82 82) u92 92),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u113 Z2940 113),(R Z7131 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1288,Z5595,Z1288,Z1288⟩,⟨Z2244,Z6578,Z2244,Z2244⟩,⟨(R u127 Z3251 127),(R Z7285 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4758 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5744,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6837 u30 30),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3500,(R (R Z7638 u30 30) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u46 Z689 46),Z5093,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1820,Z5994,Z1820,Z1820⟩,⟨(R u113 Z2744 113),Z7004,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,(R (R Z7798 u40 40) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u84 Z951 84),Z5441,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2001 u40 40),(R Z6226 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2995,(R Z7158 u74 74),Z2995,Z2995⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4532,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5634 u106 106),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R u76 Z2278 76),(R (R Z6631 u40 40) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3269 63),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4823 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5771 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2534 113),(R Z6886 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3579,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z735 15),Z5124,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1866 u104 104),(R Z6056 u92 92),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R Z7044 u74 74) u82 82),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3762,Z7836,Z3762,Z3762⟩⟩,⟨⟨Z1075,(R Z5492 u106 106),Z1075,Z1075⟩,⟨Z2108,Z6328,Z2108,Z2108⟩,⟨(R u127 Z3051 127),(R Z7192 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4034 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4178,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1168,Z5543,Z1168,Z1168⟩,⟨(R u46 Z2149 46),(R Z6458 u92 92),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z3120 u92 92),(R (R (R (R Z7241 u30 30) u40 40) u82 82) u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z244,Z4636,Z244,Z244⟩,⟨Z1407,Z5708,Z1407,Z1407⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6714 u82 82),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3328,(R Z7450 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z551 79),(R Z4857 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1751,Z5812,Z1751,Z1751⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6935 u30 30),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3637,(R (R Z7730 u30 30) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z761 15),Z5161,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,(R Z6136 u74 74),Z1918,Z1918⟩,⟨(R Z2880 u40 40),(R Z7105 u74 74),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4374,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1267,(R Z5569 u106 106),Z1267,Z1267⟩,⟨Z2223,(R (R Z6543 u40 40) u104 104),Z2223,Z2223⟩,⟨(R u62 (R Z3199 u30 30) 62),(R (R Z7262 u82 82) u116 116),(R u62 (R Z3199 u30 30) 62),(R u62 (R Z3199 u30 30) 62)⟩⟩,⟨⟨Z300,Z4688,Z300,Z300⟩,⟨Z1492,Z5728,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6782 u30 30),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R Z7587 u30 30),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4886 u72 72) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,Z5858,Z1798,Z1798⟩,⟨(R Z2673 u20 20),(R Z6981 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3677,Z7762,Z3677,Z3677⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5187,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1947 u40 40),(R Z6194 u82 82),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2952 113),(R Z7136 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4498,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1296,Z5602,Z1296,Z1296⟩,⟨Z2250,Z6598,Z2250,Z2250⟩,⟨(R u127 Z3256 127),(R Z7292 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4765 u72 72),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5750,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3531,(R Z7644 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R Z718 u74 74),Z5104,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1827,(R (R Z6004 u40 40) u104 104),Z1827,Z1827⟩,⟨Z2756,(R (R Z7017 u40 40) u104 104),Z2756,Z2756⟩,⟨Z3726,(R Z7815 u116 116),Z3726,Z3726⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z5460,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2019,Z6256,Z2019,Z2019⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R Z7164 u74 74) u116 116),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4540,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1343,Z5648,Z1343,Z1343⟩,⟨(R u76 Z2288 76),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3273 63),Z7390,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4831 u72 72) u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1659,Z5777,Z1659,Z1659⟩,⟨(R u113 Z2538 113),(R Z6896 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3589,(R Z7688 u30 30),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z742 79),Z5138,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6066,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u63 Z2814 63),(R (R (R Z7050 u74 74) u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3769,(R Z7846 u116 116),Z3769,Z3769⟩⟩,⟨⟨(R u22 Z1095 22),Z5510,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2131 u106 106),Z6348,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),(R Z7201 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4044 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28292 ok28292)
