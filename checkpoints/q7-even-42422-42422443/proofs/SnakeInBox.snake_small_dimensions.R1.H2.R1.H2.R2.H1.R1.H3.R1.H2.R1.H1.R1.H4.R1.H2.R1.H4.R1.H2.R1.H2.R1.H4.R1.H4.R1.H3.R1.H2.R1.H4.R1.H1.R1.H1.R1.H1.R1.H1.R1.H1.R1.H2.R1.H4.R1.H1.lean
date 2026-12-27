import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s34458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 93465736839210) (lf 57349)) (node (lf 30239724199943) (lf 837753097870065688) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595131529) (lf 963883575726948416) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248952553) (lf 122609640030288) (lf 17248952553) (lf 17248952553))) (node (node (lf 900803498022609028) (lf 89620398735384) (lf 891816087560699964) (lf 900803498022609028)) (node (lf 63225878454323) (lf 918834390011133980) (lf 63225878454323) (lf 63225878454323)) (node (lf 16309248211) (lf 8265123242996786741326) (lf 16309248211) (lf 16309248211)) (node (lf 16846315739) (lf 765686709349597192) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 109963646361658) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 8053588008) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567320846489067548) (lf 6376095764) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 17249050865) (lf 846777889042399252) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164982626875818004) (lf 8264952072126085890064) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 139100906021045) (lf 1008918478797406260) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577798375) (lf 1004418177973239864) (lf 16577798375) (lf 16577798375)) (node (lf 3440955) (lf 846767996659007526) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3260781) (lf 882803388868755506) (lf 1335435)) (node (lf 31338833174537) (lf 1008916277895102488) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314784459) (lf 138552156946556) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846315699) (lf 1099000918718709842) (lf 16846315699) (lf 16846315699))) (node (node (lf 13758603403) (lf 112161126055964) (lf 1098981670956793916) (lf 13758603403)) (node (lf 1482805) (lf 963880281889751068) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1135030259722158176) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672121417788) (lf 8560117987306438590472) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691175955) (lf 113263120769102) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023577) (lf 138552156323880) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095537184) (lf 1004411579695415334) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3375377) (lf 1098981670956531732) (lf 3375377) (lf 3375377))) (node (node (lf 778263) (lf 1135017066924834832) (lf 778263) (lf 778263)) (node (lf 11806492703664705601592) (lf 1135006070466347060) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044840) (lf 891820484734795844) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293509) (lf 1044926379995136038) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3506553) (lf 846777890384609336) (lf 4764803079)) (node (lf 837765199679471754) (lf 8043744270026546003992) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523106831) (lf 1080987069293920352) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 127558314983528) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 123156241842216) (lf 108858899660870) (lf 5301723147)) (node (lf 93091568025198314593337364) (lf 8043744272225569259548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882073) (lf 882810539452432392) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007727) (lf 891787500258377736) (lf 1007727) (lf 1007727))) (node (node (lf 48932092846101) (lf 981902377450422358) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399583387) (lf 1135030259721961512) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 909832139498405930) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 134148203970580) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627507527822) (lf 702645112806801432) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 109963645550650) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 1098986069003329604) (lf 16040943787) (lf 16040943787)) (node (lf 3260753) (lf 8560118005998136262698) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79790579942186610048679940) (lf 734172510832263184) (lf 1098979471933440056) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 112160655343644) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412305) (lf 1135024767532761174) (lf 53331750412305) (lf 53331750412305)) (node (lf 113643749955258445950943288) (lf 7231871349203642138632) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1225023081257508878) (lf 98966985769012) (lf 1099005860212703312) (lf 1225023081257508878)) (node (lf 135802102669491) (lf 109963377033256) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825607806998102042) (lf 122606686879764) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023615) (lf 801731996492808212) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 918817896531165200) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 112162266153012) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 1004413779524010034) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 801731998506172454) (lf 3457325) (lf 3457325))) (node (node (lf 15100813465) (lf 900818891721572376) (lf 15100813465) (lf 15100813465)) (node (lf 118211393167559) (lf 9298167921729048674362) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194287) (lf 1099000917913403462) (lf 16175194287) (lf 16175194287)) (node (lf 3342681) (lf 9002893906963499352106) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 90119) (lf 3162467) (lf 9003056036550084984874) (lf 90119)) (node (lf 10847144912192706764806) (lf 112160387104792) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1044945627757707400) (lf 1008923970718318656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679219) (lf 14966030416) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 963859940656201752) (lf 909830486070214716) (lf 5033517067)) (node (lf 11289920815357227327506) (lf 7600896313666168111132) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 120410953375891) (lf 8855446074954330406990) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846119099) (lf 9002776794681489833992) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944596496403) (lf 1008908582051905594) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023607) (lf 117661166649384) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 12818677780) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 1044936275599491092) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239958036) (lf 819734305072136208) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 138551150198964) (lf 8265069185507607035956) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040911015) (lf 1044957721445335096) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 882796793678037030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73733) (lf 3482023) (lf 9002902918560800620594) (lf 73733)) (node (lf 7046897705) (lf 927853683625541656) (lf 7046897705) (lf 7046897705)) (node (lf 129207314768011) (lf 1080977173689270350) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727597867061) (lf 127558314950744) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13758603397) (lf 1080953531236483100) (lf 909834884116725828) (lf 13758603397)) (node (lf 33538661834773) (lf 109961632743452) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215052822) (lf 105015709261880) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719037) (lf 7453331357280361742344) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282175639) (lf 131954818023491) (lf 12282175639) (lf 12282175639)) (node (lf 12416630964) (lf 1135020364117164072) (lf 12416630964) (lf 12416630964)) (node (lf 15101313184) (lf 122606687289382) (lf 15101313184) (lf 15101313184)) (node (lf 3522833) (lf 1098986069003108372) (lf 3522833) (lf 3522833))) (node (node (lf 1319055) (lf 1008918476381487120) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 963870381587300406) (lf 565315) (lf 565315)) (node (lf 1080992019110461640) (lf 945863686705791044) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227975) (lf 6789203553321033809962) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 846777892263657528) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 9298122867041077215256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 1135039060915486832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880279) (lf 134148204101727) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 810743601377476654) (lf 111057922883658) (lf 9731956871)) (node (lf 134702859493557) (lf 1008901980485435432) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549304248486510616) (lf 1004413776705437704) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 115457138689183988937637950) (lf 1044909887320621064) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210760) (lf 1135024762163740739) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 918833291707449390) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 105014769680426) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 6567806593440074252326) (lf 3178789) (lf 3178789))) (node (node (lf 4362346525) (lf 83567179005976) (lf 4362346525) (lf 4362346525)) (node (lf 15369576645) (lf 1008908577555349562) (lf 15369576645) (lf 15369576645)) (node (lf 1126030764498567338) (lf 122608834707526) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195219) (lf 7453331375972059414570) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9740061028098951421958) (lf 819744752043212816) (lf 1044936275599753272) (lf 9740061028098951421958)) (node (lf 131403384971407) (lf 1080949679992406044) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256791076880) (lf 1135026966556016730) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 113643749955257345633878072) (lf 747672310840082440) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9731956873) (lf 98964100112436) (lf 127550597431384) (lf 9731956873)) (node (lf 100617327796375) (lf 100063611633704) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868874) (lf 105015708942356) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445859000902036996286) (lf 1098969576328445972) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 9297843639466133225488) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 98964100087860) (lf 8389107771) (lf 8389107771)) (node (lf 827461) (lf 122607492628530) (lf 827461) (lf 827461)) (node (lf 3195187) (lf 7305739406784581795878) (lf 3195187) (lf 3195187))) (node (node (lf 1400995) (lf 8043591147639215128600) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 119860189937728) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911023) (lf 111057050468426) (lf 16040911023) (lf 16040911023)) (node (lf 3490139) (lf 8560181056392919564330) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 828760193877082162) (lf 1106053)) (node (lf 819750800901554310) (lf 1008889885857677336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081278475) (lf 131949449314368) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 7248535632) (lf 7718199347) (lf 7718199347))) (node (node (lf 1663115) (lf 89620399194136) (lf 1044938474622943292) (lf 1663115)) (node (lf 102816485367955) (lf 109961632284700) (lf 102816485367955) (lf 102816485367955)) (node (lf 1720516) (lf 981902374564741206) (lf 1720516) (lf 1720516)) (node (lf 70926889558125) (lf 9002812823478508863496) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182728842672787832836) (lf 113260637044800) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953542185) (lf 13422755880) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827031) (lf 134148203995156) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 891816085010481172) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 1008885487811166224) (lf 270363) (lf 270363)) (node (lf 532543) (lf 8265105214304626065460) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 1004410481660166204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 909818391442309158) (lf 3473729) (lf 3473729)))) (node (node (node (lf 565253) (lf 3228021) (lf 1098976173398556722) (lf 565253)) (node (lf 1400875) (lf 1080976070956417048) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 1008923977697722454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724936101522781798452) (lf 134148203995224) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112160656195722) (lf 100066497314856) (lf 1098986069003206724) (lf 112160656195722)) (node (lf 4094107701) (lf 981896879422521372) (lf 4094107701) (lf 4094107701)) (node (lf 135804116066455) (lf 105012487421960) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754468946108) (lf 846751502910849032) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12282159239) (lf 131955086876784) (lf 12282159239) (lf 12282159239)) (node (lf 12416614552) (lf 117655797940264) (lf 12416614552) (lf 12416614552)) (node (lf 876647) (lf 105014501408806) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 1098989367538040852) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 963849493148254224) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 981894682144096310) (lf 1614019) (lf 1614019)) (node (lf 131957033582792) (lf 107758515617860) (lf 131957033582792) (lf 131957033582792)) (node (lf 3195211) (lf 8560090984400371990570) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 882806689282687032) (lf 11208351879)) (node (lf 892989) (lf 8855446045267516456984) (lf 892989) (lf 892989)) (node (lf 113813078204559) (lf 1008919579919646798) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577650871) (lf 846751500763037704) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 112161864310830) (lf 6174736464) (lf 13892706443)) (node (lf 134153036562613) (lf 112162266054696) (lf 134153036562613) (lf 134153036562613)) (node (lf 67626206978131) (lf 122604674023432) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105567) (lf 74772965425160) (lf 2105567) (lf 2105567))) (node (node (lf 87971199107208) (lf 123156242038880) (lf 87971199107208) (lf 87971199107208)) (node (lf 9224227824150620029098) (lf 1080973873409556526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 93465736896554) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 7305676356389798494246) (lf 3309861) (lf 3309861))) (node (node (lf 6509830169) (lf 963853888912687128) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311429) (lf 927851486883987514) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584211023) (lf 122608834805830) (lf 7584211023) (lf 7584211023)) (node (lf 3359063) (lf 8560136020396645777450) (lf 3359063) (lf 3359063)))) (node (node (node (lf 84122371432581) (lf 112161125957648) (lf 101162318266424) (lf 84122371432581)) (node (lf 1966254) (lf 6862999529118679597084) (lf 1966254) (lf 1966254)) (node (lf 1728595) (lf 131955086524528) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 6567806576947399835656) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715081) (lf 112162401181750) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 102262634922024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 107758515421204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 93463857414164) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 79169132494864) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311925) (lf 981894682009878580) (lf 68723839311925) (lf 68723839311925)) (node (lf 134155989721284) (lf 1098983324385181746) (lf 134155989721284) (lf 134155989721284)) (node (lf 3424565) (lf 8560118003799113007142) (lf 3424565) (lf 3424565))) (node (node (lf 827433) (lf 819738699360550936) (lf 827433) (lf 827433)) (node (lf 8486466157489772093634) (lf 138551887888448) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129856913489) (lf 1044946171204460618) (lf 62129856913489) (lf 62129856913489)) (node (lf 3244381) (lf 8560199070791429079082) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 846774592386596914) (lf 1138823)) (node (lf 8486322024707295297670) (lf 112163609051160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 119860459274330) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 122609640112210) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 783715955829489692) (lf 103361341489212) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 1080949679992602652) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1999044) (lf 1080981566367072342) (lf 1999044) (lf 1999044)) (node (lf 68727329235005) (lf 7453313342881852227592) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182836931263069331460) (lf 131952334995520) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279119913) (lf 119860458373160) (lf 66524279119913) (lf 66524279119913)) (node (lf 70925010313305) (lf 1004400584578973734) (lf 70925010313305) (lf 70925010313305)) (node (lf 3227913) (lf 103359999082516) (lf 3227913) (lf 3227913))) (node (node (lf 221207) (lf 981894679593959440) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 8855446060660679245876) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 122608163684412) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178821) (lf 1098969576328790054) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1044932977064902706) (lf 1105927)) (node (lf 7181131819) (lf 8043708241229526974488) (lf 7181131819) (lf 7181131819)) (node (lf 1695823) (lf 1008926176720978010) (lf 1695823) (lf 1695823)) (node (lf 16980549861) (lf 7248535644) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973579) (lf 13691543592) (lf 1098986069003436100) (lf 1140973579)) (node (lf 4094074901) (lf 1135019266753396764) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568553853078) (lf 1004400582565707784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056887) (lf 882780299124572168) (lf 1056887) (lf 1056887))) (node (node (lf 1253401) (lf 1008919577168183374) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 119854821228584) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13060808272824844976194) (lf 860285396771553322) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3424537) (lf 6174736404) (lf 3424537) (lf 3424537))) (node (node (lf 1564823) (lf 918820096091324440) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 112162400829494) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 107764958199876) (lf 7315742795) (lf 7315742795)) (node (lf 3490127) (lf 7305739408983605051434) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 909828287046959160) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 1134990677303558168) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 981902380201885782) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306077753) (lf 1098953083653881864) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7600842263877932630150) (lf 1080959579020197934) (lf 127550328897616) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 1080962874132037672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 105012488142856) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056415) (lf 74774039199752) (lf 2056415) (lf 2056415))) (node (node (lf 101165808427144) (lf 684626310882066448) (lf 101165808427144) (lf 101165808427144)) (node (lf 1548349) (lf 819754092523339828) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 1004403883919212594) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 765703202292449318) (lf 3309863) (lf 3309863))) (node (node (lf 10805813401) (lf 83570937102360) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504854511682) (lf 1008918479200059450) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110620845065368920025317422) (lf 108864469827654) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3178841) (lf 882798990822244394) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7379382255801213173892) (lf 1134996725959720976) (lf 882808888305942588) (lf 7379382255801213173892)) (node (lf 1966224) (lf 8043591149838238384156) (lf 1966224) (lf 1966224)) (node (lf 12470512453668770955282) (lf 8265105228598277226574) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599027) (lf 7305676339897124077576) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422740499) (lf 1008906383028650038) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 117653516058664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 6375997460) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 846774590507466772) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237069845) (lf 79172890591248) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107765) (lf 1135017069340753972) (lf 8389107765) (lf 8389107765)) (node (lf 7047274567) (lf 1004411580903374904) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 846767994779959334) (lf 3506487) (lf 3506487))) (node (node (lf 30239724216359) (lf 8043600154838469885976) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 123158993305664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242088) (lf 122609103372362) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3318163) (lf 93464663031850) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 1044928579018391594) (lf 90117)) (node (lf 10846928735012546469894) (lf 918836588765986840) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 127556839325892) (lf 981897974504865856) (lf 127556839325892) (lf 127556839325892)) (node (lf 140753663541480) (lf 6376063056) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1138699) (lf 109962102767640) (lf 909830484191166524) (lf 1138699)) (node (lf 11289668611578937106450) (lf 837755296893321244) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 14698569875) (lf 8855419053356566134862) (lf 14698569875) (lf 14698569875)) (node (lf 16846315707) (lf 765686709618032648) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 112162669617210) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 138546787123240) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 14966030356) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 909828284765110292) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280084) (lf 810727105817378832) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 1080976072835465268) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 105015709204536) (lf 15638257863) (lf 15638257863)) (node (lf 3473723) (lf 9002857875967457067046) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3211631) (lf 9002893911361545863218) (lf 1335443)) (node (lf 57728185999399) (lf 1080973871933161496) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410282221707) (lf 963883583377424462) (lf 120410282221707) (lf 120410282221707)) (node (lf 16309182643) (lf 6376095832) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279621) (lf 927831143905607708) (lf 1044938474891575356) (lf 10537279621)) (node (lf 3825639475) (lf 981894680399265820) (lf 3825639475) (lf 3825639475)) (node (lf 103367511432038939215151174) (lf 14965792788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852565098911132447113276) (lf 828737105475076104) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838921751) (lf 119860190535770) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 981897974504865832) (lf 66524279021593) (lf 66524279021593)) (node (lf 106390194929471084095471648) (lf 1004413778718703654) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3440913) (lf 107757508788244) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614215221262) (lf 927853683088670736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 109963377115190) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860028456) (lf 1004411581708681284) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342661) (lf 91266713616422) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 3539321) (lf 846777890921480248) (lf 2617368583)) (node (lf 1053944579064422562) (lf 8265105198911463276568) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028197556295) (lf 123158725066848) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147479) (lf 1099005860212703327) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 131952334995496) (lf 1044943972449714246) (lf 5301723143)) (node (lf 103916265447603) (lf 9298167905236374257692) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769369) (lf 882780300131205128) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007711) (lf 8560199052099731406856) (lf 1007711) (lf 1007711))) (node (node (lf 48932092846089) (lf 981902379597906006) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001394393259) (lf 131949449314344) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 1004413778987139114) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 127550597431316) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 9297861658262689251352) (lf 1318945) (lf 1318945)) (node (lf 1459221259480481796) (lf 112162668806202) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 1099000917779185732) (lf 16846250187) (lf 16846250187)) (node (lf 3293521) (lf 828755797172748330) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9739988966106397196292) (lf 89619861667856) (lf 945857082723811384) (lf 9739988966106397196292)) (node (lf 11745419407) (lf 927827290380107804) (lf 11745419407) (lf 11745419407)) (node (lf 62127843434513) (lf 1008926176989413466) (lf 62127843434513) (lf 62127843434513)) (node (lf 113643749955258445950812216) (lf 7305658325498614562824) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10035389081661512728584) (lf 927840490224205876) (lf 134148204101712) (lf 10035389081661512728584)) (node (lf 101717107859607) (lf 112162400288808) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 105014769303572) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 846767993437601812) (lf 1958111) (lf 1958111))) (node (node (lf 10537361555) (lf 7895891089861657165840) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504349) (lf 927840484519837748) (lf 33539064504349) (lf 33539064504349)) (node (lf 893029) (lf 122607492530226) (lf 893029) (lf 893029)) (node (lf 3359023) (lf 801732000385220646) (lf 3359023) (lf 3359023))) (node (node (lf 15100813457) (lf 918833290231054360) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 13691846720) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943823) (lf 111057050402890) (lf 16040943823) (lf 16040943823)) (node (lf 3359067) (lf 7453376411968333201450) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155655) (lf 3195235) (lf 6936804531906789441586) (lf 155655)) (node (lf 100617059360903) (lf 927825091357048856) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556839325832) (lf 117655797940288) (lf 127556839325832) (lf 127556839325832)) (node (lf 7986896947) (lf 127550328922192) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171595) (lf 963877532842246168) (lf 945859281344397372) (lf 1171595)) (node (lf 102816619602099) (lf 8264979100320919928860) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 1008919574282502222) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298289549712696230074) (lf 6936777487219280986120) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29139004465171) (lf 1080966176089964602) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772715033) (lf 119860189937704) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 7248535572) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 101162317971476) (lf 3187075) (lf 3187075))) (node (node (lf 12684861595) (lf 900822189719633936) (lf 12684861595) (lf 12684861595)) (node (lf 138551150198940) (lf 927840487338524724) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 1098983324787834936) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 8560181054193896308774) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 9002920932959310135346) (lf 4630585349)) (node (lf 7046766601) (lf 963882480644571160) (lf 7046766601) (lf 7046766601)) (node (lf 8634058124478226456770) (lf 113263120416846) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724936103172250681444) (lf 12818677848) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771571773572) (lf 89620667629596) (lf 107758045757508) (lf 85771571773572)) (node (lf 3557187605) (lf 1135017067730141212) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038389123694614) (lf 107764958093380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140754468946164) (lf 846751502105542664) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429659287) (lf 113263389204558) (lf 14429659287) (lf 14429659287)) (node (lf 101717040857240) (lf 981902372551442472) (lf 101717040857240) (lf 101717040857240)) (node (lf 140752589668512) (lf 122606687322150) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178773) (lf 1044943972181000212) (lf 3178773) (lf 3178773))) (node (node (lf 1564833) (lf 1080976070419546128) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 1008906378532094006) (lf 581699) (lf 581699)) (node (lf 131957033582820) (lf 1004418178778546244) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260743) (lf 6936777505910978658346) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 9002857885863061717048) (lf 10134560903)) (node (lf 499755) (lf 8265123213309972791320) (lf 499755) (lf 499755)) (node (lf 100949364644900102929432590) (lf 138551887888504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880247) (lf 134155384815724) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 837765199141748782) (lf 1044946171472969802) (lf 11745239183)) (node (lf 103366442524850) (lf 819754091852234792) (lf 103366442524850) (lf 103366442524850)) (node (lf 1549304248956297240) (lf 105012487913480) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2105595) (lf 74774039101448) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462601) (lf 1008926174237950042) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109979) (lf 810743598491795502) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 122606955757610) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 6789167522324991524902) (lf 3195173) (lf 3195173))) (node (node (lf 6509830173) (lf 109961363652632) (lf 6509830173) (lf 6509830173)) (node (lf 13490495621) (lf 1080966172667019322) (lf 13490495621) (lf 13490495621)) (node (lf 8389533805) (lf 1004418178912763974) (lf 8389533805) (lf 8389533805)) (node (lf 3227987) (lf 846770193803214890) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740061028098951421956) (lf 837759150552727568) (lf 101162318233656) (lf 9740061028098951421956)) (node (lf 8781505959233624260750) (lf 85769960357916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271052884099088) (lf 1080987069562355808) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2056315) (lf 747672311108517896) (lf 2056315) (lf 2056315))) (node (node (lf 10805715081) (lf 107214464286772) (lf 1099005860212736104) (lf 10805715081)) (node (lf 135801968418983) (lf 1135007169977434152) (lf 135801968418983) (lf 135801968418983)) (node (lf 999919527894007962) (lf 122607894986772) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105473) (lf 828755793682972692) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 900805697044971536) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 112163609280564) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 1044957721042681906) (lf 16443580645) (lf 16443580645)) (node (lf 3309875) (lf 828753596270444582) (lf 3309875) (lf 3309875))) (node (node (lf 1466531) (lf 8264952076524132401176) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 123158724870208) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 122609103208522) (lf 16040714415) (lf 16040714415)) (node (lf 3539291) (lf 891806191956049962) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 828760195219259442) (lf 1138821)) (node (lf 1035927981531652258) (lf 1080947480969347096) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328519692063694914) (lf 138546787582016) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577896691) (lf 14966161488) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 107212585238552) (lf 103361341423676) (lf 11476787339)) (node (lf 133603213615283) (lf 112160655540252) (lf 133603213615283) (lf 133603213615283)) (node (lf 1999058) (lf 9298140915524447191126) (lf 1999058) (lf 1999058)) (node (lf 70926889492573) (lf 6936804508817045258248) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10182836931263069331474) (lf 117658683621440) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953542169) (lf 138551887888424) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827023) (lf 134155384815636) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 909830483788398612) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 79172890787856) (lf 270359) (lf 270359)) (node (lf 516155) (lf 963869284357554228) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 1004411581171810364) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 91265371340838) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122437) (lf 3277173) (lf 945853784188928050) (lf 1122437)) (node (lf 3959808043) (lf 112160387563544) (lf 3959808043) (lf 3959808043)) (node (lf 8634058124478159274122) (lf 1080981571735781462) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250566708) (lf 134155384815704) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 112160656146564) (lf 102265520603176) (lf 107759388000324) (lf 112160656146564)) (node (lf 3825639445) (lf 1008918477186793500) (lf 3825639445) (lf 3825639445)) (node (lf 1108007568553951430) (lf 122604673466376) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105000128700) (lf 8560136001704948105224) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 14429642887) (lf 13691543672) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 1135024762163740712) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 122606687453222) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 127550328799252) (lf 3293461) (lf 3293461))) (node (node (lf 1564827) (lf 1008885489422041104) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 109963377573942) (lf 1630403) (lf 1630403)) (node (lf 131957033566408) (lf 122608700588100) (lf 131957033566408) (lf 131957033566408)) (node (lf 3244363) (lf 9002812842170206535722) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 8560181064089500958776) (lf 13355835527)) (node (lf 164933992415274) (lf 1008889887468552216) (lf 164933992415274) (lf 164933992415274)) (node (lf 131405532717199) (lf 1080977173957705806) (lf 131405532717199) (lf 131405532717199)) (node (lf 1112522164304265398) (lf 74772159561736) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745222791) (lf 927837191689322542) (lf 127550328864848) (lf 11745222791)) (node (lf 1499191) (lf 927840484519739432) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 122604674056200) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105535) (lf 1044909887320686600) (lf 2105535) (lf 2105535))) (node (node (lf 101165808427158) (lf 1135030262339436640) (lf 101165808427158) (lf 101165808427158)) (node (lf 9224227824150620029082) (lf 1135017068938100782) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 122606955888682) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 7453250308979743342630) (lf 3326245) (lf 3326245))) (node (node (lf 4362346513) (lf 981868287690604568) (lf 4362346513) (lf 4362346513)) (node (lf 8412634141899923931268) (lf 1008916280176803898) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584210991) (lf 1044943972181205062) (lf 7584210991) (lf 7584210991)) (node (lf 3424599) (lf 846770195682263082) (lf 3424599) (lf 3424599)))) (node (node (node (lf 110511187370117) (lf 963859940119330832) (lf 1044936275868319800) (lf 110511187370117)) (node (lf 16107552912) (lf 810733699129049116) (lf 16107552912) (lf 16107552912)) (node (lf 12470512453668972421186) (lf 1135039061183922288) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615675) (lf 6789167505832317108232) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 927841589735833654) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 13422297128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 122608700391444) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 1044928579017981972) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 109960826781712) (lf 14698373275) (lf 14698373275)) (node (lf 4362575901) (lf 1008916279774150708) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 1099000916571226162) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 828753598149492774) (lf 3359031) (lf 3359031))) (node (node (lf 827445) (lf 918834389742698520) (lf 827445) (lf 827445)) (node (lf 7896134315035445444742) (lf 113263388508224) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 70926084186217) (lf 1044957722653294666) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277149) (lf 909820590465564714) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 8560136024794692288562) (lf 1204359)) (node (lf 3825541159) (lf 927851484602286104) (lf 3825541159) (lf 3825541159)) (node (lf 120410416455883) (lf 123158994157664) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 1044950569250971730) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 819744752848519196) (lf 1098981670956761148) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 1134992876326354972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 8855446081551400173658) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 828737103596027912) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 10939727936) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 123158993305640) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555800609) (lf 1004403883113906214) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260681) (lf 103360267517972) (lf 3260681) (lf 3260681))) (node (node (lf 221199) (lf 1008916277358231568) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 1008905280631341108) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820840) (lf 105015977672764) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195205) (lf 91265639841830) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1044932977333436466) (lf 1006706695)) (node (lf 102816082649227) (lf 8265069170114444247064) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523139655) (lf 1080983770759037018) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549813) (lf 14966161500) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973575) (lf 113260637044776) (lf 909835983628353606) (lf 1140973575)) (node (lf 7852236853) (lf 7896134290838605381660) (lf 7852236853) (lf 7852236853)) (node (lf 9076798001593970114710) (lf 860288693024784392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 8560172030501967134728) (lf 1056879) (lf 1056879))) (node (node (lf 18143619751945) (lf 1008919579315667022) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648939) (lf 1135026961187029032) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 7248478228) (lf 3490073) (lf 3490073))) (node (node (lf 1826967) (lf 7895909108658213191704) (lf 1826967) (lf 1826967)) (node (lf 178127595151426) (lf 927841586850152502) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742763) (lf 107759388057668) (lf 7315742763) (lf 7315742763)) (node (lf 3178833) (lf 828755795293700138) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7305658333200028598407) (lf 100066497421366) (lf 101160975990840) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 810733698323644444) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 1008923977966157910) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528305946681) (lf 6272640657369000624136) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1187857) (lf 95668451344430) (lf 7248511056) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 98964099989544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 74774039224328) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056383) (lf 1044909887589253128) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 6641512492847125954576) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 819754096281436212) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 882810542271004722) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 8560054953404329705510) (lf 3424553) (lf 3424553))) (node (node (lf 10805813393) (lf 1134990677302902808) (lf 10805813393) (lf 10805813393)) (node (lf 12027664488512300269574) (lf 1135019268766662714) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 108858899685446) (lf 16175194347) (lf 16175194347)) (node (lf 3211609) (lf 882798991359115306) (lf 3211609) (lf 3211609)))) (node (node (node (lf 900799099506311300) (lf 734172511369134104) (lf 891816085681651772) (lf 900799099506311300)) (node (lf 1466419) (lf 8264952078723155656732) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 8855401038958056620110) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 7453250292487068925960) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 100066497855542) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 119852807749672) (lf 1515577) (lf 1515577)) (node (lf 1567320846489067610) (lf 14965932052) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8657969249) (lf 97861903990804) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129505521685) (lf 810727102059282448) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570810909) (lf 927853685504589876) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274535) (lf 1004413779926663224) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 846767995316830246) (lf 3522871) (lf 3522871))) (node (node (lf 56628003282983) (lf 8264961083723387158552) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147973) (lf 131955086458944) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161132323242064) (lf 1098989367538212938) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3375457) (lf 1044928579018293290) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 93465736871978) (lf 155653)) (node (lf 10847144912193109426215) (lf 837753101628162072) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 110514207752328) (lf 113257751363648) (lf 110514207752328) (lf 110514207752328)) (node (lf 1990771) (lf 14965997648) (lf 1990771) (lf 1990771))) (node (node (lf 2885804043) (lf 112161126023192) (lf 7748542341442337062972) (lf 2885804043)) (node (lf 11289920813158069854226) (lf 900822190524940316) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16309182611) (lf 981897976518230094) (lf 16309182611) (lf 16309182611)) (node (lf 16846250203) (lf 8560054936911655288840) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 927843788759089210) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 13691846696) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 127550328922132) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 101160438923284) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478164998020239958042) (lf 9297969740255699828752) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100905971869) (lf 112162266611764) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638257831) (lf 122607895248952) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 882796791798988838) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 8560181060790966075442) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 109961364307992) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 981897981886939214) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 14966030424) (lf 2007157) (lf 2007157))) (node (node (lf 13758505093) (lf 981874339434151964) (lf 9003056046445689634876) (lf 13758505093)) (node (lf 31339638579221) (lf 1008916278163537948) (lf 31339638579221) (lf 31339638579221)) (node (lf 103366625961301253300994070) (lf 122606687084582) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792886373586534460) (lf 7231970428395444469768) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893331) (lf 123158725419104) (lf 10268893331) (lf 10268893331)) (node (lf 101717107974297) (lf 1008919572671741992) (lf 101717107974297) (lf 101717107974297)) (node (lf 106390194929471083827036192) (lf 122606687223846) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3457297) (lf 107758045659156) (lf 3457297) (lf 3457297))) (node (node (lf 1319067) (lf 963882480107700240) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 112162400370742) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 132506789404873) (lf 909834883244310596) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162439) (lf 1044926380263669798) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 846777891189915704) (lf 4764917767)) (node (lf 1053937981793255562) (lf 8855401009271242670104) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 43435743043599) (lf 1135030264822464608) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147447) (lf 1099005867393450088) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 10939727912) (lf 1044946171204337738) (lf 5301985295)) (node (lf 134702591025331) (lf 109962840096808) (lf 134702591025331) (lf 134702591025331)) (node (lf 1549304248956297302) (lf 1004410478170505224) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 974943) (lf 909801898767892488) (lf 974943) (lf 974943))) (node (node (lf 84626873552489231146975240) (lf 1008923975214694486) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393243) (lf 1135039055815114792) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925351) (lf 105014769614890) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1099005860212703252) (lf 3490079) (lf 3490079))) (node (node (lf 2214830105) (lf 810731499300388888) (lf 2214830105) (lf 2214830105)) (node (lf 13758963909) (lf 927843783054721082) (lf 13758963909) (lf 13758963909)) (node (lf 16846250155) (lf 1004413780866187334) (lf 16846250155) (lf 16846250155)) (node (lf 3342673) (lf 7231970447087142141994) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740061023700435124228) (lf 783715955024183312) (lf 945857084065988664) (lf 9740061023700435124228)) (node (lf 16040452263) (lf 981870486713860124) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192721) (lf 1080983771027472474) (lf 62128917192721) (lf 62128917192721)) (node (lf 113643491687329514818043960) (lf 7453232278088559411208) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1225023081257508872) (lf 1008905283517022260) (lf 127550328897624) (lf 1225023081257508872)) (node (lf 135802102669479) (lf 1008906378532012072) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 122606955347988) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 91264834125844) (lf 1958079) (lf 1958079))) (node (node (lf 10537361547) (lf 8264825971336519286800) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860085) (lf 1008905279020466228) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 1004418177570586674) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 9002812839971183280166) (lf 3408175) (lf 3408175))) (node (node (lf 1008894837687255184) (lf 7600869289869380583448) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 113812943986823) (lf 113263120072768) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943791) (lf 122609103142986) (lf 16040943791) (lf 16040943791)) (node (lf 3391835) (lf 891806190077001770) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3309923) (lf 7453313365971596410930) (lf 548883)) (node (lf 127005875364007) (lf 963853888912883736) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839309448) (lf 123153356161088) (lf 127556839309448) (lf 127556839309448)) (node (lf 8255332435) (lf 127558314950736) (lf 8255332435) (lf 8255332435))) (node (node (lf 1269899) (lf 981874339165716504) (lf 103359999246396) (lf 1269899)) (node (lf 100617462112403) (lf 8855274910680699322396) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443400389) (lf 8265123247394833252438) (lf 16443400389) (lf 16443400389)) (node (lf 2072701) (lf 801715505831755784) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 1135009371618508858) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136297) (lf 123158724870184) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 14966161428) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 1098979471933243412) (lf 3219847) (lf 3219847))) (node (node (lf 12684894365) (lf 109960826978320) (lf 12684894365) (lf 12684894365)) (node (lf 138551150149788) (lf 9298086853637220974644) (lf 138551150149788) (lf 138551150149788)) (node (lf 16577781927) (lf 1099000916973879352) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 891803992932794406) (lf 3408193) (lf 3408193)))) (node (node (node (lf 172037) (lf 3178869) (lf 1044932977064804402) (lf 172037)) (node (lf 57728185999369) (lf 981896879154085912) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043708269824413548682) (lf 1135020369217814606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724936103172250681396) (lf 7248535640) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 918820095555354756) (lf 1134996726765027356) (lf 1044942872669454404) (lf 918820095555354756)) (node (lf 7852171315) (lf 927853683893977116) (lf 7852171315) (lf 7852171315)) (node (lf 135804116164807) (lf 122609103093823) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975676) (lf 7748479262460251439112) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282159251) (lf 117661435715670) (lf 12282159251) (lf 12282159251)) (node (lf 101717040857240) (lf 1008923970718318632) (lf 101717040857240) (lf 101717040857240)) (node (lf 843877) (lf 1044926379995160614) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 108858899480596) (lf 3195157) (lf 3195157))) (node (node (lf 1826977) (lf 112159850692624) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 100063611715638) (lf 614467) (lf 614467)) (node (lf 1080992019110461640) (lf 107758515585092) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342663) (lf 7231925411090868355114) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 7453367412465659838520) (lf 11208302727)) (node (lf 892971) (lf 981868289704280088) (lf 892971) (lf 892971)) (node (lf 100949364644899552838074382) (lf 963883583645859918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781975) (lf 765686706262409224) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 95668450885678) (lf 1044950569250865232) (lf 13892722831)) (node (lf 134152768102578) (lf 98960341893160) (lf 134152768102578) (lf 134152768102578)) (node (lf 1794139) (lf 74773166686216) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 1098953083654373384) (lf 2105591) (lf 2105591))) (node (node (lf 101715631349897) (lf 1008926176385433690) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260044443) (lf 112163609231406) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 1044928579018416170) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 6936741474914936373286) (lf 3227941) (lf 3227941))) (node (node (lf 2214797329) (lf 112160386908184) (lf 2214797329) (lf 2214797329)) (node (lf 15369609413) (lf 102262634971194) (lf 15369609413) (lf 15369609413)) (node (lf 13429788193594314408036) (lf 108858027212870) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277139) (lf 846770194340085802) (lf 3277139) (lf 3277139)))) (node (node (node (lf 84122371432583) (lf 89619861864464) (lf 1098979471933505592) (lf 84122371432583)) (node (lf 16174669969) (lf 1134992876326158364) (lf 16174669969) (lf 16174669969)) (node (lf 12396716473473078771728) (lf 123158993502304) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389615731) (lf 8560036922513145774088) (lf 8389615731) (lf 8389615731))) (node (node (lf 1187977) (lf 837769597188259894) (lf 1187977) (lf 1187977)) (node (lf 135801968418967) (lf 109963645501480) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126021967331868826) (lf 122608163454996) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658067577) (lf 846770192460890132) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 918820095554453520) (lf 14698111123) (lf 14698111123)) (node (lf 4362575925) (lf 927851486481334324) (lf 4362575925) (lf 4362575925)) (node (lf 15638241477) (lf 105015306715186) (lf 15638241477) (lf 15638241477)) (node (lf 3326259) (lf 828753596807315494) (lf 3326259) (lf 3326259))) (node (node (lf 434217) (lf 810731503863889944) (lf 434217) (lf 434217)) (node (lf 118211393151111) (lf 131954818023488) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974385) (lf 111057050501194) (lf 1974385) (lf 1974385)) (node (lf 3178845) (lf 909820588586516522) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 9002839868166017318962) (lf 1204357)) (node (lf 1035923583015338118) (lf 83570937298968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328513094792527882) (lf 113263389507662) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 134148203995216) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 1134996726496591896) (lf 1098981670956695612) (lf 13624270987)) (node (lf 102816619585683) (lf 927827290380304412) (lf 102816619585683) (lf 102816619585683)) (node (lf 16376283332) (lf 8855446079352376918102) (lf 16376283332) (lf 16376283332)) (node (lf 68727329366109) (lf 7231952413996934955016) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182836929063844724740) (lf 119857706909760) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023605) (lf 113263388508200) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843297) (lf 860280998456541222) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 103359462211604) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 112163608985616) (lf 270351) (lf 270351)) (node (lf 516151) (lf 8265123228703135580212) (lf 516151) (lf 516151)) (node (lf 62129454243881) (lf 122608163618876) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522881) (lf 1044926379995037734) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 97862709608498) (lf 13221568645)) (node (lf 3154468875) (lf 1135019266484961304) (lf 3154468875) (lf 3154468875)) (node (lf 13758980293) (lf 117661166927958) (lf 13758980293) (lf 13758980293)) (node (lf 16980549875) (lf 127550328922204) (lf 16980549875) (lf 16980549875))) (node (node (lf 112160656195716) (lf 10939269160) (lf 107759388033092) (lf 112160656195716)) (node (lf 7852204085) (lf 1080976071224852508) (lf 7852204085) (lf 7852204085)) (node (lf 999917328870719638) (lf 1004393985495842824) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754468896956) (lf 846751503984590856) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14429905047) (lf 138552156643452) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 1008926169741606952) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843843) (lf 1098969576328912934) (lf 843843) (lf 843843)) (node (lf 3326229) (lf 7248412692) (lf 3326229) (lf 3326229))) (node (node (lf 1826971) (lf 702645109048705048) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 1135017069474971702) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1044942872669577284) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 6936804527508742930474) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 891813888537444408) (lf 11208417415)) (node (lf 1433647) (lf 9298167903037351002136) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 113263388852302) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528440295513) (lf 1044909887320129544) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892706439) (lf 981880387217866798) (lf 7248478288) (lf 13892706439)) (node (lf 31339772796967) (lf 963869282075574312) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 1044909887320743944) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056439) (lf 74774039166984) (lf 2056439) (lf 2056439))) (node (node (lf 101165338640520) (lf 1135030259721961539) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227824150619963546) (lf 981896880630480942) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1098983323848310826) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 765703201487142950) (lf 3162407) (lf 3162407))) (node (node (lf 6509830161) (lf 1008889885857480728) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 1080973874214862906) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 1044957722384859206) (lf 7449960527) (lf 7449960527)) (node (lf 3490135) (lf 7305793452179133595690) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110511187435657) (lf 1008895936393117712) (lf 882808886426894396) (lf 110511187435657)) (node (lf 16107552912) (lf 900818891990007836) (lf 16107552912) (lf 16107552912)) (node (lf 12470404365078690807826) (lf 138552156323960) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332443) (lf 6936741458422261956616) (lf 8255332443) (lf 8255332443))) (node (node (lf 3422724115) (lf 963870386754863158) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 13690732584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 122608834625556) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 93465736462356) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 112159850037264) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389140541) (lf 1080973873812209716) (lf 8389140541) (lf 8389140541)) (node (lf 7449944167) (lf 882810542673657912) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 7231970444888118886438) (lf 3408183) (lf 3408183))) (node (node (lf 1315106070263562244) (lf 7600878297068635340824) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8486430125394151096454) (lf 117661435084864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722695761) (lf 111063493083210) (lf 62129722695761) (lf 62129722695761)) (node (lf 3293533) (lf 945849385739747370) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 846774593728774194) (lf 1335431)) (node (lf 2751782921) (lf 963880281621315608) (lf 2751782921) (lf 2751782921)) (node (lf 129206509478091) (lf 131955087179888) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880243) (lf 1044957723190165586) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537279627) (lf 837759151358033948) (lf 1044938474623041596) (lf 10537279627)) (node (lf 8929061900174174208146) (lf 112163609083932) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587207) (lf 1008926171352268890) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419772) (lf 828737104132898824) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691192343) (lf 138549404860480) (lf 3691192343) (lf 3691192343)) (node (lf 35737953443865) (lf 131955086458920) (lf 35737953443865) (lf 35737953443865)) (node (lf 70925010313297) (lf 1004406082137194534) (lf 70925010313297) (lf 70925010313297)) (node (lf 3293449) (lf 1044938474622779412) (lf 3293449) (lf 3293449))) (node (node (lf 778267) (lf 1080973871396290576) (lf 778267) (lf 778267)) (node (lf 1564847) (lf 9298167918430513791028) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 122608163717180) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227973) (lf 1044926379995103270) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 3424633) (lf 9003056040948131495986) (lf 1543577607)) (node (lf 129205167055019) (lf 927825094175735832) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523139599) (lf 119860190183514) (lf 44535523139599) (lf 44535523139599)) (node (lf 16443547829) (lf 134155384815708) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154255887) (lf 117658683621416) (lf 108858899562566) (lf 3154255887)) (node (lf 64325524299797) (lf 8043708243428550230044) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769431) (lf 1004403881100640264) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056863) (lf 882780301003620360) (lf 1056863) (lf 1056863))) (node (node (lf 31337759285257) (lf 113260637388878) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 1080987063388209192) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 891817740988891178) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 134148203937812) (lf 3391773) (lf 3391773))) (node (node (lf 1564815) (lf 8043483061248158040088) (lf 1564815) (lf 1564815)) (node (lf 178125514752004) (lf 8265105215404137693238) (lf 178125514752004) (lf 178125514752004)) (node (lf 7181262891) (lf 122608700719172) (lf 7181262891) (lf 7181262891)) (node (lf 3211601) (lf 7748461266753439596586) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 102265520676922) (lf 1044936275599687736) (lf 1122313)) (node (lf 11745452199) (lf 85766202261532) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 1080981572004216918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621024345) (lf 6789149491433807593480) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1224996691971784712) (lf 1135002774548742190) (lf 134148203970640) (lf 1224996691971784712)) (node (lf 101717107957927) (lf 1135006070465789992) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1098953083654496264) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 1098953083654602760) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 6715299469142098378768) (lf 3959660571) (lf 3959660571)) (node (lf 4362575931) (lf 837768494790950964) (lf 4362575931) (lf 4362575931)) (node (lf 860261) (lf 1004410480989077554) (lf 860261) (lf 860261)) (node (lf 3375405) (lf 765703203366191142) (lf 3375405) (lf 3375405))) (node (node (lf 15100813469) (lf 918829991696121880) (lf 15100813469) (lf 15100813469)) (node (lf 12027736546106338197510) (lf 8043744288718243676218) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 122608834936902) (lf 16175194343) (lf 16175194343)) (node (lf 3227993) (lf 8560172049193664806954) (lf 3227993) (lf 3227993)))) (node (node (node (lf 900803497552822404) (lf 89620398538776) (lf 7748524327043827548220) (lf 900803497552822404)) (node (lf 32439284441139) (lf 810733702887145500) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309215443) (lf 963883578008715342) (lf 16309215443) (lf 16309215443)) (node (lf 16980599003) (lf 765686708812726280) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013723795) (lf 1135007172595253302) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 123151745286184) (lf 35737953558581) (lf 35737953558581)) (node (lf 1567305453124927516) (lf 122609640030228) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8657969217) (lf 1044932977064558612) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569877) (lf 900818891184701456) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 963882482523619380) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 122607895183416) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 846767995585265702) (lf 3359035) (lf 3359035))) (node (node (lf 30239321546759) (lf 819738703118647320) (lf 30239321546759) (lf 30239321546759)) (node (lf 110514274869385) (lf 13691191360) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161132323209296) (lf 1099000918181838922) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3408225) (lf 93465736773674) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 1044928579286925354) (lf 548869)) (node (lf 10847144907794660253702) (lf 109961363849240) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1044945627757707400) (lf 981902372551442496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679251) (lf 6376095824) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033287691) (lf 927831143637172248) (lf 8560199080687033729084) (lf 5033287691)) (node (lf 11289920815357093109778) (lf 918836589034422300) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 133605361377491) (lf 9298140911126400680014) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250171) (lf 765686710691774472) (lf 16846250171) (lf 16846250171))) (node (node (lf 945853788618670227) (lf 981886984287633466) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737953558553) (lf 113263120072744) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 127558314950676) (lf 778331) (lf 778331)) (node (lf 141304157569248) (lf 101160975794196) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10478164998020038606868) (lf 819734301314039824) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 103916332548252) (lf 1135019268364009524) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040911047) (lf 122607895281720) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 8560172046994641551398) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 891810590002561074) (lf 1409359877)) (node (lf 3825541129) (lf 1135017067461705752) (lf 3825541129) (lf 3825541129)) (node (lf 120410416439435) (lf 1008919579651211342) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867123) (lf 127550328922200) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13758603409) (lf 1008895937198424092) (lf 891820485607211076) (lf 13758603409)) (node (lf 4094074931) (lf 1080973872201596956) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038939215151126) (lf 122607492390962) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067245757) (lf 7305757404690416893960) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268893319) (lf 131954818441328) (lf 10268893319) (lf 10268893319)) (node (lf 101717040857240) (lf 113257751363624) (lf 101717040857240) (lf 101717040857240)) (node (lf 17181712606) (lf 1004418176765280294) (lf 17181712606) (lf 17181712606)) (node (lf 3490065) (lf 107759387836436) (lf 3490065) (lf 3490065))) (node (node (lf 1319063) (lf 981896878617214992) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705568800) (lf 927841584031465526) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789388489) (lf 107758515519556) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211591) (lf 1098969576329019430) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 8560136028093227171896) (lf 4765048839)) (node (lf 1053944578863022218) (lf 963853891194765336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100948774286038799349235726) (lf 131954818089072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986667575) (lf 134153237332076) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 138549404860456) (lf 111057922818122) (lf 9731956875)) (node (lf 134702859460787) (lf 112161863352360) (lf 134702859460787) (lf 134702859460787)) (node (lf 1549291054346977304) (lf 1004411577682149384) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 909407) (lf 74772965359624) (lf 909407) (lf 909407))) (node (node (lf 84628054252200188107210772) (lf 117658683899990) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102816351084699) (lf 138546787581992) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 1004418177033715754) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 134148204101652) (lf 3522847) (lf 3522847))) (node (node (lf 2214830097) (lf 819738698689347608) (lf 2214830097) (lf 2214830097)) (node (lf 112713432342661) (lf 963872580610555962) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772246187) (lf 108858027147334) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 7305757423382114566186) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740061028098481635332) (lf 810737552788455440) (lf 101161244491832) (lf 9740061028098481635332)) (node (lf 16040452239) (lf 1008892084880736284) (lf 16040452239) (lf 16040452239)) (node (lf 1513271053890756686) (lf 119860458618970) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 113643749955258445145505848) (lf 747672310303211528) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1187983) (lf 98966986227764) (lf 7248511064) (lf 1187983)) (node (lf 135802102669463) (lf 1080963973643681832) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407790235) (lf 122607492284436) (lf 138003407790235) (lf 138003407790235)) (node (lf 1827007) (lf 91266713174036) (lf 1827007) (lf 1827007))) (node (node (lf 12550643867) (lf 684626316250775568) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 1080962874132135988) (lf 4094124061) (lf 4094124061)) (node (lf 958565) (lf 122607492595762) (lf 958565) (lf 958565)) (node (lf 3162419) (lf 6936804525309719674918) (lf 3162419) (lf 3162419))) (node (node (lf 1368227) (lf 7896017195049270280216) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 117661166649408) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911055) (lf 1004418179181199434) (lf 16040911055) (lf 16040911055)) (node (lf 3440987) (lf 891806190613872682) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 9518817189505810874372) (lf 3342691) (lf 828760193340211250) (lf 9518817189505810874372)) (node (lf 127005875298439) (lf 981868287690801176) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 1135030259721961536) (lf 1663051) (lf 1663051)) (node (lf 8255332403) (lf 12818677840) (lf 8255332403) (lf 8255332403))) (node (node (lf 1400971) (lf 1008895936929988632) (lf 103360267681852) (lf 1400971)) (node (lf 133602945179827) (lf 9297996768450533867548) (lf 133602945179827) (lf 133602945179827)) (node (lf 16376283332) (lf 8855419057754612645974) (lf 16376283332) (lf 16376283332)) (node (lf 68727732084845) (lf 801715507710803976) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 83417800140907063963435012) (lf 13691543616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 131954818023464) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 134153237331988) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 882808885621522452) (lf 3285391) (lf 3285391))) (node (node (lf 103364831715482) (lf 112159850233872) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564735) (lf 8043744285419708792884) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 882808887433527356) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 8560199068592405823526) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3195253) (lf 97863783284786) (lf 4630683653)) (node (lf 10920940896786378440712) (lf 1008918476918358040) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8634004080183119200394) (lf 981902379933450326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724918087124272316468) (lf 14966161496) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 112159850840196) (lf 95668450738216) (lf 107759387934788) (lf 112159850840196)) (node (lf 64324987412501) (lf 963882480913006620) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 127558314950719) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975676) (lf 846751502642413576) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429642899) (lf 123158993854560) (lf 14429642899) (lf 14429642899)) (node (lf 12416630936) (lf 1080981565829988392) (lf 12416630936) (lf 12416630936)) (node (lf 942181) (lf 1044957720237375526) (lf 942181) (lf 942181)) (node (lf 3227925) (lf 1098987168514752532) (lf 3227925) (lf 3227925))) (node (node (lf 1269911) (lf 8265105194513416765456) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 112163609296950) (lf 680003) (lf 680003)) (node (lf 128108541542600) (lf 122608700555332) (lf 128108541542600) (lf 128108541542600)) (node (lf 3162443) (lf 801734197529428010) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 882806687940509752) (lf 13355786375)) (node (lf 7315365931) (lf 9298140881439586730008) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717255) (lf 981897982155374670) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781943) (lf 828737101985120264) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 109962841055278) (lf 115455969345616) (lf 11745222795)) (node (lf 134153036538034) (lf 109963242799144) (lf 134153036538034) (lf 134153036538034)) (node (lf 51133398278219) (lf 74773166751752) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 945830695786921992) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278472) (lf 1080987066810892384) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7010609527555859234970) (lf 1008916279371497518) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 1044957720505810986) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 7231889380094826070054) (lf 3260709) (lf 3260709))) (node (node (lf 4362346521) (lf 927825091356852248) (lf 4362346521) (lf 4362346521)) (node (lf 13758931077) (lf 1135009369000771642) (lf 13758931077) (lf 13758931077)) (node (lf 1957999) (lf 122608834773062) (lf 1957999) (lf 1957999)) (node (lf 3293523) (lf 846770194608521258) (lf 3293523) (lf 3293523)))) (node (node (node (lf 110511187370119) (lf 109962102702096) (lf 1044936275599786040) (lf 110511187370119)) (node (lf 1425552) (lf 918829991964557340) (lf 1425552) (lf 1425552)) (node (lf 1513271053890756624) (lf 1135030265090900064) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8389615723) (lf 747672312182259720) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319057) (lf 100066497396790) (lf 1319057) (lf 1319057)) (node (lf 135801968320663) (lf 1008908577555300392) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331803290) (lf 107764957872148) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067569) (lf 882798990016725012) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 810727101253877776) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 963880283500363828) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547845) (lf 122607492759602) (lf 16443547845) (lf 16443547845)) (node (lf 3375413) (lf 828753597075750950) (lf 3375413) (lf 3375413))) (node (node (lf 335877) (lf 9297969744653746339864) (lf 335877) (lf 335877)) (node (lf 127007486173319) (lf 13422755904) (lf 127007486173319) (lf 127007486173319)) (node (lf 62129856946281) (lf 122609103241290) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195229) (lf 909820589123387434) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 7231970451485188653106) (lf 1335429)) (node (lf 1035927981061849222) (lf 1134990677303099416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328519691862294538) (lf 117661436018774) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 122609640079442) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 89620666974236) (lf 1044938474623008828) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 1008892084880932892) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16376283332) (lf 9298167937122211463254) (lf 16376283332) (lf 16376283332)) (node (lf 68727329366077) (lf 7305739390291907379208) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182836931262867980292) (lf 123156241842240) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339638497305) (lf 117661435084840) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555800657) (lf 1004396186532397094) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211529) (lf 945859281344233492) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 927851484065415184) (lf 778273) (lf 778273)) (node (lf 516143) (lf 981883682867068980) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 1004418178241675324) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 91266713518118) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3342709) (lf 1098976173398622258) (lf 1613957)) (node (lf 7181033515) (lf 7896134288639582126104) (lf 7181033515) (lf 7181033515)) (node (lf 13758972100) (lf 1135024767264325718) (lf 13758972100) (lf 13758972100)) (node (lf 16443662517) (lf 127558314950748) (lf 16443662517) (lf 16443662517))) (node (node (lf 1171471) (lf 13423108136) (lf 1044942872938086468) (lf 1171471)) (node (lf 64325255864341) (lf 112160655999004) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 860280996443275272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056891) (lf 9002857859474782650376) (lf 1056891) (lf 1056891))) (node (node (lf 7896026202252887867526) (lf 963883580894396494) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 1080983764853276712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 1099000915765919782) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 134148203872276) (lf 3375385) (lf 3375385))) (node (node (lf 1237135) (lf 900805697581842456) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 1008918478931623990) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 1044957722250641476) (lf 7449976939) (lf 7449976939)) (node (lf 3359055) (lf 7231952432688632627242) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 8560199078488010473528) (lf 13355901063)) (node (lf 61026049777679) (lf 1080947481506611224) (lf 61026049777679) (lf 61026049777679)) (node (lf 999912930287337614) (lf 1135020369486250062) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306077785) (lf 74774038609928) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892968591) (lf 1008901984982138926) (lf 134148203937872) (lf 13892968591)) (node (lf 93696104730989123407855654) (lf 1008905279020367912) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626072694811) (lf 1044957718224109576) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056431) (lf 1044909887320719368) (lf 2056431) (lf 2056431))) (node (node (lf 828750302635278472) (lf 1135039058432458864) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227823600260169882) (lf 1008918478394753070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 1099000916034355242) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 765703202024013862) (lf 3211559) (lf 3211559))) (node (node (lf 6510092321) (lf 1080947480969150488) (lf 6510092321) (lf 6510092321)) (node (lf 56630687948871) (lf 1135017069743407162) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 108858899480639) (lf 7449731119) (lf 7449731119)) (node (lf 3539287) (lf 7453367404769078444074) (lf 3539287) (lf 3539287)))) (node (node (node (lf 684626317392527492) (lf 89619862323216) (lf 8560172059089269456956) (lf 684626317392527492)) (node (lf 16107552912) (lf 918833290499489820) (lf 16107552912) (lf 16107552912)) (node (lf 12470512451469747699730) (lf 8043744299713359953998) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255135803) (lf 7231889363602151653384) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 981884785264377910) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 113254932676648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 122609103093780) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 1098971775351734292) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 1008885487810969616) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 109963243356212) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986815079) (lf 1004410481391730744) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 7305757421183091310630) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 7896026202248525037592) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 119860458373184) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 70926084153425) (lf 111057922941002) (lf 70926084153425) (lf 70926084153425)) (node (lf 3342685) (lf 93464394596394) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 9002857882564526833714) (lf 1204363)) (node (lf 7046766631) (lf 981894680130830360) (lf 7046766631) (lf 7046766631)) (node (lf 113813212455051) (lf 13691846776) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315731) (lf 122609640243282) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758505099) (lf 89620667170844) (lf 103361341521980) (lf 13758505099)) (node (lf 8929061901273685835922) (lf 927851484870721564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426915254343) (lf 1080987063925211232) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852675792889672658288700) (lf 828737104401334280) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 13691846819) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023593) (lf 13691191336) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555735073) (lf 1004410480183771174) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326217) (lf 103361341259796) (lf 3326217) (lf 3326217))) (node (node (lf 188431) (lf 109960827437072) (lf 188431) (lf 188431)) (node (lf 11806208975238779568160) (lf 1080962874669400116) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196222757368004648) (lf 1044957721713770556) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260741) (lf 91266713583654) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 1098976173398786098) (lf 2617319431)) (node (lf 129204361715851) (lf 9298086838244058185752) (lf 129204361715851) (lf 129204361715851)) (node (lf 61028331806791) (lf 1135026966287581274) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135041812513980596) (lf 127550597431391) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301739535) (lf 119857706909736) (lf 108858899628102) (lf 5301739535)) (node (lf 7852171285) (lf 8265069172313467502620) (lf 7852171285) (lf 7852171285)) (node (lf 53332287348761) (lf 1004406080123928584) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007735) (lf 8560181037701221892104) (lf 1007735) (lf 1007735))) (node (node (lf 48929945329673) (lf 1135020366734786638) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393267) (lf 123153356161064) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 1004411579963850794) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 127550328897556) (lf 3490077) (lf 3490077))) (node (node (lf 1826959) (lf 8264843990133075312664) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 1008906380142968886) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 1098986074036666436) (lf 16040943819) (lf 16040943819)) (node (lf 3244369) (lf 828755795830571050) (lf 3244369) (lf 3244369)))) (node (node (node (lf 22541666230281) (lf 734170311808974864) (lf 101162318168120) (lf 22541666230281)) (node (lf 11745452175) (lf 109961632088092) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192783) (lf 117661435363414) (lf 62128917192783) (lf 62128917192783)) (node (lf 66527500640313) (lf 6936723444023752441864) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1225023080250851336) (lf 819754099167117364) (lf 127550597431376) (lf 1225023080250851336)) (node (lf 101717107957911) (lf 100059853537320) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 1099000913752653832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 765703198936973332) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 684626312492679184) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 109963242897460) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 1004411580500721714) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 9002776811174164250662) (lf 3391789) (lf 3391789))) (node (node (lf 10805780625) (lf 810731500105793560) (lf 10805780625) (lf 10805780625)) (node (lf 12027736550504384708614) (lf 9298140900131284402234) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 1098987168514957382) (lf 16175194319) (lf 16175194319)) (node (lf 3277145) (lf 882798992701292586) (lf 3277145) (lf 3277145)))) (node (node (node (lf 900803498022609030) (lf 837759151089598488) (lf 8560181066288524214332) (lf 900803498022609030)) (node (lf 63225610018867) (lf 9297969746852769595420) (lf 63225610018867) (lf 63225610018867)) (node (lf 14430134419) (lf 9298122896727891165262) (lf 14430134419) (lf 14430134419)) (node (lf 16980598971) (lf 7748398197666958622728) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161207443) (lf 102265520652346) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 131948912050216) (lf 31339772813353) (lf 31339772813353)) (node (lf 12839492374438441861148) (lf 14965997588) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657838145) (lf 1098976173398310932) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478020867438799962132) (lf 918833289694183440) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103916399665309) (lf 981896881033134132) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040927463) (lf 945860937456959544) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 8560136018197622521894) (lf 3391803) (lf 3391803))) (node (node (lf 56628540153895) (lf 9297978751853001097240) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595147913) (lf 138552156323904) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194345) (lf 115455096930384) (lf 16175194345) (lf 16175194345)) (node (lf 3440993) (lf 1098971775352045610) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p34458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c12251f38e6620d28f8c0590b1e0fe2069c0d3019e00928f7c5050dfe14828f6c12b23ad47ae0b880c703811d063cb8740a3a3075c8e851e98cfe0d428f3c23d06a114962828524a3cb16142d751e38bba176c2a951e1873604a41784adf82c600924f8c7ff107b20fc41e49c793e22b7c4e48309138d2b7e190830f15bd27c6191830d063e27c28efc5850b5547764e083671409476e3b38798a39b1b3436a86aa87830ea4017811523460f02574cae9239947661db83b10929475e288864d07ce12e28eac1e102a5474e380914f238e154a8e8c5050dfe14848b490f8975b0ed42e3855286a70e641a94ae9975a0c741838ae8975b2c041858baca39f06b40dd814ea39b27f44ec83051429472e00d8076a393013410b51c78b1a162437451c58cfe0d4a8a7c701229d470e03391c190321c763fc871ca37f079c2c2821286ab0e641aa51bd873219fc1aa51bb8b8e026c12351b98dda18a434f51b78ab6167a8dac5e90bca154a264c49d099114ae382852aa367130425f8c42a363156c1e051af9ce63bac09f8fbea35b319463984f318d546ae09584b6a35306940d78150a34f185c24847a18ff21e82399c7f90e65469630085ff0dd1468e3d187358f121cd287ec58f21f9468636d86d70daa083417c81b704d5467e2e98397017a09621d2c6f10722075c1ba83a4a33b1bcc1d1519b8a0a1bec2328522877f0ea42b083bea3331d9c39551978766144c28883f8a32b04fc08a519384d6025406b842e8ecf21143b351918b9631ba858c5670ac642e20acc159215e159487141598abe1584858415582aa069c0ac518f820a122a16cc39505b1463601583bf00c6462e387879aa2cb0e448b2518980560efa8c3c3b300a6035c1fc421583ce01641328214a30b0b7487e5183812210b28c0c16902ca10b28bfc511026600940b181c09347119422f89a2a2fb1e2c3b1c8530ec51cf63fe8679909a1cf205ac67b0cf2154a058c0b1002602d28bdc1e7042945e6048842ea1fb079c87e51778b8610bc21580210d02154a8bac56b0b5545ce0cd80e0a2e3057c26f44598a26035c22c516f812210c28b6c681090213b28b5c50503ae459429191698f26200e4028802a2cf0e54182916583ae0e9a8b1c1df02a1456633b8161066d455e1cc8687229f176c374514b8a1e0e6434486e8a293188c082829aa2830abc07a8116a2770c741858ba4a21315740fa47558afa011c1ef471780ca1c463a5870f908e1c5a385d06b0e160944821870f0a86150429e8d831b0a093489d910922b23efc7b682450682087412f8e9d006603ac8ab80ed0382440403b470b8e1641a43a887110f4215b48a0470f8e1641a42b6904f006215ac836906b0aaa150c29e81f5049a44ec8a4470ba0d61c3c74e914f1eda00fc2bd822b0052150c29e824d22763efc8a582450e9209543858755040d453e83591098a8614f4126913b22123efa89fc67f0dd144f638086aaa0c7036c05747318fa2214c39b470f8e1e41aa1ddc3a907751c3e89d913d20da15542a18541229e4534398904f006a41ac0128f07005a418c89f8f6d22961d3c387883322c2419a831c6070c12418c0829010a2c31a54318513fa0d6451c8a785430a7644fa8acc5430a7a09348ac515f806603b40574731806600c48a7913d20da15542a18541004a0f0c3cf870f0e6200c407980ed1e0e02ac15f915d82ee045a1e1c3a90785456e0ec8152a2b3091c7df514fa2b2453c821515984a241aa8abc04b009200440758341038145563ce881f9072207a8a9c0db22a317b4139514f809601240088d831b0a453a075c18d01d602aa8a7c0ed015606340c581c0a29b0afc783514ba27a41b42aa85430a7a41ac10f81f5049a452612882ad22923efa8a3c24d1f7d44f68a3913d0ade413c018906b0aaa150c29e824d04a23efc8218245048e097419d8f6d2022087c0fa82ab1e0d45261239043067640428a3c7510e221e842b79141a09e00c41d49140a28b1c3c4198630a287194409a82f4a28315541e147af8f5e21143cc513f84ba085289ed06b227709340478fbea273159401783c2a26f1884344829ca26b03dc08b51338ca204d425b5131822e44be3a7912d904a1cc2895c03707a544a608f86430292199c893c73b100a2102892c395023a191416d86670ee6214c41d51238cfa13b2040c08f015501fe040801100fd4486286852aa23f0ed488f50c78b0a0b8c02a8216887b431c21e84452179431e86384412175447e2e3809b085d444e047910984ba091235ad1130ea911662f584588d671acc36586b4800f015c0124003800e000c884511d8c120a1288dc51308b1446612e8272a22f21143d747a58e161e9288ac7a52227211440851118f4e1ec27ebc5bb0b723f5a3e6c70f0f99443e0038001102715e41ee470d8e1a204a886c59f0a6618aa885c609050d1e9e38687a6a21316e420a47698f6620e43e547578eae211c3b45107908e1d5a882c8450ea91c964148724826704bc0998024a20704c40968024a203049c0928024a1ff19f40b484eca1fb016410b50fb8a1e106c22c50f987220e9217ed0f9062a0bf41888ae8a1f343e45d682ff160143e6181831915bd43de5198c6d097e317a87ac16502d210c2879c6d30d96059c1a950f1983611944ca50ef80a201540e043bd87520ef2876c1d70745) (ReplayFast.packedGroup 6 0x2e142fe80a704f117f656d8b9f24562e141ac8a7d16d2072437e924f0f261e4439388270a4e2e6c931923509ea2e5c33e8b93130617f49308b8a8bfb02fc2e880e3045617f25c9cb77173e48ac5c28b690dfa0d6453e924f0a4e2e6c0e49263246a13d45cb867d0f26200c292923b13da0e1c25f8173172611ec891526386b229f45b4924f0f261cfc22f8b8b24ba13d45cb867d24c3106c2778173070d497653e8b6903920e1c33f925d02b6057c5cb925f883613ba92ec359030948ae5c28b9f06b22e84377838d241e2e6c5b481d721f21e44413925d246a13cc5cb816917421bbc1c485cb0d1217ec27785d1245549765cf8465014e260a92dc41b08b1496620d925782e61a24277525587c2115a929c3e108b61b7425c52518396148a927c1c9249b1bf487c524b873a144c22c86e9083a184c2a952498e4e1e4a923c51108f643fa922c7610f21490e91f8b76a4831bfc87c523fa3c60f1421b8603084216942a9523d8c721aaa91dc075078a1014206858322ea1aaa39ec73d030948e60e5835916d248d637f923521f148de0aa8129065148d68b48522889302fc2245233819a4832918c56b0b5d48be41385fca45b05740c2522b88362e2a914c0910165489e33e84eea44b1e5441552238e121e62910c1e32241487e39d8792a43b482403d47b78f6e1c8290dc58523911ca607187290bf948662f68278a42f06dc0ab5215904a1ff2909c12902a54826024804b038147ae0d1880ca3cf03842fd87298e5220aa8e9c5df08b546c642a819b0309467601980ab232b006403b51938aca47e28c6c1d902a146260508024a2ef076490251718bbe180a8b5c3e1097120e63388838a2cf02fc071516189f214828a7c1050c460a728a0c1e723a544362ac910ca253079c904512587524632889c3b5232543b6260912895d3009c8ca49c7861e449242cc55f22c1215e1c8916a90ab071c06e48538a1e47aa428c39d23cd213601591b0909719ec8a74847938e2ba2422c391233920fe1d491889073141c8b848138756204a419c6ff22cd03ae01980ea90530ed48bb4805805e45023fcc1e922250e9e1c883a684b30e5c12c4419875a1062291c5050a450f661d583d887bf0eac1ef42db872a0b6a12dc39704b510561d6841485af0e5416b433587260cd23f4c39121d90e8e1c883a287430e441d0439f87220e7a3cbc02f077911de1d7847687b70eac1ed43dd87560f72239c3af08e511d61d7847489b7141c26d44df8a0e137a224c50b0891136628384d88e871e5c3a147958f2e1e523c3c7970f0d1dee3cb877a8e531e5c39441a3900a068a39fc8050e7d1ee640287b88f1320143f44727900a1c9a39dc8050e75003e3c4800e8ea71e243a9471f8f121c7a3b6c7890ed91fd63fc87f48f871fe43e147cf8ff21f3a413c829104d1d8641487608ee320fc3b847d3907e1f4a412c84d10951f9642687e48eff21343bf475f909a1d7a405c85310151c4e42987128fc7214c3f147d190a61f423dbc8530f6d1df6429877c8ee7214c3b94823904a20ca3f9c8250fe51f7e41287de8fe320e43f847bf90721efa3d9c8390f65176642385d88fb7211c3ed47bd908e1ef2404c84510111c2642287088f8f21143e346c990b21b22407c8550d91203642b86c89017214436445d99046176229cc80b0a71202640485388e8f203c29c4745901a14e20d1c74503451d0e3a381a28e271d0c0d1400f8e26003a384c709001d0cde1c9833686730e4c19c44e18a0e138226ec50709b9128e28484a2894f142425344ab8a1212aa252c509094912a628484a8888f142c223444d8a161132225c50b0895105e1d6841688270eb42094479875e11e2290c5050a4147d60f491f4a3df075c8f751e9873247a2891c50f224514ae286852aa393079c8e451ab8a2246aa5d6c1e9175947161cc91c4a30b163c8c2519b83aa466a908c6ff22c946061da9180a3070ed48c1518f8c46463a8b7c3b522dd44e61d49138a41f0774890513783d644da8acc39322b145e61da91788eab0eac3aa512b876244aa8b6c50f22d909ae1ce826a88bb144c22e424183d20902122c1e90489090e0f4824287a70ec41e944e98a1e13a2219c3b5086510b61da842c88570ed421544578a26115a22ac51308a9116e289845a85e70e6c17942f787360bda17cc39b05f10d5e1cc835686a30e641a8434f87320d3a10bc1e7042d084e0f382128433079c10c424783d2091a14bc1eb052d0a6e0f5829a89170edc245421183ce08421fbc3b307ed12ee28884ba8973144425c44b78a2212da178c39b05e10bd61cd82f4853f07ac14f429983d60a6214ec1eb053909260f4824887f30ecc1fc43f587660fd21f8c3b307e10fce1d983f2885f0ed42174431876a10c2259c511096512d628884b4a41b177c87d44f18a1e13c2276c50f09d913ae28784ea89df143c27750f5876a43d2294c50d0a51149e2868526a3e30ecc8f851bb83d246ea899c511226545260f59148a2870e6c8a150c783ce431a905c56b0c7d481e0a387ff0e7320fc39c4b5b823604a4095920716b5482687e82170b0a1022903cb930c8e0b6a902c12902a108562c78214a407468c1e152018ad616ac8ffc5470c7d1d6e41f875a8fab20143ea4777907e1dda8fec689172d47ee01791f98c5e0f0c3d08834a3ef03d41e051f584be)) (q (ReplayFast.packedGroup 6 0x366e41c80b908ca2e4c5cd4b5d86ea2da253ec3992585239e9048076907320e491188e7170923ae758821d1ef9239e4738ba114fa2da40e485fd06e649043c9873f11d62e7c38086b1255e19fc95b8b5c91d72da453e883906e6239c5d086ff039202e422f8b8b019a46c496e84f5172e106c88d86cf255d239e5c28a7d16d2072493587930e7e17f41bb84f91b3647446ce86ff107223ac47380ed01de039c052809f25ba0624758815b027e070488089eca5b30dcc96e52c98b8e446a93bc471092920e641c898302134b245cf870124ee0422964c0b908ca2e6c963c7030a4d4a7e380927690732e845c28983258e2e6c41c9267173d20e69638b9b14fa2da40e4926b0f261cfc3c480b908c62e2c41c84f7172e47f620d85290a4e069436584ee90730ddc0e48839030a4adc0af929f23fa2d72963ca7d16d2072493587930f1202e423084f916ee2e2c5c28839078a10da942ceb5043a3e0293bc0b90bfa23ac473846116ee2e2c2ef86030b4a169c05a86b095b743f420540b981722b6c91ac0a717092d6e1ae92d316b92b6e5c28a7d15b60dcc5b44adb94fa02e493b92971736072c2fe8b69246a13d45cb867d2126027c0768eab049a3f2c5ad825d15b608747bc4b5b848a09042e38b5aa4ef2e8453e80b90bfa0df484784f924472e6c0f1c1e30a5102e605c8b84838f12fc08f8525094a1f4c3ff40b996d2071c05c835d16ba19fc9639219173d02e691180b9038e4a745cd8b690dfe260c0ea85fd11d6239c92580b7017e2e2c22c85eb08b610743598b770c7218d493b52238172071c94e8b9b16d21bfc4c181d5259209d28b9c3e508b52d2e1268fca91d31c0435841c78172260c2fe8ba116d2074c379837524ba492c5a580bf171611640e38b9b03ba448438292e1173d071e91a84f3250a2e1205dcec9043e399a05cc98314fa071c8b98ba101722e7c3808b6906e602ec084c527173502ee9579234817345cc5d0898314fa071c2fe88e90bda2da413a83730dfa493c92587930162066c05d80b9017e1c9c39f92d902fe2e2c0728b9b004e11643819121086a0784849907513da0efc0849222a2e729f48b98b68a5c3172c84952df83ba14aa96ed0f9030a4b6e39f8792a5b3260c0e3924b246a02fc27a92d917154ad605f80e0a2e7260c0e3926b0f261cfc3938377256a03848b98b4b017e13dc5c58b8525b3496c5cb52d7a52a0f0a96ac20b052a0092969c167031d45fe051917ea5a3058c0b28024a53f056c0af929ea59f04740a452cd83820ba413551bd82ce46f2965c6cd0daa1ac2964c7010bfa2d2c92e835d16ba19fc35852c78e0217f435852c58c921ba2961c68306a6187630e86e8a583175c12c52bf8b3e1c343a552bd8f26200c29252bb8d0e0d5295cc47b09da1b5425b51e7817a174c8f352b782ba0d7c0c2526b86ee49aa95ac0bd01c14ace36e826aa56313e43788522a51f0ddc94752af8bfa13d4358867d172d4ab60ae867306714aae37992a9a1f24a9e35092a5904a1e32951c3c508194a86906841b01aa0344275848300494a7e2778b96a53b1c0c907529b8cfa497e0b4925ea533075c91a51b182be05745cb8b5d0cfa46c294bc70324414a563a987a28e431d8c39052938746487c0a45291a2060bda947c1c909f24a0a944c647024612a2941c465246949a609482f488931744224525d817a492e87c9243a492038291cd2250bf546c620d8b5b82e613ba3a0c741109d17f61ac8adb0bfa49a45cd9289170a46c45b4839103ae49043c787930eee1c9c91c80a71306039402e805f044e08744f68b5b231948e638088eb11ce48e291fc1610cee0ce291cc0a7130609bc23085e116ee2e2c30185a70b4a02d492586aaa3634a242fe8b850e0249a45cd88eb11ce29f48d884f5172e19f4945923d247e478c30183870b5e16048a551b1a36249a45cd923914f946c653e92890bfa2e143809269173623ac4739243130611845bb8b8b0bbe180c2d385a5016a46c427a928b247e2e5a8d8d269173617f45c284611716072c56d835916d249043c987270e7e4a0c8d8524394fa4a242fe8b850e0249a45cd88eb11ce0e1c33f925d09ea4a2c5cb923d248549761ac9269173629f40e585fd16d249043c587630f261cfc1368b4b25122e1456d925d171603142eb825b04b2087412680ed1db14a1e0ec807501464a1a945c6350d554a269348b9b06b22e845b481d725160e3492092350f2613cc39387b9170a2e5c0b4928913060e2434484ef081e106c5c580bf088e038c1ea8b7700ba4a361e28404a5172e849348b9b0bfa2e14944898308c22e2c94584f3172e483406b826ea51749a45cd9289130611845c58b77170a0d645b481d724821e3441287930f122e8437884d908b209ba26cc40f08362e5c33884d90d3e11c431283c5091d4a265c280a707194a1e8808150a50b106c5cb4839881e106c41c8b96a507017402f89ed030a057c5cb920d250306a40db8150a4ff04a417b527d8b0a49d293dc3c524f3106c21b527787c6154a93ac04d22f545ce8b98184a4e71c1491052718bc2180a937c58522f549b608f8148a4d71bcc87c52698bfa499e3828526a4c305a427745fda4c22e142fe87070d522ddc932c3c50931498e2c783f6a4c32e4c2fe8703071948ee0af84f70ce2137a915c22b1d952e4e0ee85288bfb) (q (ReplayFast.packedGroup 6 0x137e00c80ae810f005400f80ac80c3018468a8087043632c404380611a2a00c410d82b32701092600a801f0165021e0308249071e32c4018935f07320e6c26f8ca91afe021c6c5861905320a849c044dfa6be137c24a4087857e021c0fa4cb181b634540768cb1108300fc9c944df87320e6c30c82c505310e3e53f8d15043a03b465b406184924d7c13d8d15195636a4677802d1aaa4e346df8061010e07d410e8e46810f181c07b83af1a2a0e3c3a487510e9e1f1c399882308ee11e489a81150c5e18c42608643023e19c427b815f038a1bb433390ed108200fc3c481a30e12021c26f406181b600b40308d149b7f036c13d8d55005a34549be8dbf058a35d4030c21b03ea1d4438e80611c8f03b46604061807e04f40304d5585420afc9be4d3189520f5422d4ce98cb218ba124cd31049200c41d48d150af6087c1cd8d55196200fc42687990f461e6c882871f0ea61c341048067221246dc181813905420cac6744d55806234542bd821f07861e6c38691530b39092669882490062345410f92d7221109261cc839b073a0a8415f82970532007c2a68619049235541268e469a6309ec69882a126fa0afc6774d319a2a087c6989109005a33ba698cd3119820e749ab51538bda0e7407682749a631d2c38687510e3a34542bd821f073a00fc01491529a2b1b943698d151a614e6e2bc93998bea1672888c06519b347042ce4cb7996e093466c510f8876000c888910ea72f15e42ce5395a22210529c9c02b0786462c03253918f4a1e641e1538f845a00ac3d1879b0e3e1c34033830f236d4e361ce826ea717047c9829127a24e051a9c4c04100cd4e1e016813d044e1c429c2c54d0c7d4e0e0189381a5ae07d29bfc041027a019a9bec399073636fc5398d5aa2a701948a9859ca6df0e641ce85c7013609229a2d34510b14c0e87b8c5b260628aa68ad36f1a294dee2de8414a1ef126c87b84bd098228ba9bcc4c319194dc62ac82af26e14dde3e687aaa57f157495f9108993b12fc64e53758982130c4d749b19362259c25f89b2a6e7142c06281a292bb2574184895ea6a303d41559350a6e318243bc536f87360e748df536d805a0acc09e9350a6d7006405653698af20f629b3c04f07ed4d9604485bd082d4d8e25e8c3ca687145c62d47798cae18ba39dc7790e76051a698c39d2685345653f8d15049a34c29b0c39b022a04e419749c78dda271a9afc39907364d760828623053d4d6e2009359806a0f4a9abc0ed04dd29fe1cc839d26a529ce30c829894e329cc538836114fd4d5632b80b8a6a7023c1205351822a44bc884534f8af201041ef534d805a045489781f4a69715e48db534980620ef29a3c61101f611da4f7c141022927a64f589e909e627ba9a2c8230e9d4d0e3018270835706e40d58150a6471304991534186e2211299fc3930ce6202a99ec6fd1337074c92549978f2a1b22310c621132e309c231899a932f119422f89968c432674614846118811876310861ca67719cc35053398ade44aa99bc6350c7246d299ac1a922354cce0d784f0a66304ac0a84ba189e619c437881cb25620dec5d0471180ce1c440fa532f807e00ac033918b0779001e0e080ff000d1f46321811f0dee07440a387370e761f4442084a90cce0f542c9840680e305cc34484ec80db01c40368024a65b49241d3532b82ba19cc19b53298c9e0be2993c6f109e6148a95ac1d508c24ad2992c37d04664ab2991c11f0c86129a990d103004a0a3417a531f8c8a0c3c330531d9d4604fc785531b988e117c615531988be2a9a98bc4c3097a12cc50e473d8396057c27a873d0a414c56187811d0c8a0b6a8c8d19118d54c4e5109311a36630c2987c28d24d14c362e586a4938713cc4e1530b83a20522984d307186a130c50e5307897a12fc51253058c86198a981c4c321ed03fe08180ff03814c0623d84b2a5ff28d427c89b8a5fb073c1b886f306260e8a97dc39902ce07028b9c0d50bbe45ca97cc169084213ba52cca5909e6293297bc1d9172e054297ac6fb0b9619c427986a0a59309142f192c8a5e717ac06b845a9717048c5c552f188ca310a977c33925da43e2920c1d704660d7433b816124820ce4976c77f0f19491692282528ebb174c1ae823304a61d743b087630f2209640ca924ca5d745f412c51bd870646f2974c1d724814716621899f08c230aa2d9c167238916c62d8853b0b654b9e091864703461de416c52e5806602aa971c47b096d051639c8144a42b48540b68296a5c300fc10452c38906124290ad149242a0a62957c5c5048d4a7e33886a0a46b1cec3bc522398da13e455b52158c4213b28d8c27d22b1462609a84b89b3704ac25c4ba1a42a1a7a5cfc47b0daa13b25cdc3b7076a13aa5cbc127024a02a48c44b8b8c8e0b625c2c42302e213ba5bbc41b16b92da60b681c096bb1b2c3678b5b89de260e0d8911a8e831d040c24839825645aa2fec1b109dd136623d913282131c343cd40b98bfa20e405c81091306076c5ad8b68821304245d08b5d017346c441c8b9f25be2e6c4c180b9253e2e8205cc98309b206a405c8b6889b320e44c185fd16d2366c05cc0b910722e7c96f8b9b03aa49043c688250f261e2437884611716177c5bb8b85241a446c5cb84f309b1366e0d8818e95bf144c22d81c107ca2b7a5cfcb9f1b36260c8d8d2351071) (ReplayFast.packedGroup 6 0x387471483b51a0e04fc66b93d31baa127471b850d0a224d0c70649ed808e15f41ee47eb8c0e285c89a47e7898631f2007ce291c8a1b64368850d0a221f9c0078db7076a04e428689ed078a46ca3f3ce371c1a390435585170d2a325a007c00f005e341a007c3b924ee003a1ebc9f10ccd003e1eb8e450aca0f0c3cf88230f321d9c3d183b5195e1444281850f1c3a0edc8c78d6b1a0e182439a856507520abc40280f50c6218bc0e2815f26320a1c14284f709ba0dac08e87e70fd61ddc3c38743262a003c95643d7876a1434288850f1c520f5c64e8c9087af1434288850f09824de21dacd0707ae36dc71b93cf1c3a0ed46f984cf1c8216e401780f7077e1e643d191170f8e1cd420b8dbf022204540448d6b02ee05f41508d4f14aa367a9e7ce4107ae36dc288850f076e463c6b58d07005e03d49e783be93d3013c8cb49af8e6a04421ebc3d71c3a27a44d781bb035a38a40a8849d27a637529eac5b9099e104a1ebce4127aa39142af83b1076a37cc2dc83ad13d226bc0dd8511035a143c8c78d6b1a0e182407a82af1c6e054442c93d3105a20d46ea911710121ccc1eb800302294f4e288851327a54f768a2879ea7b7145c21d8c50a7b32e0453b84f516fd4f5e9e2848ea7ab27a44d781bb0a2206b4289848d1c3a38a40a8849d1baa4f4e02783fd07e54f0606d826e876b0ed468347578eae1e8a1dac5110a1e0ed49e08e1d231e35ac07a85132306390421a8db70ac24f4601783c3279f1e8c39a93cd855604529e0c9af0a1e144c8c18091086a10cc2a285110a2638a41c793c0a797143c28993c98136171c219524b8c320a728ffc53b23fd296698d8c42941f006405549f9805e0444896879f0f2d1aee22f8a308187112c35d852281830304061870893db143492549e99c6e143428789ed137a06b40da818f141e38dc4f689f9059227a452c8e411a0e09341558d4f067635aa9e1d2a50d3929661648388941f341c7228e370a1a143c4f689bd02ee27e40d681b5031e283c15082c31ad603d4304802d021e1cac3b3828505a60cba507ce3713da391415f89e98a1a143c4f449ed9a0e283c4d789ed055635ac9e28e1d278629646ea53c39c6e341c50789ed055635ac9e28e1d0a1e4f0c8f98df3278f133c50f53c58a22143c9d053c3935e124428683c5249743dc71451f38a22143c28983f107e6151400c843294b312747144a5586760e1a527c4f51459292e10e932e941f283c4fc4a3f8c761aba50bd1f30c61283e36c86d10d620b2435549c1835a06d42878a4d09ea27044ffc385031d27e64fc86d90da21aac71b850d13f239146c48a0f12d227fc52949698a1a143c4de81ad036a144c2798a59147e28d437b818f014e0d644b48a1708c2075405f924a941f143c4fc8e451b1229344ffc65b1c5127e671b850d0a1e4f0c4f689f90c7626f64de89ff149613e452749ff89ea13dc52a49f9a78627b46c48e37035a06d40c781bb0dbe143c1c282c705ea27fc4fc8a0f061229324ffc50d0a1e27fc50889fb0612294a4ffc4f3142e27fc1848a5893db26bc28689eb13da12f471453c39b120acc68353c1893a3752960c0c525814efe288850f18b213cc63053bd8db21b449ddc63b0d554ee631286aaa76f468c08853b5898e4e9e3ed879a935f4e9c4d753b38dfe4594975c0c50bae4baa9d7c511134a144428993af08c231329d7c50d0a22316a4d7c9af0a1a144462d89af275e14442898e0d2763117c62653af8a2231729d6c6fd0ba2074c2318a43a45e0e9a4d7ca431c1a14342888513275a31e464a8463186226bc03a92a2a75b383471b85171c514eae28685110a1e144c6468c8f08be31da9d4c6fd0741290e28685110a2628dc52193a7148a117c70653a78dc61b44301522fa45e1e429d2d2a50d3d4c46286851109864c425c8c4c117210aa61548116a7471cd408b53a1876e463a9cfc2d305094e7615f81f4a71b01d413c53818d1205cc1aa52a98de619c495453198c1e19cc143526380b2498a4e1d319153d26f64de89c3137d44fe380913ea33303d430482af022a46641435375821216724d8d37513611de62ac8778a6fb0ccc1235377808e081a9b0c58519c54d7e12e917aa6af1dfc19b52dd8b060fd28a9c54d048d441e23084fca1db17b42d64d758dae13a23e7c7cf0ed535b636e86029ab7195c2624d558cfa13a269dc54522f534e62e384309a130cec14e4cef80820f7223cc47926ee204a671c2dd042d33062bd92e0996315e42cf47578e6a04521c7c3f107f2013c206428383ea0824883874a80c30a0c0308a7f0eae32c42b48031071d32c62b4803125ad1d5e3ab8d09055635b23abc757049a338a3abc2ab049a34e2141c0611ab63454677828305aa35d4155802d0eae32c41c747579ab633bc07a82ab005a1d443999360850734541ce8283043a4d5c6604283805a0aac07a8d150eae29fc69d8cb103ea1d243b3823305051d5e6aa874903ea14bc29682850eae08126aad1050ece3552723c1c925b936fe07d861108f12f8609f8066871f0e740fa838f04dd2f7e3ca88428edb2f7c5f084f5151d1d1e143876d0e8d36e637c86631b53210c3ca83a69b171be41d3404382ee0e1a007c0850086003a6bfc767050935561028533050932de09e83c080c301842b48cb18ac636e2030c061271932a600a801f015d)))) (q (q (ReplayFast.packedGroup 6 0x15e40ab8bc7050215cc690851985560acc4b48d930e21055e115857b0af2055c4b482810b260aac10241579b6e017414082a10af215ec2b981bb0a2206b428985930a321c440ab81431126197c5128a550c3214d48f88409078a28ca29ac1bb0dbe348417b919700360a6a28ccdb700ba15e42bd81bb035a33d409f81510a32295432b89d88a3333d41408619057215ec2bc8cf505020a842b985191a420b7414d801b19c514662bd8579278a342407b8db7027e009c14082a10a6a15cc288851323e2465c6518d1d0072006c38a871f0e120a743d1833b109a345c28c80891c8a30d24b4c5110a26346a449c2b5050315e42bd828119391fae0be86990fd51dae11581f48b2b00bc1e187990ece03d4142931507810a062bc857b050229542ca8a470a3116562ca85790af60a0452a86571722224c2b9876b0a1e29342868a53142e27044b4476b837606b40a8832527a6472469045958502224c2bc857b0ae61dac67a813f0b2a12545e393d31b3f34846c9c04d19c533d62c98204948f195c2968533148d1dae288850f0b260edc8c782050b2b15e42bd828114aa195c29685330c5e20b43b38573027e2f1c2ca851927a634846af91c901ea4e7a2cac6570a5a14cc8fd42818af215ec29685330ae6144428782811a120edc8c7848d0c2e33d428c848b005e03cc00d83c30782465c3cc813f1a42331c6af87671b3d0a066c9859502720a0405c45958b2a1dac720470f8e1e1cb2720c57b0af22f1c2968593005208ac0fa87510e661c74033800b1c811dae44985790af614cc2b9859327a634848e4804d19c60b4c6af80fb050a1dac3998e41840a38de01681149b27165444985790af614b42998573058a33d401680f71b260454395912d0ece1d3c0fa822b178e4f4c6908d5f1b3f4e7c8e44d93827204fc5e393d3006a3484650c04d0b31165644985790af614b4299850d0a22144c28c8cf501ee00bc1e083c30f321e8c3e3873508ee045c25f84c10b2a0b2431d8ca106fa364c8f88d1c8b2b1b8c368850d0b2638dc2ca8d9e9c6f143456b4d9f8c062e626bcc81f0b99224e2c988930409291e01891f8912715ec2bc8711193a197c0dd8511035a143c289814102a6224c52380f701ea34248c78d1b9abe47c468c4a47837606b40a985790af6327438881410cbe14342888a47144a14b41e08519078a43da684c5110a26349c8f88dca9a0f08a40fa4ca3a32e00e40334bc78a22144c66391f119692e462bc857b26aa32724f3c2dd06511c4628885131af247c468d460fa20a1c52305c08f048917ce7028d071b9d1666076807689ab00fc38842818a1a144413fc27f172227aa13fc4bd0986279a102cd0d1c820814007855d19f6135467a8d131c6e0eb429c870d0bea166432b8cfe840b003c10285f319e6391467b8cfb04fe0a04014910f1a1109fe2fa855d19ea1d2c386827f0b3917ce2ae803125ae0a06150855d03ea09fe128822919da0b24675420589aa003c2ae8cf5050214f42b78cf3075200c41e187990f4644144048753049a33941288ced0ff2338410f81f5011e091c12282550676339c13f820489ab16e42dd8d9f19ed0a06007855d0a22143c26a8cfd076e463c30b848d0916339c6818cf3002a007c67f83bb0f361ef414080db19f617d4280c51708dd0a062ae8d0307761e6467a83a910121e8c3a9824d19ca183c305879b0e1a1e7c3f98031194614440d681b50a0602ac0bb818f239607d42ce91b705020a8c2f785f30b96202c280863f0f1612f41c19165178d472e10f8ce104ba09ba26ac00f0dc61b44286850f09aa33cc6818e4519ee133c3018cfb0bea326c28b8cfe9c8b143c28984352305390667b93cb049a339226ac55d19ea0ebc01883c30f3220243088ce70f361c3467d85f50b3a09346728229043e08ac6758ce109aa32ca71bc5110a1e181c3048cfd2742339a714c5131c3e38046f38dcb0bea387621d8c289af7133c6bd4e0d862637ce0a3921f0745375607d86110e8d36de2bd85791939368e1e286209b3f4f2c67249ed887627b26c4c57b007e08941034d6b83ae1bfc1d3916923dd353e22f8cfa99eb1444289857b0af233848f88cf49a1332cc9e98cf49a0f143c289843b1849335e66b86590cae361266bce330cbe3632657ccc927a6371261ac5110a2615ec2bc8d2323e2371228cc5110a2615ec2bc8d1f23e2368a26ac04d05ba097410844d389aa134c8f544a18a1a1444281850f0a2630ac6218c3d186a1114221851b0a32135426984a1093e47aa64ec5110a2634a48f88dce992f013403e4bbda3e2377252ac5110a2634dc8f88de0942f1444289857b0af234ac8f88dd08823186468443b5802a472a007c00f1c510e3e286851118620aa622f8c32801f38dc1da838f098210443d18735142e36dc288850f1a0e12440178141076e463c6c48d6b01ea003c6cf817d0551003e00783b50592295408680b894ab03d450b8db7005e0aac08b438f88220e3c3cc4411942e36dc1dd85611c810e3e2878a170922144400786170916007c68383b7231e35ac07a8db7005e0ea40dd850d0dbe144c706851718f230c4646840323e20e3c69782f90a8a2ef42198df308221c240fe8b2c942f003c1da86e30da2123471b8e1d1c52341c09f8cd727a6375424e8a17086a37cc3018e0d099e4eaa50bc00f091a) (ReplayFast.packedGroup 6 0x1dae2ae876aa64f03b49724a47805a291a89fc399227d4c662ab939aa62f0e5c9b9528383aa4a0a983c373249d33061128cc0a5b30dac995526b839249aa958c1cb2561214634388508fd31bfc3f452d7819a474a87fc50f21fd34be2508d2ea56f07ac0f48389071a4ab60b38356a4ef156c41f5229806e10d491451fb962a118458d51f98aca0f0a683c55b0062341a8c4c6512311472e2bf85810dd146de2c2935ea36715b49ad51978ada44aa8c7c64505b1459623d9130933330e44cc8461184944c60b484eca21f10cc21b4e418b7e10ca714c053038137f62328c1c888f02fc2308446889b03142eb844c9b93076c06481c09b6f36dc15582bf206136de79b82ad1df5367e0da81b31b27187414e4d3f8a2603340e04d25839e051a445c4f50a412226444888b0aa5348e87b8c5b098628aa50ec4bd1439251e4a384bf12a1348613e82c09a37178c2a94d1783961bfc96c48578dfe215a684c5cb0dde17ea225c0bf08c617442254cc9811e091a429c6cf0dae1aaa036c1df10a601b45b4c50f16d132960af8ca4994f07542309326994b072c0c24c9b83924ada61ac309060e294a50ec6f7260927be4038795242119766fe93cb1aad17ce286850f18722a8c27c8c3e88ef144428784f518b10e3e2888aae808b011424682810a1a144c2c98e4508ee0e3c99c865d0be6379c9ed8e008ceb13cc51a45f3891a4ce432e82051c8a1444287849d13de17cc33a8de493df06ec28881ad02a227bc664813f145527be288850f0ceb133c62c465d9c3212741ea840b1c1217ce07693ae871f391437186d10a22144c2c98603071e382470c8def1c7617d421d849d18f50e3e2f983c50dc61b442c9860307aa14442898e29093a133c611838f1bc917ce288850f0be6127432ac3c5185d17ce37186d10b26180c286850f1c3e38042fa8517193511de0228e251c8a37ac2468e17099e0a041ea85f308ee38122f9ce451bd60f142f944778a1e144c21d8c4e808b164c0228204821712749a34045986a156c14084a107aa164c01783c30f461cd43a989ef1a2e100c02293c50c3211dc07980f7194a042c88482291b020b74264c2c5053511de2ad802f07861e6c38684a105020f541e082a108ee07b49a54477a78a06ec28681ad0dbe3422022c28107aa164c68b840313de287461a855b005e0f0c3cf87df0f461cd43cc8477078211dc250804d05020aac0228d6288ef03cc6518cc4808b329c3e387a50756055c28885030a1e346c6b2849d09920f641ef84c7185e11dc32a80c1008a145c33a865c9a37328c00a884c9a2f27bc61a855b1a2e32d46b34d1793de128461a855b278a385c07b83c105420acc4f38d849a13279c0a993171441331607b80f51ac932d607a93d0994b046408882a101e603d46518d650c320a6c15982dd1b01328e288850f1943185c2454c9d8b7217324f7ca1d13de128250ecc350502156c01783c30f461d4c39a83d50b26102450e8c9d0922144428783b7231e32846688d6705561daa650c50f0c2e144424580f3076e463c2868141027e32f465c82ab022e05f48d98cbf05922dba64eca1d1c4a04fc6694a1d835a06ec0a8828107aa164c2048c350ab600bc1e187a30e6a14342878a1f144232740d681bb02a214345108511143a4c1c7124c9d8a22143c27a84910222185c079848a986b0a041ea81bb0a1a14440d685931b5e33d461a8cc50812054409f8a1d260e288261ac4a1009a00cc426828107aa164c2014bc78c3218fa5c8c02d226207d2531d1a3022d29561558cb8949b298c22f8a66948f0acc0fa49ef827227a60198ca092d30b24198471384ba0902250cd2912d21c4c2508d1e8e27164c10289e91a55197608884c90cba057c0e581a30e2620343fd843f0a4527a601882810ab60f0c3d187350f321e944b481570a1a144428789e9185e30c41ef84f5001600e40208c171542044465a80a9014e04e403c49e98502156c4b4850d0a22143c24e8d27076e463c68c80f523664f424b4c28107aa164c4b4840293a3007c00a80aa800300041e149699a56274469189690501274614083d50b26391420144a18942391469144a18502329469584a113a234da250c657094127467228d230a22143c6958969091a349c24e84cf185d25a628685131a4a10ec28b83c518a11fae1e280ae8a93009c9bf42bd857a1faa140c593040a32741408bc7027e08ac0d681bb02a2143428889d50a6b274425e89d8850314d469082810a8a1fe428c45358a2614448f893d31a3e164c102855b005e0f0c3d18735009e0a042a485470a1e14d48c7848b12d2005407982ab022a1c4609c85988a6b03b42c982051a12144c28891f127a6347c2ad802f07861e8c39a804f0502152c2a485450b26081407b802f0a6a345c1268d328a6b00cc0dd81b5011e009412392e5020e05dc19d81170572347228ccd3f049a3772140c9e91a42164c140851904090a062c98205050225a49e28d090a6a1c4401682290aba07d43a88733193a03dc4f7428193d2348402681bb0dbe09ec14082f5042d285e3b38809050e16d49be428193d234848e482811a422706026889380662136076807a850333d401982ab1a42013428685931b9203b403b8325193a100c6e88517078a2e020abc5930ae615ec2bc8157178e27a414082048a6b27a46cf42818af6)) (q (ReplayFast.packedGroup 6 0x2faca668beca9ab15a442054d389ea248aa68c6fd074d302660484c11421533e22f8c148bf71bf42fd54cd88be2f92a65c1d70dfe14948b492e895170dcc1ae8a8aa9931bf42fc54c78836115aa62c6fd0bf2489492654c3813e029488154c1984a117c61d54bf89862862251c6430945529655284c3136d26fe4da81cf039226fa26ec67102be13dc26e4bbf986a2efaa2ad4a518e127c633494548f0f1bdc25e89f114391dd63ba918e8ef70e4c322830304fa1b243bd8787297b463ca5dc199066d52e62308be48ccb2f7c33253e597be4f920a2c05d02894d5e0238208a2c31bb426191609be713046f94775a6ae1dd21b1c36306ca2a6aa5bc73510354e1e37c9386a96b00cc0564189821a0622a59cbdf260952c615c8f36a1af417432b9060a1a7416c86b865921a5402e78082ab201552be0eb852487af1bdc32184bd07ad50460c681e49313504489049878c8a0c249f94079806601e24aec98912ba0c8418789869313264c4b3830713114e7e0e2810d273d061e39f8186a8af1b74a2b8d1a936304e44d854ada29e12429b5c01126d54a2e36b86cf25154e1e3768c0ea0734e1c5104f3f9e7e0aac81c4f25806200b479252238df20e8a64cc4f517ed32569118c74950b0d845424a45993232545228a50992b130c2608c94948b12f452254ab8b0e0fe2a54c6190535529e0668456a94b117c62a53f38df24fcaa51c0c900b54fd637c93f4a9432fb46238321144526d60eb81cb03a226d25d4c6431751527e5bc8b7309e62dc2a4ed3a10925526e8c49308a923161c1f85473819204c402d5313821a5242984d30926251ae6a2686b891eb1be41d1878f107a4e64333864311e90d6e1ad836f06e22a3a96dca11038a2a5a6f9c11f1be506261b7947325b60622a4ccbfb17f2117c5f9549789ee318aa4ac63910a5524e2b09392a92307241b7947325b605faa47c5bf085d5236046808b038147ee8fd8974a91700dc055429782020cf414b548980a60fd2a43c5c10489521604b81c0a907311c25e8c32a90344040a7547f8022006405954298c7650a2a3ec1350c460be2a3dc1b106ad1afe31486f70d7d51e62e08242a8ef1f543c9538788be286a149c37f052527de25e89f685270a4c9c353e7823a19149f354758f721e4a2bfc57f0b5951ce0e4836f07450a3e192828ea8e307542308524a8df0e1c3585127823a19148935467862602e28a0c6e50dae1b8c36e91e3228207a40f59466a8db0bd4179813122f5060e378810d09f2060aa33d46705f151ae41e8a1ca8d311f425b545b8dda516a891c1af2245516e0e5945aa8cf06bc1ab54658902106c274546382ce0dfc1458352a8c318ec429545f83ce07ac179545d8b82182aa2dc37b28b5060e0e285210ffe1ff439c86790306051aa2dc4f90c521afe35f85208fcb1f9440754598afe16aaa2bc3e12891346e2f38d1aa8ab51342a95453862637caa28c4812261513e0b9838a9be7073c086836f1be551361db83b30965188e0f583b70c46154aa25c30927310a3e14792688d7304cc25c466988fa46aa332c6690d721992a24c47d0965511e23e9132a373078429546bf8ffe1ff441e88250cc61afc8dc544581260912a21c7312615510608f9292a87f03dc5c85127a24e198aa1ec6f70a4950ee1459142a87304d417c51fb8a2a47eaa1bc123094d50d637b8b42966312fc5985433809e115aa18c08d02e950be0d284eca7db4fb46204d3f83b634fa8f7c4f906ee47baa16c1af05f150ae08e918ea45b0d9c916540d86da4af2254c64309511cdea06873685b71ddc16d5429870a1abaa13c579257d470602091c1272d50961a381c0a847130c5f754218c8a0c3c333541f879218f42b8541d8c7a0f342b8541b826a0bdaa0cc03103e9505e00d8078a82b0e0c3585413805200c473b53778afa4ddaa08c1a70971503e0d39120a81b1dcc16d4ee19dc20ab477453ef82024fba94fc7e50f191d060af8741253d327e19d82cc830f061c0c88188830706640c14c99993e295c25f8c98a81728645f18321183d284e1918a12a813015410b5293839e4a4aa03c08d27a1501621b80aea807272c0868a5ea803172c61053ff897e30ca9fec17306ad4fee02c917aa317462c03553cf80aa4f3a9fcc5cb16414fde2bd8d890d6b1ad42ce53f5839e4fce1d193f197be199a9f7c33d05394fb62618c46a7d307442618645023a1bdc9f453eb88f6123a9f4c5250ffe4f9e39c8777107a463c0a382af0cc54f9637686290cc54f8e009801900f947ae322811d23d54f8637b81d109861492507c011141d4f7e19d8cc8a7b700449d553d1831602aa9e7c2e3042d4ebe260926ca57b075c95e53ab811a062c0595207a40e14929cfc147033205fa8f7d1ef22d21fa295ec6ff257a1fa28e0d1c100c94e6e07f848a87af0f5c29253998c8a199a9c5c3ff009e4b724f8c9f10a494e1e0b38352a6ff023c05753558ee64d529bec2df26f303f414d460f8c1e01929bac033015d4dce30480f5050d4db69ba83c2a6bf2c0c1be8a5ca6b703d488e53559076198a6eac3af1ba932de2ad8cb6a6a313049c552e78a124b9a96ac1eb25a933a62ac8ce8a697155c9cc5347805a4d429a1c22d26d94cae1599386a61b1bbc9865213864a484a92ec1d324b9444e1ce91129b3f04046cf488b8396222a652c4f51949) (q (ReplayFast.packedGroup 6 0x56062dc8416a71f15ec01f8799271e4414970557f932a306c2308c149a73026c69c557980b255e299ad3350a5155f60f08528aaf70e1435950ef802e00840574219a1de0862abcc58f07e955de32684b8a55f0d0c95755758a8a14f42d755738c3a0a62ab8c61f0c361ba2ab7d3492966119aab6c585042d55ae50c899500be2c12a59c7bf0f39184e30a86130dd151960e986f929660e9a87fc68128c9361633f83569b07074c405c37521f118360e9835d21f117c66c28d83038111e637f81d7074e1e3c41e86430cce1e4c4018525023e43fc19086430dfe075c282839108be17c46b583a70f1e1e2c39c87d31016349425493230c1a134407b804108f143fe19090fea22b1e3c3c987d3100612a4a389397222a204aab4c6c10d39487e18e921e81c7074c07155678c861304333556587c245acab1c1b708b5038e99680e2a43f017c87fd30b243e4842254c11f098212a256fc6fb15bd36a637b83151b52287287ac3e125e52b7e0ea84650a49135e1909210894f175c1cb85070f1e1e4c3c587d3262e202c26b84a6917b22f406685df22364b5c28981db014e2b7c28985df2aca1c04301919700c12b7e370858b15be43d48b781c12ac643fa56fc7010a7a16bc30148bd819a4b5c1d985df2236144c380927303b60f841f186030b4e0ffc1fd826d259a029c04e80a3259246f40309565117a15342a7865322062b7a45ec64107aa43d48b781c121fe046c238861b000e22f432982e7025222244a394faaacb1c0442586e90cfa45ba45ec8b511660d7445a88bd11824ba4a3b84aaaac712bc02b83f6a9230fc4a4895618b161ba2aafc1e704d54ace95982f8994312646508490aabb074c87c555ba8ea43e2897d32d01c1043e01681f5225e043aaacc1d30cc9555e0298454aaa7554c5af837516f1554e1b6837917e153f61db8490a97701ec024804f08b54cf6231933c80a70fdc029911aa7e3013c03d4775863e53f20c9d3f1074d06460c981910ee90b663c7878b0eee1df4a5d82d8a5df1b5c3658602a49b16942d380b48ecb18ec359425982520cc20cdc35d04661bf42e9876504b206540cd92ee8ecb1d943b1877f0f160ce40c8924caa5f4bac9745239808a003a08cc6fd24720e82089c119000a044aa6dcb4109ee299aa34c02707854e1e37b9386a8a319fca6d54498c9251a2a15c30f2855506e32494488ed700a43b5428f8c960a3a9fdc68128a10a4e34182928cd3192433452f98ca2506a966c58f27f54a8634292f88b670e0c2d944d38a0e134a003c3b3000d1f4625e87d097730e749664b9b97364a825d2c5eb0bbe09c2571cae317722e945fe4bb9860a0c7c5dc4ba5861a2e925d1d52f2aa60c3418f8ba2aaab41a410f8f6caaa72ecc1828beeaaa3310461d84f5154d5456114821b1f39251ea8a9551128e2ff2aa8c31f06462822aa7d05d043e3daa8aac5cd22aa0eeaaa6c5cd0f7a2072aa5c21b1f29251e18e8a32912309347f448899112251c44848899112223c26089449113130c25e8888932f19dc4cb5549845e1d6e3ad878e885716fc21555479f02087c851547da8fa44caaa2c45f124d550e59f8b2d09822752aa0c3e12311322e2608c8aaa7f425c10f8f7aaa7b3de410f9090aa770134a865539835e13b2272c09909ca05d2a9bc569270554d6852821f1f0554ce7c2821f215954c65f18d6b18353e8618f8a529cd739ac115821d1f4116262c48212aa3f547ca6852359ef608747574b8b823a051c91a8b8a98133024606552f95e62c441848ae096632bcc5888321139514d629a84c3166154b61268fc0aa570b1417c4ae3963e2bd41848ae2aa5354a4113821b1cdd54a6751821d1ee539a6769821f1cd1549e7cb821d1d95549658e8b1b08be2c52a91c11f09493e96a918fa5043a3b6aa91c22b043e39ba5e4cb07161a117c5874a8b95162f22a90c37314d1547e91294c88bf717ec926551d83ae072c52e5039a072288aa67d4cf183917ee91285faa6f702249bd4e6b9cd6087c76b551b807e183aa89d513065d546658b84bf1399545e43e88bd097e2302a8ac9cd163e0c8457a551385ba0b3aa88d24f1d45542ea88950b0452086c736550baa163a82a88c227045608747b8550f8aba158c2b490b6aa1b16248bd550b843e3972a84c21f257d541e7b9824d1e9553b610e94ecaa0b1824318550380160f02a80ce85043e396aa7fd4ff1d66087c72f54ff843a08ac7bf47af8f5e1052a75c21d29d553f62cb8664a9f73a7410e8f6ca9bb0d7ca6e54f996222c3425e8b08a9eb53e411394f4a9f33dac10e8e9aa9ef0cbc1619438a9df178c8b794a6817753bc05d54f58436399aa5fd4bf183d53ce5888b0d0986272aa78d473065d3d6e115821d1eb553be115821d1f2927d618489f4a9db00fc38b54eb807e53a62b1871780521c5c0fa54e79fbe092c83c518b907e00ac8c554e584964262a71c041007e3e328c9c02f232553862b181f480d700a403554df849a3d6a94aceb5214641e40159277252a1daa5e4cbc9152d493e1268e72937f09347db49b5937e26d2917c6fd245e493a5e4c367179153760ae8e46974f0c3c5d354db87020d52893c30f224d4b6e0e7832129a126d64da92da8ccb1be433283a6a9b31b3c9104a8d86e60d7454654d7802e00840594c3583ae073c4474bbf986a2efc19089faa99b) (ReplayFast.packedGroup 6 0x24e42848c790c92195420c846d08f60f2c65583fb19ab389c66a8e1b1b8234126f6c16d004937a632a85050a1614249f58c789bb7142c282850918f2192432a846d27d6142c282893b1272142463c83fd006a32ae23d941b260212d436a864d035e04cc2a9842909e119262858505184e1954324847b1955356e2ef857e8c9314242828c310caa1b1c32486dd0dae113c99984b68c93192432a81b72236106c3fbc5051835192636383eb076619542368505096e1b54324845122361094492855288a306c422884f08d8f12d425981b70dba116a32ac5050a0e19544a5850b19021424646894d0d8e11b46ad87f728ae558c25a4d5b8caa141c2828c388cab14242838d5b0d8e373432a848e9b9b14242838c589b4b4a9c1d14d5b9b4a1b1c6a8c4b718ef069c29446c78a0e14246a88dcd0d8e4b1c64946c79aa214242838dcd180e106403e86c7032e149c3828c8f17262b041bb8c770d2a531263bcd511ab6149c382846d18ee10642d58e349b9b142c6ad8d511b620f842839265189d36c629481a709723696366852698ef363c89086cf0a16141c9328c7723ae0f9c0db845b189d31de2a385450a16141c2848c7709160f8c00f843108a9363e28585070a12069c0d491d718ee0f8c2f3845a9ab735442368d8f1ab6149c29486cd0d9e069c1db850b0a0e14246178c25124611f425c911b07d6342a6c7c1a90a51356e2838c189aa3141c2828c390a0a141c4a5850b1902142464683b708da1fdca2b8d4d88b606dc631957722d61b7432484551a1710742a94d01836e12ea2fec45508ae1b5c2fe498389d213ac36b89828d031a043428552999f177c88d4cc3819a116a655c5090a0a30c23f8c6dd089e12ea3f0c5810c92154a3eec25d2599106603e84190bea142c2828ccf1c4601f4ace841980fa10642ac8cab1b75106671687e100fa142c283850519861f643ee91170f7e1fc423480db006e10d46fb8e39083213f46a881770101336e06a802498fb142c2848c7c8f531efc3d447e19c5a3404236807d0a12141432b84c50fb21e949b48ddb0fc2336c1fe93588fc301f428485050cae13143f087532b22342a680cdbb00fa1564655cd0b005e4e9c71644198a16141c04485bd08311fde28585070a12141464683e119011f0e15b8ce889ff561caca8dfa88db1fdc03e84ff195615546a685f51b4a363c6ad80370a1614146f680911a021d443e1906308d934063b582bf1a0136b629885cc9b4b142c282958708ce1ec63de87b09b1f17d428585050d2a119c3de87c3103a20642e6853104564d2a6adc5f50a16141421a84670f761f0488b87f32b0e37ec6f64cab89fe01f43fb8d4d0bea142c2828cab199f119c3e087df198532ae2b68d4d0bea333c6ad850b0a0a119c65587bb07fa1e949b48dcc9ab7142c282843508ce37a43dd91172b0d35367168cc30fb21f843d2875326d2376c6858037057e1dac66d87ed81da1fb2655c50b0a0a564a3f7c0350fdb0ff49f847b588a2522227fc7f70ada38fc03e850b0a0e141401b87ed086a38d46f886952b0e1ed43d887f30f7a13fc234817701b609340408d4c8fdb1fdc01b856d1c7e01f42838505195605dc71a86950fde13fc04180910fda37c4678d1172b011fbe28585070a0a1a5427f87ef0f7a418c2344cab8fee00dc2b68e3f0a16141c28280b3010602446f885b908321ec43de8cab08d1330e28485051ab51fdeac6807d1b7636c434a850b0a0e14143fb8da5086e561c3da87b10fe61ef427f846902ee32ae06d80b08fef0244ac6807d1b5a330c07680331b6236ec34a8cab0a86150428385030a0a363c97293d101d605dc90484ff19e200943fb802d057e03cc9d14d8f9b7609446c74dad80fa56346d88dbb0a1214146d68dfb0fde1f6c263813f19e1567e04880aeab3b142c28285f508ce1f043f98dfaa74f14242828657274e0f0aac8c2bf0ed54e9e9d384c4ab1b563490c956eab1b036c2aa850b0a0a11a4a5983baab17181c283850908e5392602691b69bf7141c2828dfa9c8702440124e31811e00926fdc69509f5377e26380410fb21e941ed4dc18a12141409f84c72b2e1f1c3ec4d118fbe1eaa66ec08b0122446a03ed59d1b8201f466e8d111c8638c43dd87a5222e4da46ef8e492b0e37ec21a822b0a1614245828b1507c22c5aac3c50b0a0e16e42094e319a22561c7214d3580ca1c7c3e24d11ab3a37042b68d1100fa3374013850b0a0a562c3d687a90e3e1efc23385ed0b62477c1fd8d351c62377c09f821d2711562e03e8cdd2b3a370428585092b2256746e0856d0a1247942d78d350b061d546ef407dab3a37042848505006a567c3dd87c10f4a1f7cac5958d1c86100403e558dab3e1eec3d2958b0f821f7cace8dc1006a142428293691bbe0ff403ed58d00f94da6285850926d1567eace8dc10a16141423385ed2b0e390c20085b0ab3b344428585090a0a38c43cb87990f3e1e6c3d287df0f7a131c2348139027e3374ac580db006601daacdc7df098d56661148a468ed31da4acbc5070a1203dc23a5595a22e1fb2ac8c3fb2b21561e28585052b0d564e60e8c1518361c148b855919bbe563e02083daab13142c2829588ab1b04e42638e30ab17142c2848039009e0f6c6ef5589a69252cc234556f8a161414ab7558788ce17d47245585843a2102ac1c6110509))))) (q (q (q (ReplayFast.packedGroup 6 0x4c9a16cc08f057e00b49e58def075a06842b393c50676386412382410b6a151412e8d2b076e20243958749226a07d40bb821d05b10ede288851302ae15f40078dd107f60fc219acdb3066a4f5c6b443359a0638f415f802d03220b5c0d086d90da238ec35583bf0f321e8c3b38735050e2014199817707150b669938cd285af36741288e3a84fb093471d419181ee03d40c841a18c12181c0c8cd69278a386208cc6f30b9655a408c40ad886a00dc0564121860609f433986ed0c520edc424869d02421e041268334824318a433986ed04fa0c0c1db88490d3a1a7c322883b0cc2155c3b78d21005a0b640c8884505420b4c3bb82d72856463c10f857b02360684090877b0bde106457e832923aa272220cc4f9022252dc2ce4191860609f40c843b78ee61df4a5e436195be45a4a6841bd873a17a4374419d8592054a0cbc2c7228505162c183f080fb067403e8197028a14a40d2848d0379065e1b081458a160514283819d180601f431286c3032e1af4abe8b930a4e28e455e87050e0632146418419190d0d860ce83b708a606940f083610379114e294819c876f0674294819d034a06f4284819d172605142858abb091201f41db856b028a142c0ce8b93153e100c206804f0a86150429386cb090213ba1dbc19d172605142858509076e14a422981a703c20d8455d91d7153d0d8623d819d258e051403e86250d86142c0cb86bd0a12300463f8a3706ee149c63e870506420d8463d43b7833a01f41db86150c2e50bc29443b7833a0514285850908a60edc23d8936876f14242858145033a114c1db8529034a1a042a9847b09de108462644538a5206940dec4ed0d96149a0cec1bd028a142c2838505190224ec49c850918f2119c0ce83e70d020fa423d8453079613b432ac1711bd912060198e4288cf142c2828145184e14140a2850b037a24ec49c850918f2141c6408453079632aa229c1450a16141c2828c810a1231e423d849088a304ac8c6429388f613aa0dec50b0a0a05142838c8100fa15bc2b5819d037a314421182931c7236ecac4934901b61e7c3f9845102ee13f2149c07d0ade15ac14985f51c6a36d49a4879f0fe6141428385cb09f50a4e0de81450a16141c2828c8100fa15bc6288423033a24ec49c850918f2322423387bb0f4a0a4c054845322621224012803907d20f6cab78da088a71b2c36b87f688a34b9420642938ad615bc993840c837b01f42b781450a16141421b8c50833b05142858505184d05160de829308da06740a2850508a2106c60d4451837a2d740a24293828a06f45bb85090a0a316c0cec14523fa06f438187050a1206741498c5d17ea318403e86250d86065c35e85092afa2e4c5158aaf08330c841bb836188a64f0c9114293833a05148fe850918bd06760a28481037905160de8507052605140ce83612afa31da1b0c2fb06c211b450f832117d106762828507037a30e428385050a1211b46464145837a141c2848505028a32342368c38828b141c284819d185e0a4c28481bd0e0a141c0ce8c8f180e114c03e81450ad638fc2cb8b2a828b14242838941128606f40a286cf1b9a14a46c78d0b266906760de807d0a0e067435e846d17d2114420c445380fa189436281970d7a17d432a44518c7a2dc45c9957d15464c4c50f4419837a11b428389230d9a51340a286cf08a24cd4294841d035210642a94451837a141c2368c1886c304ac8ea42938526141c2848c90852706f4283846d187905160de84530e0611444a6957d0a12141c6488c07192601f431286c5032e1af45208c77130605142c9866110861e5497e8845171e0ddc1b08ac105262f720a2c5090a0e324c03e8197034218dc6e68b93171e0f1456092fd081a04340a2878e930714242838c2e929b06f4229807d0c2e1b346a8445388a201f430b81bd0d9e1b3428385090a0a3234229864888a301f430b81bd0d9e1b2c228841b09da06940d785290a121414a248c5a8fe32a94510810d16e5114622a845122351926680845a837b336c29385070a0a06f42298cdb00fa192430b86c68c93149c0de85070a0a30e428385270a0a06f44a6894b19b6192468d8d4c8c9301f428385050ade15ac2018c3888a70f8461c41bd99b606f423d8982837b336c293841b0c9206c42298b9f0379192620d8cdb0a4e1fc436b864908b51fc620d8cdb0a4e141423d84ed035e1fc422d83e11835336e29385050a12141c646807d19b6106c4c1848d086d336e29385090a0a316a66ac6810aa610942774c778a0e1424603832114812f7e30a8617226125160b9868906a5062618981888fef15ac3014655874e12ee5ef8660837b06f40db85030dd212ec324c3e10fed12ee25d84e308a910662f383eb08b501f603e8527083201f432a84818d9a31dc971446d8d9e1b34ab244198a16142420c8c2324ca313220cc41900fa1954236850923fa4764293852916ba06940d4842522da116c496855307c6305a20cc07d0d9e149a03ec4991a0a192432a846d0a1214141d8807d08320f841f28945090612041e580251a36109c068911a88330ec4284850508f6251424184810796346c2fe845b084e336a03ec5090a0a3414324841900fa34b466a83fb0d8e0f1462d4d2d8a1614241fe840125e6374c70d958b0f921e9c1ec87550ae649d46964d059bd2376c28585051276) (ReplayFast.packedGroup 6 0x23360db826a915f074c4a148998196536434e452b8bc209ac0d4852a90cb035c2f5869c8d3f234443288af1196226434f88c99df20e2a44cc0170042232c05588c9119a4a5c46b8df7002e008446580ab252e235c44c88af119223340f58ca511aa19f477c83870c761aac16682fb11a5232e053826e90cb23340eb81c911ae2e4c44c469f91ba235446688c91196172c46c869f1076226234fc8d5119a1bcc46480a725be219446b955d09e61e34412869f119e189493248cb919a1bcc46487411132029c95484f311ae4b7c13a48af84de079c46488cb049a3e0407688af1d69232e13788c903d2079c7a680ed1cea22be10e88ae919323341ae837506da232c46e88db119136763778d9c9f073e0c10e8eb69df305cc77c48d3a52e235c38088d911a622ba46dc1eb03d20e048f448d38cfa1b3c46d86a511a6469e20d8b5aa28f179413546b78df2038a352c597228d1a8e35286b70d451afe26186bea31f0a541ab47838dee4e623b0c5eb291d19de0b086770672094c3b08782a2d35154636515d8ad253b28a3c1d708be1744521513784ba09c289acc45154a13dc61c4d05a4c6341493f51158af6157410f859ea0c700bc9db83c2a0c300d403d50058de64e941d04fdb86e22ae27ced4d312493be60f581e90d120d5a721c0d7019a09ba71fc46d22e1290e37e8a429c7b451c8354e3b83aa11948f349ef8e4a1e441cf466f8dfe27ba336c6f10a4114e6337866d0a71198e32283090cc538e62cb93f29c6b073ca684e31849a439a4f7c9ef295d38b60e892069c57075c18a87869c4f1bdc4454e25862e0c8c05c4e2389f2474270dc31f23dd38661bf92d2928717444a14e0986ee20ea6fbc6790f1a4ba26f8c6f307411a7e33886f30d3d37be0a083c09bdb468c1de4de984da01ea6edc1b50dd1374e076915b25c937463d093489b9b15a4a0c4dbb9fb609348594db582ce0d3a6d9d13709d1368614582f305e21b544244d9f843a3e72560c57d26ad2af65608abc8e531bd405f84630ba2165c3944d9d8b964cea1d8c3b129f9363e0d781a7031d361e6c3909f049a3f3a6c3c24b04a240126b4c5df08a935460ec818e9a9b3c4c78d84cf1e2d34866908b1a993f327c1684d4b83b24bea6a4d0610562425269dcb7309862782696d4b308d534ae8f78a5e9a4329848f78b209a170a2c1984d058b1619449b34d0389860474187930a9a031f4c2544cdb86362b32669c65128f9324e1749424992314f49c24c8f820a44ca646c47f09211cc615995368127024c04a85c88293047c25f81490e621292644c47f092914d629a9542990f2c6c4e684c3163d0ece0f4804f076600cc7184c8587f215142194c8387660f9ca23855299032fe425e8bf498ff130c4eb40c7819a031c2174c7d8af64db263dc4bd0646047ca2184a898ef177ca554c5f819a333a608c1cb09ea148a603c58517b92d6638585ab20d1030e23080bf01850c361868b5898070754a1e4bdd825250225cfd20302252e3e328943896bb0f846614b2b843e4dda56fc09b0b8e09123d5d59b0f552b0615682bb057e3be255ecabd05560ae480f4abd9e420a9c77f4abb836e06a403981508e8313dc3a04a718bbe0fb422d4a57860e4b3a1b1d1a70c7d0d6e538835b06c62a0a520ca7f1a9209347154a398a8e14fc2d74a13817e118c92149838a224b124a6c61d053d250e23185fa92830cc48a1416d82da120c275493b84c645ea258c4b107f124e60ed818e832b0f842028435294d039612e8d3b0ff1037e06f819501c91d0e1ca811d0e85248e51786bb8d7628a2424c1af06a520ee379815f09ee391a1b2c0bf26790426084927682430d9409047af8482024ca42477b863e48423b9c77328ce28ca3b9c3150642278a07dc0fb2b051dbe1ba835d17b51c4e18f8a128e07295c18e8c108d8b151429e85aa85b310ec16c46c38a96150c2d546bd8a8a14f42d4469d83d2557a2a0d189259a4be2233c28d05e1114e2b6858307f616ba20cc21f268d10462bd859c876f073c0e989648697130c3c7883d0fa61ce419081d706c21bdc254811f2ace287490f930b0ab2010488a433582520e6c374927f05f20c941a58d9e84fb03b431041a18a22144c1fd8144832304e489240439c1206840c88cd304fa38ec20882511b3a0cd46f780430a22144c21b83b703da08741138d2b1b0e47c41648dd108762dea208c039007e48e48db8d2a876f010c6d98e3b2a6e0a840c88cd304a2367413e81a12926036c6548d03055610446b44335a79609f20c8ce3b0066010c1268d4b2796023c0769404808738240d085110a2638ec1288563049a36746a5808f066a334c01483b71ba247c4695821d007e340c0c8932b1b0e0b24712813f00ce4d3438d82ab225a35a4088833b00850ede0d08e3b049a352c04783351c8a37bc21d8d0319a6123470c8e25037614440d68513027e12740a88a36866b39146f7848d1c32144428993d322be3744712843b093a0f1461141a1834209f613e8d4a85b31ebc9a442d781da09e20d0ce3d1a060afc0c882d7279637bc1d681a10ace023c19a82d91ad210643b38a17050e15cc1db83330e2634aa20cc08f057e00b42b3872b0e9207d422984190ff234aa229c567057e00b43a481f50e56023c0c88545083234ac12e927519a62ba47124419805a064410e8cd322ba)) (q (ReplayFast.packedGroup 6 0x240c1eb86a111fe21e4379883b11320954053886b04ea497496f890910ee1184482927b120120ee35083d704aa20ec43088cb1205218641d83d704aa09bc42ac89907ae08cc43c80ed014e215442f88b8907720ec1268021002e02ac350889910d920ee44c81e91f9d1a8644c887903d607a477c834f10c6059c43086a111ee20ec44d46a1919e07ac0f483510d960d3c0b38ef910f21a84910884f914a13e445646a183d607a41a7816707ae218443c86f302b60d44335889903ce391c350889703f221c2350c6f30d42213c3ca83a1061222aa467c1eb03d20d3c0b38936914b229427988a6915b13dc4a5486183d2218c477889903ce21841eb81f91169226643c81eb03d20dd41be88d51b6a227a43cc1eb03d2247443c835d06e624346da88ac90f3226443c83d703d2231c46781f911fa218c486823311a7217c0768e74919f079c0f4886091330f5c12a93c0911f30d448b81d1110122261eb825504dd21de48684f3120d20060f581e721f20e8497481cf05f62304400888e90eb0f5c439c25504e121c61268f4c90df093c7ad486d87ae079c0f48f811fa603b41198eb5043a22ca431c1eb03ce07a41a8834f0daa50b2430cf4d049a3e0242fc1e703d208747a6485587ae07a41b482331ce920ce12a915090030c148f088f88d3f5454aaa469d8aa207ac2a1854f03ce152c5c7869d064a222234ec1eb03ce2e3c2a885430a9e152c8f088888a5718ecabd43d78d3e0f5c295869d1066200423088629067219413688bb08be230a34ec52b07ae1a7c419886304da032c34e88b51186173c36786d703ae2154459835d0bf6172c45c80a7118e5184a3748559df2234c46b88bf06b2225c27a9298906720cc1eb88b4906720cc34f83d70a56200405f86ff06ba266a419c3d70d3e20cc1ac88d3116520ce34f83d70a56200405f86ff1335200643288ba8a570f5c29588c087af14ac34f81eb03ce07a444c85e104d602dc0d881b710660f5c400891703a60384392879111e6254c6c2890906ba0e7c17d830505e223e2400c3d710661a7c44c880104da008400b80ab03ce07a42f0826b0dfe02dc0d481b113360d640c748018d3e22640f3826d03d2178413581b1035220cc1eb81b70a5621940108017122243bc05592b50e4a200442a885f10c22472433d0db049a3fe2430c911256a1c944008861003a00842a7801700f6100421b891b0866300c25e9247122521868c6888127c2246a42fc68d0de2329ca3889151df2217c8c6893f22ca1b54971485f803a005c03d80770802063c24c819d071121560f381e9002e008413680ab21de178413581b1003a02ec4a1860300f601dc46783291aa20b2493243d790661a7c44c85e104da14ac432887510da215443c870103ae00842a780170c0643bc055859310de21dc18f83d710e6491c1e2910e90ab09b44368375253213e4438886110aa21ba419c69f113209b4295883310ea09b44378871127a21560f381e90bc209ac0db8867231a079c136886d10ee0c7c908878f107a178442f88550b26542c30188cf065d24f613689378042005c055486783ce09b40f485e104d606dc0d481b1003a005c03b81ed10ce35440ce926490d30e146a848558dfe07ac0f39567098621cca258b8f10d120ce0f381e90d3e22642f0826b036e06a40d880b70a5621940f58833122e215447989531b0a24244a886f90c19215634f88651132079c2f081e904d602dc0d481b7106614ac48b81d30f261c9c42a888f00be037242ac69f10ca22640f385e103d209ac05b81a9036e20cc42a815091bb36141c3485591321a7c0f381e90a56245c0e985e104d606dc0d481b1016e09b400e801700ba01dc42a818f02a60d6417d89ef01b9215634f81e703d214ac48b81d30bc209ac05b88dd114e2154392879121f21be44a848f38de6360a419c461125624444908833127a01740ea877b0f261c9c06e48878e02180a419c9110dfe07ac0f38833171e0bc417c893705f61904908893d0f1e12f441e86670b264a8a419c91111e620cc0a88886906720cc3c7873900be340c49e489991324764295869f125e43bc4988865125617440f3890f23aa075c17d80ed1486164c05d51d98a561a7c432892f1256117c49851d783ce549a8eac1e712af03b4a7a49439286079caa781e72a95250e0f385930452553a49fc917110212fc48940e3817e038a48cc3c50805226644c82789217118494c48998a56226477c8943127e253c05388a992321bfc4ab890b115213e4a6e493f8d3e476477c91d5014e0e2c34f80cb0d3a173c295886503ce172c076891d127e254c45694ff08be164c91751d5a3ae47548ecc0a711b9475e77c80a7071547560f38f81043a03b475a4df7a99248949d4494391321a7c065869d28c23be436b86cf0d62029c1c348d783d607a495648998d3e00842a78865086610dc05388dd01da032c34e81eb0a86079c2a581e9078a16b4a8594ff113251841c3832911ae361244cc6d70dba15440f5802303ce07a41c6838b05920d5c24991a929ee122a295c69f113214aa46ec35911a6236c44f836711fd236e1ae8373113923660e994d091af07ac0f381e9035e06c495948d5923a0da447f452b8d3e14ac13c48d383d607a41a7835103621b5c34e452b83ce07a429548d183524482467c1eb03ce07a436686cf05f2) (q (ReplayFast.packedGroup 6 0x9c5f049038b0e5582480c4850c32041a47fc16901522e6a240c31527ca4d021d8c3b1090123f61d88cd48d030ec434048fb876232aa3f0c3b10fc119561d8865491f30ec48bf48f787624b4247ac3b1252123be1d8924c91db0ec4a6148e18762520246fc3b11a3501b61d8806c91370ec499b489587624c82447c3b125ed22361d891b491070ec45cb488187624b5243fc3b1250d21ae1d891e2816b0ec405a48638762440a42dc3b1220104ce1d88132804b0ec401245538762154a351d2a50d45213e0f6827f84fe02e22a5c1eb03ce0afc1558f648a8707ac0f38ee085b7106c42f4237897a532a0fdc21f21bd07c649095451249005e350835907ae09540fd82370542222442d82fb05920c9413882db01da005c0fc884f11f623bc37c83a10f1a1d7c129821d1105005e0108017016604e41eb81eb0a86079c2a581e910c608cc7a48edf10fe07c42d791f71119218e0f581e703d207bc435824d10c521ae0f581e71dce3d8c8cc8fa690c73d2476f91991ebd216e44480ed1101213e35083d7046623b442d837f1df2226c47b8e0911dd08de0f681fb03d6079c11b91e111be213c470423783d207ac35083d704aa09bc13882db070e0e346c281af03f6077c2a1854b046e16bc03a815086171584892423787621a841eb825504de09c416d8387071a1c042a885430c06450419441fb911207ec19883d704aa1a840f581e904e20b6c1c3838d1df208dc6c292970616056c42788f7113623e442ec4f51a2d216e35088ed070223f23a3c0f50c121d1a11bc3d704aa07ac0f3854b03d2218a0fdc3d704aa09bc0f882a107ae095435081eb0042079c0f4801701da2204164827105b602cc43588831d1e3b747378e871cae217430481fb03f208dc11980f5171e216c3a3488387ae07ac0f381e9049a396c7388e4d1d1207e407a8609223a1d9c41688591d0521761eb855103d6008c0f381e91d1e3b747378e871cae18240fd8237046603d43a38dd510ba3b3c77c848a90d707c415083d703ce08744418233049a21ac773813f1f3d220e0f381e91dbe3d5c0f381e903d63d2409f91f7110622361e28f4e9103079c0f49529049a220410e82272a0d22060f381e91ce6086c72d487f83ce07a443dcf5b2a0121ae350835910fe21ec44083811df2072444a888d09ee4aa2431c2f128da06bc36a8356909f0f5c0f381e903f20c14a83430b87ae079c0f488ef110207e418595068ec71ef423543a3971e0cba16dc0ed05b506ce0d98dda85b71d8c053886b0d42223c431835903ce0b6ca858e6b1f4a0bec28f851d121e24d41d186950f1e20f4228884e911f079c47a82db2a160bec350835910c607ac1978b8f11fe4b5c053886b07aa4b7c735851d121e223c1d1878f110a24cc680892c91ff079ca8581eb065e2e3c00e854b07f2102a47ac0a7123d23c61b48d9c8d4b0c7c35248e586ea37c2471c221271d236e33e86aa86c3075c1b048978df2225a46bc16b231d235637f94ae8963162c25848d381aa29c2467c55d2b310ede0eb83b6815b02440564467825a119a465c08f255d01f603e8cf8917f01f46d348bd80fa3332459c07d1c1522b603e8e06915701f470848a980fa378a453c07d1bfd229603e8e14914701f46e3489f80fa380a069c3b104aa0f5c069489d872a47aa181c30327cd2266a778cc2912f0c846f94189839e062243cc32127e9060e1bd818290ef0e549734875838a4582439c6f9289521b618d93e89003150c2a585ae8d3b093474042db814e21b4435859310c6076c350835905b60554228815105f604a434e851f121e23d4499469d9da238c440042db921e1d8c28a86a106b20f5c34e88f1126607e432282db0236463234ec6a103d6079c34e8129256e21c636a82f890db21ac2c986a106b221b4974878f107a029c0eb86ff0d420d640f581e7110a24cc4a384c3130e559c4788b8f125921b6053890e90d7029c939892e90c7029c01081e703d2457c8eb824d10773d5410e8e7c85b74ba418282db0f1d1d8e1eb8763046622240f585b3014e240a3b1c3d704aa09bc3509273117a0e140f686a106b20f5c47288e12a5e238a350c3d704aa218c43582330d4220ec13746a18ec61a8494e88c107ae21ac11981e910c63f2c7e785171f9921ae4448763014e07ac0f486a123d2240a431c7630d42222405381eb03d247a4481835d121d2186497845f1255217e066911a90ab1bec71d47638ec624dc939887484b74ba48be825a909f24b450e89328ec71d8c0108017109e093405581eb03d21a848f4886c909f07ac0f486a123d20f5c119889d06e623fa400c1e703d208747ac476383d607a435091e90ec623fc46d893703d207ac35091e9107622ca3b1c80106ce24dc1eb825504e220ec45a88c125d249043c588bf0ec64b0445d9233117120ee0f488d2900324dc45383d710e607ac0f486a123d20f5c2a181e70a96227c46d92e91e9a1e2c3b188972582087c42f88a31fa239d496b83ff0b5d1a861eb825504de078c42a883b0d4221e41eb884f10c608cc400886090c7227427c8908909f227c27c8916900321e442a883b109e218c35088991001218e42a94d690c32154350889910f207a47e985cb1152253a400c3d70de620043c587630efa4b049198905264a228a42ac3d710aa0954465485590c2215487748618d42) (ReplayFast.packedGroup 6 0x48e36c86d10a1a066c1c78b812776066c286838f17021abc1ac84a7278a11c42878c630a2631442888c5b0a0619dc637837f0ce22fe45ec86f302c20d2c5178c6d0c8611142528325176e2394091878f0f261e2c3e98789267e12ac22184e0894b06ec0d68152888b06ec28686df05f60c24252434b872214342878c630ce2144c628851118b606ec28186df023e0d2c0e78445108a0bec18384a585ea2eda222c78f0f261f4c3c481a3094a111427046af835a06d4357818f0ced1abe36c86d1147d129e253819b0a1a0e3c9de8b80894f066c286838f1702143c63181bb035a06d436f85130cee063c5fc918309260b1c1648c6d05ea2edc1848d7b1b010e3e286819b14c50d2e09c85110a1a4c0a0cdc50f0696066c655838f18ca25fc3578d1b13fe074408f84bf0a1e1bfc1899453156250341b684610fd225b455b826d0c86129c53746af86960e3c2878c6512fe047c25f86771956066c36c86d10a1a18ec4da86af06b227fc3b987e9257a1e3c3c984610e72051c5278ab1134e05e498b826d16a9293e1a58cab0db219dc368863b0d5e0d6428789ff071e31944bf84bf03361dcc95e8461070213d4543896d248209b453749ff99322a4a4bfca4f13711dce287831d163213d4530434b98ca143c1a587730cea2fdc18e8c568ee70d2c6328ccd06371dcc5fe8a0906362d821a5c1ad036a0d2c4bf89ff195925fe1a5897f01712df66f584cf1c2d25fe1a581ed163d0d2e1a5851118ca143469186f70336143c2898b19162a2c5c4e68c570c86047c0e88ccd15a22bd41b6940d0fd247ec253826d158d0d2e0cd8c6519a60d2c0eb85110a1a348c37b81ad0a1e3864666876f277e19d44a5864304564fca1a5c1d70a22143469186f70a1e144c0f6921116fa2dfc5bd89e30c86047c1a584a712fd334e2878bf7199a07b45b04ccd8db21b44a144b498c6a154a140c03f0501137e01984df00f525fe5a4826d12fd31960cd86e303761b4428881ad0a1e05440768ca9194246cc3014bf797ee13cc5ff4c57964213cc58c4c4f803201ea5dec31f14c119d633a8a2c96af074418d878694c707b458d46778a1a143c268c23718de318c27b8ab2846f31a455c84f31561066e0dd850d0a2206b40cd8d0d046e316c1268ce5011e457c67f815121ed08de0cd823709a2066c2878cab199a33ea268c6d90da21ac43558d0d0706143c289918319ee0934672808f0482457c12e8cb319c208742688cfd099e2c62268c08f03d2328c67f8c65195108de0cd8d0d0a1a143c28991ad2322172c6a78c568337143c28991830dc606fc2868511035a06d411b93c509a246b4531919118de31446318df909ee19c4559818f06b2313c5c08e1917f22f640cd867716ae08c4709826b08762ef2627c2ab1add298e286850f046e13448d693c514c6265c287823709a231a49df850d235a145c25f8d8303762ae46108a35271a4632531d3bf14c6313c25e8cad995a13cc63a4cad8a1e319a627c50f18d2144c65684f30b96313c725845f0d32532c5fb4cad835a06d42898c571572117c0c7835929962ffa634c4f509f231a2531c48d194603cc00f8023049232a463281771c5e36bc7928a63077d13469e286d90da2144c35586b119460d6431d801f00460924654838309a231944cb8b6119a6532a632c50d0a223194981887f182d319628690f7097a21fc60f49978556359a268c50d0a22140c287851318b631446318c6b18da2e045fc8bd90dea17443218391062a265c1d042378a1e144c8c186d90da214342888503046e31946568df91a021aac358863b06b2361462d8c5118c631ac6368b81049a134437a85d10c860aac6a1880f1ac21dfc19d915917b13616632850f0a26460c6c285171bd53616287851323063792680c50f0a26460c2869191235a172c62b845f1bc9319611b850d0a1e144c2678c6518c6313c22f8d0118d2360e2e58e129a0314342878c630a22316436c86d10d56189431d8b7f18ce38ac5fb42378db21b4428685110a26387c68086ab0d620d6431d8d8316fa2e045b08cd3046e02e26c1c50d0a2607b4a928e009a37143428793d89a0314342878513232246b42e58c5708be380267cc2bf1c41335666a8d13055a339a66ac2bf055635ca669cb8308be2dea666c45f156a13d46324cab8a1a143c2898c4f18a213d4556417d82fa365a653c71d1209322e5a08629167d31e600884de88ef4f146ae438f88ee0e3a61ac2f705f20c9414e4a85950a2a420cbc2c9032d300e323943697c300cc4734b9799a628ee9669188943730ac2618a1a946f28ec3f3c7e7147a12f451b47e7897e1f9a51dcc79191628ea5cac18d010129ee1e28c4494e3159434a93dd077d287614f829b05864e024f7c56b178d261e53d84f71729254e23d83f692a31bcca6e425984b20be24a7c11f1c19244646d86cd1221252e2609440928705a4650493f802e22e249ec47b096924de00b88c0926b216c0a8493380ae38a2497c6fb24a121c6a31828b10c621c2496d237231924ae403879509ad24960fb91c70b0a48e2490cfab049a407248ec0d50049246e10592b2922f0dcc94c4915813a028c42d491382d23542488c47b22464b8a487d2cd08b255e2486c435012200dc91480af230224e2484c0171169241e34081748b4744840d392e28b43168c29685a0920b)))) (q (q (ReplayFast.packedGroup 6 0x446006812302221a3409d819b03fa08e40269061014e17ca11cc1bb0a1a14440d68151261238cc34a8e2e83fb003424c819b83ee1b9c36c86d1124a48e431e85ae82771444289800d23e2048c37386d90da2143c1e284991942249400d8217064a27a420241118db21b4408882c90d56048c08882c909320f341e7926505860a84006823923ca07f40078e331ace0a1c07a8835106e1ccc3a98e370ed604e464b8cd082231444289800d23e207dc09181ad036a143c0c78111247218f48f283c519421014076801f25c90446288850f293a0b3a022c6d90da21aac2f9400d82220fcc1e08045001e00346d7848d02f2373c15e8e0482230f04022800f02f2003428685110a1e4c2420c83af091a04ec0888dcb099e30e49b18c2e827704ec0cd42bd9c8a0af209dc50d0a22143c24e8c2f1862133c28b813a883306ec0d6815087e7011400783c107720ebe09185110a1e144caba8503194105e62888513028904ee7228de48223017465793cb0a310116006811119ea0f0417d81230a1a1444287851302760b14022817916e230e4617810d097e2a8c05389991c0905e609c848d0a1a1444984817a808b00341e08111008a087c0dd81ad075e05e49e9815113950ebe2878b0a82f300341e08111091a05ec0bc8dcb0337391415e8e0082f739145be4179899e00341e08111008a087c0bc849d1c8a37120bcc511161104ee246802d008a1434288850f198a04ec20c8d671aca05e40cd8d5f185e30c43aa84f5135e1eb20bcc1bb035a143c9e991f302a24f1c6b0413b891a048c1e683cf008a055c312817927a647cc09d9311027e2954240413b8aba055c28685110a1e144c4cb8cd116fa120409d94ed1872309461784610f0d05e6662802d0aba011410f81570b261b8c36f859102f6265c70b8d6702f244245c883af0c2200743a48177101217cc2da8b4882f7055c98891150902204415587a51aca18c46af4179998a06ec0da8107005a157410f850d0a1e265c70b8dcf22122e441d780470e923e7438480830049044667a800d008a0f0417d85110a1e144c3b9849119424f14079801b07e604446d793110cb90446016855d043e0eeca9b87990f460aac4cb87a5220a1cd46af93110222011c560937710261d540bc817b018a21da3b9d11510321e849a481570902124415584768edb13cc5324745805e2e7a357c2ab2705197620c8d5c822f00bc6f6811687831b7c0dd8123078a12449e282f90652144409183c50a1e328400d80f3002a12449e2800d0db206d4150863b05920d4c1e08d9104a236f21e0d34900621e8c39a83c1022e33b41288d0c878315a40d681b5031e1abc67683c102721972357c50d0a1e0d9c1be876c8cbb33b42cc86ae8c6312743aa4607909e14d22f9c50d0a1e44d42f984f509e62aaa302c50f0a2233549d08cf919f90af62868511057a10ec6f58de70a2e127461842bd8a1a143c2898c27184a145c5be42878ace0ab4a82400d801a126468686d10db21aac6898695047333fc091850d14f6145c67d41fd989614440fe81ff897a30da0fec50d1889003600685630ace392a006c02d057a048c288850f0a26003469b8e4b09264f1466a824d0cba355c1d685b9011e07f43a894e1043a337c9c5803301da378413c826f0afa49946f487450036181424541fda78a35cc07a8733022a045c0bb932719be04fc719400d801a06862388492801b0afc01686d10db21aac0068d271a664f1468c80f50c12216441688350ece1ccc143811704a20ccc0bb838b1a390036091926509320afc36886d90d560af4303821d0472003442c86050c1255d4128824d0342365c6b293df1a8d0686288850f278a122c65c801b029303b4830400d8d2a087415f82fb105a20d44188733103e07f400685370b9a17b424993c505ae32e2006c1a102460f340a4800d086a07fc2dc88090b9a15cc87641ff8a22143c3b94149805a14442878513022e38dc0bb817b027205240ff86310afa20242da85b908661dce6b093a11bcd18c69938cc683ff020c9f18709008e331a0fec2bf005a093441a8733105a1d9c34a821d01ea18249ad81171c6e07fc0fe817b02921c2404186308293143428883ab129205244aa46318a1e144c4048a170b6a16e42198d428473068415f802d129e377407a86090756011c2be86310c5e20b43b388090e120a1c11c8083142e354a318ce2f02464c4408a872b0f4a18c2303c2bf005a07d43a7874d1046207c3038695129e03d43048e2f269a4c4431746318342377421a8df913da384a303c6310a6e18244a785cd0bda16c215ec6d90da2003c697855d043e081401686ab0fca1dcc4718607057a09444a7477382460f143b9460782460f14016821f057e07d43a7874d1046207c47187e90a6e181c4a786950b9a17d45bc8d950586358a4a7c5110a1e35bc9d08e1e8fd31de43f448e3805a087c15f81f50e9e208c30493710fd3216471747e5892e4f1466a938303ea370c6de8d5d0e9e1a5430491448ee7143428894f91c651abe65f813f1b3119de5428aaa8baf32e493b8d5c8a07007c88744e18be2334409e8cfe895704fc0a08cbc894f003c91c88e324ed12969e5849f99ca09346864481805a5422222c1cf129d110e0eb84bd0c8612021c7c0c50bae096a1a5c49d0876127c21f87e509c1066e6b2849d1abd) (ReplayFast.packedGroup 6 0x8ba402d4b913191fa64d08c2d08c229ea3f2d25727411f0e04f80248f5f1ebc15982a31df51ebe78282ab201d108e21184ea8f5b0aac15990108f0f2dd45b6845f16e51dce20081488eb713e42798aa282df05bc3abc16b00491cce09681068e5f0d74a65471b8352485a387c39b02520702374c92b27c11b9e0ed84188dc7077c06581c0845f08bc3ad92108dbf11ec03846d98676453a368c0d304d51abe12e8ade8c5f015402881c0850b00b48fc879f10461e643b380f50c1218bc14389c7050903c607881c08cbb0d1c0e0462f8ad232d230ec2af26b5184e40291a323f1184606b91d28c0b500460e45f3964613cc59445f185fa2b2c05c83091599003600689328baf0034473459f801a2f822a4c00d1205146600695728a2700346a54511801a324a287c00d0f5d1436006894c837b00340de4335801a0cd2281c00d1b251386006948c89ab0034ab844ab801a184a253c00d292108660068218894b003490e44a1801a372224fc00d2395127600691a488f3003489f4477801a1872003c00d000d106600692fa81ff003407f4415801a2ee21f9c00d14f90f7600692088783003442543af801a471a16ac00d22ad0ade00686e8838300340e042a5801a55c49cd42818066166213ec4592591088e21d80411a6a11aa102c00d23762b7c2e3809b03d200dc21a916f24524dfc88f80c700e205cc0ed800725e507f629b8533082a00241ee41bf85920e320ddc32108f106d62618c0a835b31544d6846118d905f620285830b5505ee16e832e82f300a495f415796de2dcc25e80b8829f00a410e84d4824715940a74117880a04561e293028223477c17c4045805200fc10e80668087007c123400f92ca258c25e8966801b010c02281390222003c0068123040a04540a0815709264f1424c8e33022e49946b383cf056e03d430487c3105a1d9c14282d5192e12820abc00d008a0444102811502821b7c0dd923903ee0bdc007822302ae048c287855d148e0acc3a593830e1a36bc1e2848d02f6167c1878bb0822b0444102800f001a04546bb855b092212649e292391ab2087c357411582460f140228139001a06fc0dd850d0a2206b40da817c808b003409181bf0376143428881ad036a045402283c502f105f698485f0808b003408a8111001e011491c821f04fa4d1c6ac850f0a224e8424841158222081400686df03760444022923903ee0bdc007821f0aba291c159934d0ea203cc3998ca3198a05f430c81fc808b0444007855d008a0454114827d05664d1c24b938308ed09f60888204822b0114088800f0aba00346bb8d8d07761e7c41193d71ab20ab43048cd70c5d011609183c5022a01140068123078a044437186d10a1a144c6be860304f901160888205001e0acc46787510e66044c0bb8044822b003408a91cf0a1a14449848cd0808b048c1e28044829f0abc8fb4115822208140a783af07824f14088800f001a048c1e281151aee35642ad8cb4822b048c1e283af07824f14013805d0222003c140871b0e3e44b43d185d701ea0a9408a4281845a009c03385490501053e1d783c1278a06b40dd805d001a053c0138111001e06fc2868511036a4c246b385f101ea0a9408a8cb70e6636bc41a848d1c66182467443c1835a06ec02e800d029e0444091850d0a22124c6c084a71b560f149848e16875f0ebc088800f001a11c42499239044a048c1e283c1265e35da1e0c111001e03dc9a143af835a06ec02e800d029e044400786e30da2143428893091c5e180c70285f514450d8e4c384f909e629e218bc70f1c6d07f671b80f3198a0b1c14d417d9c6e044c07b817c822307f40918111078a00340dd8511035a1b7c2878317278a0bd40a98ca100360d8c1d78cf31aba05041f982d52ada347a1d7c3630a22048c08883c50a1e32840798317278a07f41d78ce705660f021d7c1fd05460eba1f9c50d0a2227ec4fb89fc878305041dec02f0eae1e5a1d7c3630a22048c08883c50a1e328407981bb001a1b7c18b93c505ea07f42b495370436089c6f78ce1243632ca1b1c511024604441e2850f1942006c0798015001a06b40dd8153062e4f140fe8daf1ace33fc152802f077a1e8c39a81150b32045a18bc12302220af61e284908473160c1fc41fd8222003409183c51aee06ec0d68ceb0f2e1e8c39a8491278a3564288850f1942006c0798015005e054c2cc800d036a06fc0dd81ad0be212ac9e64111801a144428681b5037e06ec0d6811102f305e42f84111822200340dd850d0a2206b40bcc1532611044608881791b9e34a47178cff056600b410d804707560034288850f0ac653843a48751220a1ccc56082d51ace4e8470b80f7172204543848177022e020c993413b82760c5c1888a068277272c1898af2822f06fc0dd81ad036a1382088d1e50ad6066a006c1110662003436c86e70da207f449281f72472144428991f10276048c1e2856b23be10148e482d3009a338c2f6811103ce06ec0da850f027201d4650836301e6007c480868d0aa610dc97285b5279605dc08b82390ad2418c24f42399aba0aac6794117894a044c08b82390e5e36f42978d788473044c08b872b1afe35720fec12324ca04ea0cdc56d093104ee088800d03ee048c36c86d10a1a143c09d9239092611c430286ab293d04ee09d84990ad6479209dc3cd23c9)) (q (ReplayFast.packedGroup 6 0x29525b4c227056a53a21f8c06303ee3454547826d24de46fc09885ed2aea344412680ed04a2504c68e92cd25ae004400c8955007247942b180db077e524c892879b044e04e43de846f0a2a526c1f882e5093a139c7e68a55886e4eaa1f8d49b0e15018e12682510bda2a3c68880ed2826347406d8b690b0616bc2b580631e9e3f84a7582bf1ddd018e2c180db14aa0efc68f84390f463d3496e871f00720194031822702720fc47a54b69849a09442f6957510022a3c1368d1101da504c68e80db25ae039c0778b691e9e53ac10e8b1115e62b1458386f9062a4bac1d04b698ac6093406d8a551a3e34547a88d27008210ec8928f53027245e40488433065e02944768b6928e6009268fc03f1a3d349e1268f512a0e010411394929a3f0874a494d1d9a222a3c2f680db1cee0efc3cd87bd1a3211ba68dc43309ce44f4a2743f187e20cc419782c318d9346674185171d013446076826d1a2242bc7658d19007200fc9378f969a3315a476580db1a3247948df856b05a6438c9a493930f32089c0f6876720be0b74817935b1e6934662b48ecb2a4e4e4a688ca8f01da09b4400957501b633f412685631fb234449668d13ab0a3d52688c24d04a23f2c7ec8d450ac603b467e80ef0c0217fc073826d01b64b5c7f280412726089c10e8fbb1eaa431c2c291bf24de0b942708955094251fc15b84e7086d0a16091813f0509343634685cc9a033f6467fc24d215d33f61268e7c979f093473b4a9b849a39e2547d57504da182a541c017116d0da65e78a8f15060da454d4cfba61232dc2d74003887611ac3dd87c5222e1c7c0018062962b10ec52a4ac795ea2c6c58a93b3158d33e62d385a503d218042ff91b705ca00643418240972f0e6c3288b970b8a0ada67bc2271da933d67d08a1099e707b405c89e309862e02676cacf19d72bcc5868b07158a0db4a974ce98ade0f4a649cb1b29962bd21a1c3450d560e32121c24307360d0c1a08c9298db2e3cabc918884870e6c121850f0b8a31b22f8c39b0be119764e289c9062a27622f8c1350cba450a186c5f101720c7c1864ce7939a2c6c58f86e915e90d6e5e7835a978716043294a8f86ba0dd4547476f8ede2f0c1b48bfe979f0dcc1be8367179d33966728bf106d22f02356c7010d5933961ba835d17ad338604485bd05b1048651a8a03024227ca66cccd900d5110e60b8c2116d62f8c60f844318350bd65bf82f499bf06dc0d4815299af431c0a84cd586760a642a68cc899a712b415b4cd18b92154a659c38d19660e2a666c47f09692be64e484bf15f112860ed818b014612845324cc7a292328a605cc0b11ad33168f29328997f1bd43334cbd8956135424a4cb985160e2a647cc8f228532de2c195768d070e6415b82d50d0506e637081b9097132d62e487e0995b1b546564ab19562143a659c2c306ad32be04e88f8868717141a14cad8b922dfa655d3ed1445328e34493fc993300cca03859e992f13840594291813e029c012838b02d60a42649c1c118db0b9c15b4c65801a0fe21a1c3430485107e20f911a98c7235c1c4473b823a1cea617c00d07ed3096317821098171b5419f82f897ef2dfc15b4bf3871651841c34be185ee0be45ecc2c306612f46a7c8af3162634ac5864aa384aa0f5c0c580a315452c6658c8f0a97970c949344bbb85ca0ada0f2c1e5065e0b8c0e04bb9a1fa065c8f8429185220d5a341c6830aa5260e4c1864d0aa52eae2308bf2861f2eac1878c0c976f07444af413d827a395c0a08ed497634bcc9e44b9f8682062c1c54b7f8c9e192c2a94b7d84aa0f5c1ce823b068226c642d81c0801f26c40074b6f849a3a125aac6811693195427747eb806e1faa2e1c5c3056d2c8e11e855296330aac80941378382260c09b4acb856e0d5c23b865295630d040e04aa3873a216c371430f861e284254cca9906ce2f2a32ccaa30cb2429432d90968cb3196432f909a9547412c823865720852a1e04680aa950b4d6c53ed1db23f104f60a1813d1e7529ee66e91f094f3024421780b30a8a460410c4a6f8ca204d42708894843307dc68a81c110c60862532c21711ee218c0e04a6391ee24e20c4c6ff031129562b08d2d107d293e0d881a9031d269e52789a71521293e1ba8373155528fe09f946920c61e8c005871f1209285e23587bb03fb1e9488b81fd101127fea89833093fb2a9c1b98bec93f74d7c1b9837514d91ea63d4846a93ef0afca9b49c7a0960afc78047638f3610ec3b14831906242524d7c85b0a2504262ae8109272d269e1be8bf0932f156c9b6498b829a052c2704987829a052c0e0497f807e15ec888496589c202ba4b1c8f70381255607780e7038101260249432929f02d4355494d8d021dca4a4c4e1004924ce42d915a92570e641c083430e0e127a492cd3b01711f9632a84ec8d371f949ae4307980a0c1c5dd46998d361a6487149038b5e0cc419785812a5524062b3802d2739239e2b185671e8d238e09984b490ef34442624831857e3c522bfc5ff0afd0d36076834c8ee7170c21943358e1e16bc2c08334869b1dcc200807f1062053413c85ff0c0215b401a85af2aea16041a6826e90b30b24194484b8c760ca241bc98b17a211845e9434d809a012400c839d04d606f4252834d048d20c62008773009600646e9807e89cf139c219482daa920e9a117c30503f2) (q (ReplayFast.packedGroup 6 0x1b5465685c90aa61f8409b8cc71a2300dc665c3c5016504de06d8019003e027c046813715c604e4563821d1ea23d4c02080029003036c7aa94eb043a0f144004cc7814e1d5a1a0c251049a018c119927308a64b5c200803704da169c2d285ed01b603bc1a085311cf2396c7408ce11cf610d4914809122f210b441491650a9e1d5e49a93028a6318042ff826d03d229fc047860b26a61534341853112aa528c3ab43418c0217fc67e8eab199607a4047860b26a615341a0868312aa14c60998530997b04a48b140698a6a04e40344ac995fa299c5928b3f15921be40e4955b08992da662f806324e603bc30085ff00ba169c2d28cbd093a1a0c47784b10716028c053818b126a25540999302875b02442d385a5129a0eb2298c863178512c6077801900420274270838b096223bc24e423384a2158c1268b69046609b42f680db1a223d3c7e280ed282639dca75821d007e0a8403287150e3244143df881f08d611bc21c85151002029c04f8387071a1a342e685310b6a3f5c970843305a6331c0384d1196d208cc2f680db26921e6c3de846f1a22347c1268f570a2e3d62688c23301b617b403193490f361ef4237824d16d228741ff8d18997b1b542e48cbd0aa5287650e80629a1b03b472d4ceb87d20092670c9ed08761ea25b4c2510ac608cc53f826d26a62b7c0768c5f0c16171403185ed01b62da4202849d04860d041a38ce11a3e53ac80b82ab1e1d338606d8f7b1eea20fc3cd87bd08de145c7be4b6984a2158c1198a7f04da4d4c56f80ed18be182c2e285b500c617b4202849d04862da41a093491d492da606d879b0f3a1ef440f846f0b9a1a345cf8eaf0a2e3ac2121c0ef04852a3e7308e631cca28de01887638ec60efa2aac43b146d08ce06d823301da155467e4a1d81da10122aac24d0ac6344c7ec423380c603b4128856304da2b7c62f860b0b8a16d49a98a7f046217b406d840524e61554014823329d6087401f82a100ca524c400871920ea029c40f8d0d0719200657a8b1f062a2b1a119ca7f04da4d4c30585c515be317c12885551ef208cc1a0849d007212c44aa45559d560d041d6c0ef093a090e4aa800d096108ce128856304da517406d8f851ef24494a4980e70c0203bc09c94f504860cba031c5ed14722004547826d00c600dc8cb84530ada0d34053843524e616bc8f2886b0b0215545b48be5013e036c6158ce1143a528c01280f3011237d47c88955043a05ac562823315d9022601494e3075a022438487150f760194235821d08763e32670c8f517463dcc82a819120b130ae0148f5d1fd63fcc10e822297cb0fc47378ec103223b125b4d0db2a4e3ff45628a5f161a08cc27c8aed08f22c4a2aac0630ada4794939845325ae465c21a80a7069a2a3c13685ed01b6155250ec09f10b623b41974555849a158c2aa80290b7a3d547a88f53008216e421d800304462f946158a9f066a309c2618e1a8b7b0934a75821d19d5155673e8e791d0639ec2dc843b153e0cd427c8c2689cf0c8c18e8bee832316f40c84335aa9a11aa141c38d07160b0c65142018ac21a548aa4191811210ec9ca89ec80c73444547826d100255d42f680db00c60a0c0c881f70b0a47948df92cd24de34542aa856b25ae004401c801900aa01444aa820105ca12742738a5529ce0cd41258feb1fe6216621d83439a5a4d2219acfd321023384844420181b6080482890b9044e0ad438b420184da4b3406d82012726089c11acfc304964122100d2d703ee34542f680db09424d249c9879b044e1ef482a846b0876346c82c41918506018c06d81910b0616bc2aa856b040208d47c490b929da0afc79342358b0616bc2aa8a8f01b608d4ac28a84846b036c073860101de160c2d7856b10b20d0c14242018322160c2d7855501b6018c141805d2a522c4457982011f12414418a94ec840309b402e9529158a160c2d7855501b6080497c823507ed08065d18ae11ee608049c9423580724e4a0c8c0db151e018c14180291a2209b4aba8a3925ae538c19a8191214e3f7c7c483ab043a2b140328b07046a08cc38a843b0e122bb488290a901e62b04048843305a6287465141918ad20644542821d27252a167ae824b1f0106462b48191050b164c4b4833105420b0c8ae8f631dce3e9c3048285232521662b4832f0652216409c82a10586053c7b18ee702463e9a19ad4e300520174a948b1100ca2bcc38a871f220a1e8c19a90a71f1241441848ac0866b15a441f428380c63444547826d100255d42f680db07e2092c14181f70b0a49f48f292cd24de345475e8eb50ad64b5c760801900aa014407781c109424d243cd87bd08d610ec68d8ec485072a3c03183f1049603b475e8eb501ce17fc30080ef00620a0c2c185af0ad60cd468e8a8506871c3c192818b06860e1a19aca8f07e2092c75a85ff0c020a0c2c185af0ad63b7475195291622196c76a42838ad200c407780e714723b041418d1d150a04e43878325066a4fbc2b58b68950b3474169896906623b7415082c31d1e2a1472b4d1d865e0ca442c813905862da676e8e8f0246395a141ce6f0afa011c751952917462c4457982d3062a0a0a1f8c0ed1d0d018e547826d2aea036c126825101da504c68e806303ee47948df92cd24de34542b5813125ae004401c801912aa0fc47e28fe116d23edc172849d09ce) (ReplayFast.packedGroup 6 0xeb42f89087213a10ec209833509e613dc55f43ad80520eb22dec25115be08c420385bd089a08ac2f887a9279e2ac483b8b15210d1ea67c78b151f0d17c68488f95279e2ac20f7c2510c1615149a98adf011e07a407780e701b607bc01b85f10ec62554558816b1d563aa4012843b00721ea4409476390c6216c19741ef84a22b7c1188407117611340f7821f11c24f3c5588eab1d521d8c75248e1951e02ea034c60b0a8a4d4c047823103d2036c288950b089a101c01b8907118201a47b490531d2e213e2b187c5805221fa226cb07158a2bcc586844d16251446109851128d901a6305854526a6023c0f480db0ac609440348037120e084ca85884f272e20443d288c111c200a43e248e195be238474c89ed1cb923860f48e9b11832384423484f95be17c402088c1109d241e0f4946d0a2223d2460c0290082084ca8594e905fa088c82b484f83d241748488227156253a443182fc8be32b7c0f48eb31d863b245588ce110c650247364069880e2304034802904561f12034c251046201a42f8946d068e0a2c19d870f19da213c75740699746084c74a950b00d123061288adf117616f4460946d067614447bf48c19746084c7b848bb9d763b0c51b8ec891731d9c9ad487f844a25fa42cc32f03be3092400c2c7178d1f162ab91c08f63273c593832115ed14060b7838a89630f144a3444da58245f41d243ad845647021a1cc15169a2f8c60d8b05088210fc10f825a850b092c75a42439a5a0efa09bc435232d022673d843b1cf101a667682a12a6d018e044880100c6022493983ff08a604dc2f680db00d20184121406988720f8414288b908d61f143de871f0f364d247c490b3043a00fc03442859d960d0c75e42438112090c207927307aa0a141eb86a11212005c46088bb089a0d64a3a92e8850b036c03181370112114c1ff826d04862b7c207927307aa17b41d682851172241c258824b031614047c490b3216a087428b8ac88a034d243aa879b1f3e3e8c3de8500850b3b2c75e87b11da9090e044845300c20224229843701b6018c09b808908a60ffc42c80ef18be169443f84b1127e090c00883f92662251c1428b6921650a163aa82851ee512c6483824b150a1d5483c424381de16949d58c650c0217fc2d385a52756090c4aa8683096204ca483cfdf0eaa3d7245cd0af2a4e53547cb487f81de18042ff826d00c6022493983ff026e169c2d281e904624d4c3418243035e059c0a8947f128e0fe45638b97065e54a242cc06301120ffc09b8ed51d96036c2f684531d7a1ec69a4879b0f7a11bc28b8ed88eab15a4ac24555a9ca4002298cffd0496424a26ac9011e690226077826d01ce03b496b813700c617b406d8a1d006e49cc04491bf24de192c8c4805509aa14c4014811521aa42fc864843b044611ac11387bb20d6445c67c937b200114c67658ec11d8a155476a44d581de0d0607681508113018c50e9273006e03bc07692d7026e169c2d28089086a48a4048882922f210b48b2854f226224d42419303128e0094a78906a8113018c2d285a701da287401b8531026e17b406d885909aa30ac1a0821d011237640c88df486833e347c88233887611ac3d8937a8113036c2f68063026e03b42d285a7143a00dc298885909aa30ac12594e3005218042ff80650e2a1c643d287bf08de21fc3aa9081217642fc0448341046611dc81380f51e591d560c88755219212f41e28b1e90ff3e341118f9089ab04dc03180ed0b4a169c50e80370a622164a7180290c0217fc06d90bd2a4e3e5c7fe8e0f21aa019412583410e2a424c11987a509aa18c4867485997ca3b2a0d9cecb1d823af442c8ec4826f04dc0d9880184da4b32325c1e7086a29e20d9c251049a04dc0fb8d1503ce018c2d385a5100209b493e91bf24de006400d80550c9649cc8c485ff0c02255443f9229195a06cc341890690ff029c0c58fcd23524c0a325c137100209b4937805100aa006c00c8039002246fc16980630b4a49f4128824d25ae07dc68a81e70b4e17b406d887f01de255445c8a79129a127417282eb16fe192c3288421091629546638fb71f5a089c15194e8998f09349a494930f3207b411387671f5203ec7de4a55849a2f3c9278e711cfe4d2415191db01f522e606d8a551cea3f147e38b151f9121fe136926f00aa006401c80110b4a46fc93e82510ac609340fb8d1503ce169c06d8fd919fa3f2c9c982270bfe18044aa8fbb05ca06cc4a68a54900304dc031808f143a00dc073826d01de46dc9a980550832332a209c46b0f62104a3abc09d07150d0600b83c5117108ce93985a70b4a154c2e486d511de1a1c1c5809d014e1ae443f9302826f09441268063046649cc22992d7080200dc13685a70b4a17b406d83410a6220043ab813707ae242400b88bb2a5e23023abc90d1e9a3f1c6708fc8826f018c2d285a7046600dc20084530a6203bc1a0824d24e64b5c1368137086a48a4048842d1052459449a894726062b1c10e8f56826f018c13682330802114c96b9273049a0d042d285a7006e14c440085ed01b61d5c09b8d151a82338469e47579fde3f9c6708f56826f03bc30085ff00c608cc9398453080200dc2d385a5026e127434188ef0716027405386b90ead04de031826d0466100422992d724e609341a080e701de16942d380370a62200430085ff0bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c13685ed25ae000c30185dd01da039c077808900d2430c760945d1fd6375c85e86e50b9e036c014855d0456092c43f90811f1a079c2c4950d05a600e400c80550c5e019425087150e321c7c5f98767222e1efc40d833302e60cf4235846f0b3a16847209027087a547437b85330aee42ec1449365218203e4269406980c603b404480030c0609b4a2e85db25ae17b406d8069068606cc10c81ef0f3a437a10cc7471d9506ce06d83f103de401a034c06301da0224001860304da03bc07385dd0bb64b5c2f680db080e2a0c03481ef28ba543c11186e501b6437c85b824b214606cc2c4950d0262006431784a117e605cc1198e41219506ce0208fa5272501a6a2e950f0446036c76d8ebd0af206cc125809122f2390475a80a7014a01a45f98e6f02e60862111c0db07e20eb4803408980c6000c301826d28ba03bc07380ed0bba1b9436b85ed01122a6c44882230b12543409880110072006431781e70aae036c1268251005208ac7e3806529260a4425087191faa1a34914881f193a3f8a111c0630006180c136945d011222440768a9b0bda036c2ab824d005221fc7a8408980c603b4001860304da517407780e70bba176c37292d70bda036c12d85892a1a04c400c862f0446155c2bc81ef03ce1b9406d88bb19fa12845f981731c820222111c5ed00c609b496b80030c06176c076825b0dca03bca86862f0032162409881e728ba039c2ee86dd01b62dbc3d4824d0ac600a4470824309420d0c5f98ff1067a05cc93988b1200616e421d822328da0cd40f682c906c5090e0f386e501b6093401488e11fba090c250843b17e63fc40b98e4084b7517406d825b0aae15e41ab834303de036c67e8089849a02221abc25b0af2036c0f7945d179e0d5c034c03100d10d5e1268d0c84b7517406d87a929be096c1a1824d19c23fc21a1c43522f1096ea2e94df16de036c116c24d1a3e3f72062c0310af601a610f899680074b5c031826d0bda1b3436586d30e021c14076800300d2031476090c301de039c06d80290aba08ac43f8f8d03ce1ef44aa822d080e00dc12d8feb0522092c840425ba6a62ac420c89fb210108b62268b07158a2bcc586824b071d0316034905506123b048619055045a03bc07380db0052157443f8f8d018a00dc12d8feb049642041488955184a0ba443183570ead096e30593530a8a1442062cec1218608b420390a7068611345838ac515e62c342ba824b018a096a034c0db00d2104c27b843f03de036c86f90070496428c325879d8466432a21fc1ef0082437c83990070052089c12580650e2a44142058ba3160e2b145798b0d05a6110421f8ac104b513de06d840709ee2a0c06d81ef216e401c015824b214621647a18955031617c41c6838b20760a84164833301ea43ac53e910a89ef101ca878041075a41cc113871716220c54579441380d2036c7658e871db6104c1258eb509ee5444325874784663b1227bc55d04524e5c40d8753119e395a209cedb0af201a41d584071d7a2a0c2ad84131d0e036c12581b31d6a024442c8e5712aa062c2f88283071a0e2c747843305420b2419985b50e8e3b72209cedb1d460d0e0188229132d01a607780e701b607a4047935300d20d0c27b80370ec62ac420c80b303de104c85144f7a6a608c4203844d1f4a1ef45588419134e07b494a43438c1615149a9808f046207a406d85111f4a11342038037120e230483981ef8aba0eb2034d3530c16151456f808f03d203bc07380db036600dc03487631562106475a8413016501a60f48ea3120e2302001c06301da1c1438086d30d961b3496b826d0bda000c0348a9b03de00dc06d824d0ac609440148fe91f8e21fc1158f5103ce0a444aa83430f7a3ee2148c0db03164eac1c68291054200e438b434383ce03bc4aa85bd184907be54d8407049a11341158fe8800717b4031826d25ae1b3436586d30e021c14076806901de039c06d81ef05f60d0c4bf864b09ee01041268563075a00a47f88ef31ff610ec111800308d607b409c879d0f7513de67e84f716dd192e01b8435275645e44aa854f10b113de2bc8557006e093404484350c9613dc72d4089875639ec04485b9142d25fe45d88e1849a158c12883ad1fa122ee12682511ce922c612685631fe2402480185b908761a5419a47a9849a3fea1a1c5ed00c609b496b87010e0a03b436686d300d207bc1a1840701b6543c3d44859835e32cc04e80a30ec51ef60d782e310b11ea6020824d04a2504c1d6844d1fba3f440f683bf06161e6409c8ef30f3b1d9c198832f12d20b0c169900926b63ec21a1c40719fa2f3ca8780db049a0944a0993491d0a39d4121879b0f3a0d0c04487bd103e029c04f846f05063a0c219875b0b6a17320f7c06901b607ba184c909002e2314a2f8309116117c60c5833d071516f609488ed128d07be12685630b7a0eb47e0822703dd16f612695111d0a08a40f7c40b089901a607780e700d207bc9a9808f046207a407780e701b609442de85f10456113420380370ec610641e28c968be3182c2a2935320fe2ac419d93cf204a3cac7c582ab29d516f617d860b0a8a023c11881e91d7e3a9c55893cf0ec6398c05284f7843e2b1a209c3c5134d07be30585450b6a4d4c56f808f03d203bc07380db0ac609440f785bd006e1d8c4aa8ab1083205ac01294a303ee) (ReplayFast.packedGroup 6 0x21fa542cc7517fa0ddc55b4a7f92c226b426089a494fb320c8c442a794fa0ae41538efc94fb406c1558f1c840b4dbc1024179845605e253cc3731335252e190894a94ab04a461a49ef94762e6a48ac09d1545184e01786128cc71be433144c98d422452211c619099105c60b884228a970b144f7444988c611222a1c54b0a8528ee0018888875f07dc1d7411986ea0462061c1d5018506ee26081ba946f075c6d44a25844a4fda44ad45f1129287622c92cc942f285c2308c55098628a250bc961098626b24c7c98f17562fe24efd1fb163512062bd848093270c8c4c94623a2860834311498385720aec786497f802646523dec00311121ef2484cc8117f9241ea9b90aa91f3004c6274859a27621623e7c31d13c103ee6df87cf01f522c69c386f118252246458889085eb0bd40f382f091eb33142d748e191c223d418a8311163d23d657a831917f92386568831116c12376503810d152123064a3822c91730c7c18e8a3c916333d418e83231819224657e8b3f06422752440c13b159d21fea2f88f482430484519430f977e0c3a43ecb1b257a2bd2437c10103812166504830513e5213e27c8c208f8b1bcc6d247bf86920b3a25bc133096d0d7e1af8bd68f7b21ac66847bba846281a3cec1d1141103fe24880ff19411d6e53a8b5f06ee2de23abc6511b351d1e4c182b68e6704dc24746e397ba077c31786e322f51c667bc821d1d55026604c842c8dcf169c2a946e5813a028c01246d3871a1b9c1c446b583920e9a188c311063e02e2356c67f0d591956734822b1b3d192e63b86028bb7176c11482271d65176e823822b1d250fd61fa822904363dfa2e7ce51043a3b8a2dec6f90741168636a8cb48b2323741c645779a2a086c68a821d19751446834822b1d39140647b85008a1f194423c44f7a92a13da1d7cd15075d13de945886a89cf19c480244d383162552250c2c9093111be51d8b8e88d70ca403a8cbc889b139c503831f144910fe2ac887e84770d4c11d8880887b44d43ad8aab09ea30fa209cb13161a13e452f43f59ece087c82343f196fe01521d6c65509d50e3e758822b21390d8e04e80a30736218c01281c102020be219ac22b20dd0c3657c8afc85fb0e341c5828985162f2a119ce2504660c4418c8a14846708cc05c426d8c9a1642097c12f199908ce191831f13bd08b66908af480d30e640e04063851a1cca02bc2fd0619000e034813900c603bc076826d00064b342f680db00ae1a841168037048608cc7d2828913f6027449a42899f4a3ad48518f810aba0a22119c05700d204e403180ed04da000c96685ed01b608cc1a188bb050a155c19a428584a209347e842438e02180c36b86b0845b015c35080690272018c07780e701da09b400192cd0bda036ca878243013a028c42d841926a60a141a188bb045a0cd611282888487018ca87805700d204e4076826d00064b342f680db066a090c1b18fa513f63ad485182891f010d8e19a824300c6543c02b8069027203b41368003259a17b406d8233068622ec1b1886f29fd0d8e4fd82891a3e41da144c57b19b1090e031950f00ae01a409c824301da08641368003259a17b406d868d0e020f04301860b28c20ca41698289050b3e941428a850af6336412d4289868622ec144806b0e2a1c64882881f1b5a4b8219ac069061303b40aa405780d203bc076805702a10a261268f5a80af0a24119806900c603b400181af00ae31dc30186cb0e020c240aa428980d203bc076933084871b4c3728602846701a407780e701da09b4001808f0c164b242a2815100ae04ac1fc406980c608cc19882a1065e0b4c03480ed04da000c96685ed04860a2419a8285150a330488287490ed50a267d282a11db639bc12d855d0af625a4161859d1dba3a3c72b88b91021090e119832f05a601a41368003259a17b412182890aae0cd41a18357844a15ec35a8cc0868709341288f4c866b018c1198331065e01a410c826d00064b34a7b8be1035e015c63b86030d961c04184c8591966029c49f42898486018c1198331054201a41368003259a036ca7594de8487018c1198331065e0bec03480ed043209b400192cd11760d64a7b8be10236015c63b86030dd61b2c380870510b2242400b9517252621f2119c06900c603b410c826d00064b342f680db2a160a24119884725f20bdc02b8c770c061c1429a82428467544411995068523157443f428980c609b400192cd04320a2418488470b7a0bda144c06301da09b400192cd00d217b406d95112a5a155c3e29506850b401c12590a284b70a147434233846641ca121d0e91f3e3b54119c55d0f89088e7da824d209101a603180ef01ce03b410c826d00064b342f680db14fe182c9a983c10446015c0348ab108320cbc423950b13f6411c7b39049109e3a4a111c22300c609b4305854501ce023c9648a7f03d203bc076821900064b341fc8233048601a4197424380c609b49a98a7f01da07a404782230c16151407392c900060fe41198955068e03bc55888f904320f0496680db25f2542c42389fb20163d9c82494eb1d2508ce09980370819088e031826d0c1608649a982d50e0a29fc1e0854501ce023c964823101de03b400192cd07ea015c034832f2a16113210cc6cd1ad906ce07f849481f34a8c64340898a8a0fe2034c50f00ab0bdc68582f88007)) (q (ReplayFast.packedGroup 6 0x7cc00186070276169c4448ccd052e130c58d83c5080a0ab438088ef227a18d4030849110d6334a156cc8b05590b06001888922e6177c1f0845b025e101406883cb00490ab600185a70b2622241e28405055a0e6c3288c8f2286511c641829d0d0e1272156cb410dda000c4bb8ae5263e210c3ca88f315f90a5e4bc8b3f08c22c9c64383e1251907ce74d813f1e09046e119811a8307089c769411b830607cc09d811b2546278a08dc11b05821b140c181f3027609fc13c829713c507ce0c180b9023638940f98b9909861c2c156851083e7060c05c811b0b2e38940f9886d20d107ce08d8e2503e60b0638582ada3be53ea0f9c6c50236060c05c813b04fe130c0f98b81052f0f140ca8491086e11ec04f843283e702e44c0805f039a1ca413990f51711060e0f6811b846604ec137811b01722b5c4e28ad9159a1ba40dd865d21ea2b5208dcccb04f20c0c08d8b4313ae2bfc17a86f706da16f40c1878f0f8a1dc441e8625052e0de41608b2f04f6450a08dcccb03e609e406d8e9d0276046c4e6918b12f9046e6658279060604ec08d81830f8a3c1c14bc26f04aa0f5c3858a4105721eb482186190d521a9c44682b71796193c45b41838f8a3c1c52082b90f5a410ca54829701fa255208dc1d104de09e4065818302361afc8368cb9055a04d436946bfa4022eca08dcb570e7641b4900811b20d1060e5a3818314d611160538b1e86072cfc4ea8b3d15fa1bd41b685bd039e1e3c41e830315ca0de459692f9226e38f21bcc445057e4c1217acb4303a21c2c5a2837928b618a435f8a6920da13cc31f8bdf166d046e37d870b19222f1c83582f50f5a17d408d8e2c8e7718a415f8b330fa20f1459042ad8c520ab415f8aeb0e7650aa5abc6fb03a21c2c5ab8b8b20da2f1c83587ad224e331a5c5c629055a0afc5758b8b16652d5e5ab8b4693c327845a34ccb9996336607c813a999b02e456b84c31389332e29a813b199645d42c08583096612342024ccb827632769328c8698ff31fc5a148b784de09541eb82790e1641ac1268fbf175a08f445b838720b6029ca924bb3a0d64a8c64e4b578b9641aa584c08f15c30984a434a379f76093482f49e18b964c724bec3c5209d1a76113869c916f237c42f4119a4221e3441283750232145c986486d9d4204fc78447c5a29a41b2287c00312f90bfe2e5951f0d821f1209dc13b19960bfc4f08a410c4a419c66c870b162222dc56789cb161a1bdc0e8886d146e2c245708619178e21ac5ab89252292143c8a74b578e024be428c821908f12b868a187ad224e2b8251bcb11159e189451b8af290db2b3c588870b0c4a2d5c5848b0d159e2c44312886d15c24be48c484d9191e450c3ee8b0b178e492c27a91bd14bd21b658789cb161a074437b886d1766449a5abcb0f13962c340e886f716ae4d445d9cb0508ca500c053897293c33334a794925a26643f425984b50b1a502217fc5b11472332c905856b0b5e160c38082ff1482127c1198cd085ff16c4a79892513c2526c17f83191765338674f821d1edd336e12a826e93c3000c0f689e116e625f402f8e9f0a2e3a6a465ccc5049a094410e8f4b11963d9a662ccc511965442668d06b049a09447df88cb2085332e1198ccb19a23366385851123ca53ea668c233199633360f68924999753cc83694f31e0e0afc5674cc795ce172c5754cc59d2609447514cbba08a09448384cb9a0860aec8364cb590de0a7264ed3f91639320646f845498e72cfc232897898ab31545f8837b15210e7607a80f7206509c61ce826f84e209ba638d03505563ce2438c87118d703b403f4c65a376116262fc2ab205931561b8836f1555314e81c810d166107ee0fd8f9690e321c41984c4f857652c261ac03313d21b42615c28b0d061b545bf823d28f6451a438c0ed04de0cbc07682d7076a25fc44485e1006627a45f292e501a609ac43891bb0fd610da240c4811ef12ffe5fa8a0909822ff2522c51514892e1e62a8c4d098228a20c8ceed1dc63c440c88f1296c3087c84e4a15942a09e253bcbff16c229dc1bb8b8684e3000c138433d85be0cf40e04bff98562ffc1bd8a9298570dbc7ed4c259a721162424cba529550156145884900a9304e0018a15a4e209ba506ca0d097a285226dc15f09b530361f18bfb883a154a5fbc4610fcd2f960198b9792fe02ba5c1c18d0316070254cc6dd195921be07e886e951b2a3454c4b7b959a19bc56b4101a4ae453a034d4a90c32040407e8069053126ae05c8acf0b2e2dd24d1c5bf0861170e5188c5d098231c22dfc5bf0b8522065cb89a31356118462947cf96f62e0c22f8b808cbb2b5c569845f15b104ee440813b0f9e2d7a119c2330cba2f94190946697cb336c5804bd7aa322c6a5e7c961146211945174bab97562b7a0dcc1b90e8d2f2e1cd8bf695f34b342014abf87021c1a389c97f0d711c0e38189d7157e2bfa381c7130e05291657c8a44977f193c3288b7f083a0fe25d5d2f3223d2e6e1688cb905991efe2e292af0f7e091a5cbc9a918a2118c6354b6f8dae51846594b69a99e306a598c9c315492c561bb8bc095f3117c3f34ac991be116a4bacb1d12ea119458d4ac7956a2ab422f8ab2957f0c845a1444d889a2cc2558cab517f631ac8f78c7295472ad42cb8ab692971be44a54919923253ca54dcb1f139a130458b4a8f96fe) (q (ReplayFast.packedGroup 6 0xf241e287eb01624dfc045819705a20b341bf80f8832f000c444863710d609ac137414180c205044928271001e032c0cd85410ca204d4131819705a215c45c1862307822e6a0cbc061032e50ec007863b081a53cc67285da8337050400790fd04421024a7988472a2204ec19a827f0a2e28820a0c00f2a161034a794117a97e306a007c1410ad6032c00188890c0209c42ff84ab03364c242d2855300c2003c15d8117111201648f892cd01ae11642df8bbf05d60bbc0588b8305950aee87e956d080a00643f5422184ba09ba007c1410ad6032c00188890c0209c42ff84ab03364c242d285530a6a0184a7a95290576211c0078221058e0bc40db914704dd003e001800f175a0ba413742bb833614d40659529028215ac00188890c0209c42ff84ab261216942a980610576119c20a951106f20b1c1798cad01221fac650842126051056984808f175a1fac21b93028583116413742bbaa5218042ff84ab1786232c24e419b819617fc3008271028215ac0018889033653ccaba91e50b5e33eca7a87e10e8e160c0db845b260212ccabf848d086e02443b9419b8282032c30082710bfe12ac2b58003111216942a982bb108e44cc8c4848d0336251a15dc26f028215ac06580031112180413885ff095616942a982c100c218ec15d825d124a123423d84050276066c5dc8a2f0cea32ea15dc26f028215ac06580031112180413885ff095616942a982c1082a09ac04587eb080a18cc09d82ba8c675444a7a819b142e28bc23bc05f135110561388003011e17143f5849d080a12b424842bb8576276209dc13b049a46ba0cdc437092212b42df414183360504423949b0607114c24c42e988b22fdc448419b819617fc300827100060ba40a0819b056e1264a79856d23ca232ca94419ba61222240cd87e082830ba406585ff0c0209c4001888902820182174c0cb0bfe1804138800300c21534aba82e905aa0adc2e28499078a1fac0588ca902ca022c16882cd04de504420a829e85d355d42a6853d0a8a000c36a82e90f7a55d4047814285d3000c04881438fd612620a0c5a70b4a154c23b82cc81f34d7424940cb8c9e0184319863b060603e400b8143019609c4a8581410cba176c165828b051a1a1c174918900b21b9413c42e980c24c24206828d07960ba2343d1dd0cbe12f434384d9137a089c76b468793760df4524465d8606193c0308633032e4c2408a840c8c9f211c0a1425b9176096a319c6330606542c07c46338286079c1388061108e0b3414682e9068700dc24c430380c203e40a18303068615ac8ef86c52a5208846648da1108d0d0e2b585ab0b02477c16382f3108d08861a1822111750c0e18185b10286211c97c862d822a1262174c84704f209bc10582e901de2522181c19b23bd0af69798272828703e418181430bb6094415e436d82fa16c20a1c36d0ad6032c0a180f886db0c0c168806086070c0c07c950b226e032ca8883350a2e09fa181c06106da1b146648303193d0db6316836d0ad615dea2c860686db03e431685b10aee032c1388061059a09bc13c86070bd6518420294f50be229141b684948c5b477c2b585770931181e137827901ce09aa2bbc0cb01f215b40a1d1df02850de610e834286db12bc4aa43038ad624ac2d542f590de0a7a156c08f0165050ea7a851719c1032e44880cb01f2542c15e814314a2294c2cb824d226e3f020a1c0f901960af4a85824d226e46ba0a0c14302820ab2065c0cb0ad60c0c2d885ab0b060bd42024303819618ec03042f58b6203e42b691df2a520f148c840cb893216c41e583c50ada16ac2c091df28b20fec361827904de032c981826b011e1ae215ed07304563a8a156c2291ca908562e58c44827b18cc297862c823728748f840f9823603e4a79411b823614d4a798c9d0d861b142b58a7d108d046ea798061042a046c09e8c7f29e6018415089db0b96321c1e2953720a1046e09e8c7f29e6018426182ad0286050410a811b168d0ab609e84c318fe53cc03089e1042b0854643413d93aa53cc0308c87027a085631d9264827b2cf45a085cb027704f498e411b8b96395a030c233057a0854030811b000604eca7d82ad12b627ac835905b049a11847df89e522e6039215ec21500c2046c09d89c504660ab6001906b04a2093482182ad1f7d0856119821484ff41741158e9a842b0854030811b02760aec15e827f03da278a13fc2bb05ea0c0c23081ed04fe0b044f24303a9ea417c1e2824d080a1f747dd42f5800607b44ad42bd83da27aa15dc0030a6a25644ea82c10dee273c23080bf20be09444cd89c8842b018405c81ed13b10186119813b0236018410a8e9d081a102c834822b006e0aec1e28ad0857708648358251049a410c7df87dd011e3c1c43f8cd50f59085611982bb00c2046c09d840b0c0e15dca858925259a43f410a87dd04c612bc2569143235e453c12584790bb62e0c1c642bb80c233620f9c2bb2081018611980611482164c08d800302763a7430085ff20d63344128824d056e410c7df8641055a07cc05c805f10f225ea0f9d0430b2607cc43c8acc855b3c1c04787ad0db20a5e3f5849083e73c1c05c87ad0db20af458f40618466046c09d85a70006222430380610aee07cc26181ed1302017c30085ff2a222e0466283c50e8e171c21b41f380c207b405c40618236) (ReplayFast.packedGroup 6 0x25124fac6010b7d27c61db89e1142127ae9fd88fc919b09347e2487b8a8a0834994824711990df61b3837d17b5093e7d2887b049e53fa25bc06f076111fe00f847f096d279601f820293c307545db49db86ea4aaa405c889004a202c055496f92de2b4c2308ad68a27144c19749d98022006c4df461f93ea282a0dcc2b50c3e06e24d4c06f126926964d484bd1349083e107889493ab074c99680dc93a708e420249c59ca208ac78e497796c23df213fc461097a3132113c27f044e08a476448ff87c62b22033c71d0016019a405c8f7020d0c1e4e283068c9b0ad44f84087a6d6021a2f3cc6912ed170651d88fe87cf19341f3426d8bce09b211fc6f31015033e067823e84d3170413449319112000c49849279112000c49348c39112000c46148c1990e23021ccc3991595273e0f38a648697142c1a5436383b60d8a3f4c7e92afd240e2b589028b431b742d0423b84760d52084c22b0211272608a9308938f2ce427a8b3e938b0c845d349bf87ca24624decae1056d26ee0c7816302d2122a021c043056d264e612818284d309a4a22498384ce09d2158c2b11306271a370c07300de009215ac6cd0dc107ce0f982b51a9125f6869897d21ad26061198ccd16f507ce0f98d4892fb196c32f90e082fb05f420642b185660ac415a8f2092ef525c63743e787ce12ca4b9d11b08ae179c1fb4967809a41824afd08d2122195c84a435f88b24b341af495b81a2256646f911a929312cc25a86cd281d0dae1b5832892570054a0b49258206009230fc61f09652476170833f056d2466068845a883f0094068841e810f222404383b091e71cd408947e18fc2366a314c6291f05016e02d80249197017c63d4677968e2cfc27c8a6a86d72dfc12c435f88ae115406a950c866719dc1af8b1506660dac33b48b997da31241bb8aa6916f3124622845f185920364b98b0f08ca2c322e9c5d3101921e64ed89d309e62752068c0d1123921b6766821d1f3121268788c1c906331749d88c5a900b12f458b413d8cae04f23e8cbe306de2a7212cc25906511f163228ba884db0fac13647c390c60be23d6d47709510d7e1af8bf082232dfc0884771843a08ac87291df1f351db60b484ea89cb040c2724747a0fe087c7bb46e18daa1b7437087468eb74bcc87e81828e9b0c94438473b989e20c21a4d21b21fa100a18ac8b9180a0c8c18a40438b8a0d24021850c8e532a942308a9e8c4700fc2bd86228e171c2c607837d152d1c2e1ba8373158510a6214802480b7216c02d46d996fe49fa369c24d1de103e61f980f88aab35e43a6419b8aaa066a35fca3313ba28244dc86f9017a29e234ecc2d13421184622468798aa1d6a32ec80517d5193e21380248c6b120c8984633937e414211ac4f90ed9088e11a82510445188e8e1859c8bb718d431c85528aab155418e89928aab257c18f8966862b22e450542eb85d62bcc56783151621051620e911a80a7014c0a245418e0a2852288ca3112c2118c5144379961e172c589400f86f2078c00744b190de0a6a253c08f0c0d105696f827888131c14938437984f2499c00743359092181a18cc12b231255dc10b42f3841609ba177c973160e1184586400f82aa003a175c31117de0c645af423f847e09aa0ded2f304dd050622d80d524dd032e05287c280c315b48ef400f8196003c5208061028206f407380ef05d600dc17781e704de211c2268265041a082c2058a6f23e2217c66e8a6524510bbe030800f019605040de82eb006e039c520826f108e095497c846707ae251c04f843511da21fc01284590d9a1b5402d83c5094d0bae206844c828304ec1508e9d20d241ac71e876b04421d2c7b6870d0af64d2c82d40cb81960bac2b6945923be1b0c362800f00c200dc0a08607011e2a3c42342eb819616c4165c4050b0616ac2b58498837b032c13c41838bd60b2a0a0c6c50b2629048358cd11c7a2d641288cc9093e2afc821413b8a2208a40c140cb8276032c110800f089a38f209dc1410196018413782630442000c444800f148238f415d88472822082c2068037280e29bc0e0813b10c50506065826f04c6178411080031112003c52086010b4e169471e88471122050415d9411037a00dc22994070c2207041778863093a1a0c477838b014247ec174d0d5049a3fda15dc55504a209347e641bd8282003c03080cb04420a84a9b8dba8283032c00782211c7a1a7467b40cb8bda003c065814104de095415d800311121804aba8a390ada154c2c081bd089a3342165c0d704d50aee2268e9d1eda41a42ae8a24833725644bc832112e10506065800f00c20a8422694fb2a6e413a065c0610542003c06584b1081a003c03082a10196000c2ff814108a6222401b826f108e119c069826b011e0094431805a832f0f1405841418b4a169c2ff860100c20a8400780cb00062224202826f108e4be4615918704d646ec22c83f9002210dc9bf40f9a576154a065ce9d29f600a4001906b049a53847df8751011e1e841df87eb209d003e065800f01f24c2429a950b081a000c3f5813b8032102c63b8a7a81f3032c007814101f2249401b827100062224030813b0a82082c5379411091a0b4209dc061044200dc00780cb000643f424682d1059a501c9ae945106fe02c491488471232495ca88813b137a0cd207cc03700060184a8592f929e6)))) (q (q (ReplayFast.packedGroup 6 0x11c77f860f207e1e8480a860b1d220874528902313621d4438e8905206d26c681f85630006222477f802d1ae207d41508abd049a09bc7d98037280e097c198808f172a26c2305ceff207e40a42b187a1202a00b48188a411eca0d3481183c30f321e944f6902b049a09447d9901f0066024407585c70c1647d41238a4596fa21c23d0c56314823d948148047005a086c52387510f424cac748834d1489183e8148a532046296c814834d1d2229047b280471dfe00b4137825504f24ddc06d860e94b729047b2821d069a3a42529ceff14823d94528821d05ae3a42528c02d0ad20f0c3cc910519b64dda524d015119e3bfa522c3bf20452906137825d1f66093481f4925827e40da405c04d03ce00cc4f480ed02960534078880b124a07024c5cd5110e103c64c5897e81d303a407844a5886a44aa1bdc033280e23e407584a486e30dc41bd837715990dc652d837114b9096636682588c5f18bcab64a1d9e060aac8064a158d7211fc67543b7876e0e9a4f8c6f90cc1274e0e980dc938f19fca0a49bd878a177c1f0840308aa506c2d385a517f524568a480712429234648a88d0935701b413c4989863a0e9a49bc1cf0982190c1908db891a30f8423688d108b524561f086cf0dba2622464c5930815231e02e800e916b31046b58bec90c3218437d943490c32cf437a8b3e900b274c20645c58b8a0ada3e8d2af13791ea603688708f3b1e745fc81cf145d1e760eb879c8ee32324350470b80fe003a2d1c47b0b46448436a942e8a330adc17085188dc70abc9b9407b802a006c03d46c383622852342c3eb0c99084e17282128ca7529455440c9951a032454545c58b8a0912315cf33057e438230dc06d0006314a30ac373293118165f583731549031e1f480c68b533dd4a768ea48acb2aa45f78c3d1c12312a2a8cbed154e30ec7048c4886bb0b7c04b81c08193117c0648a8906ba2a52064c36706e62f12063c1332945022606480cd0112031a21fc027087d152621b88db0ee61aaa29fc4ad0b16186c32944eb94be057457644e78a920fda264cb8f26520fe2235c9c714d50d1e3e88b6a861331943ad42cb8ad242c2127c1e700b200920efc24d1ffd05461328bba812f025c1a39153196901b6076824f01da32f4076800f00da054420680030595054603681df02a211ac35084c900060ca415085b1061218144d392948993027c052885a88d703b4235800e8963218449844a796e62d7c5b8885d14e911ae03684a106510f4e5cd838c875b2c7c649880516350e7600185b0868315949ee43098c761262036c30901da01b219ac27103810a7e66d83d680db01b4127c1df02a2132448a826e835709c45c141578ab2055a093c271192d046603891bb048e1a1427440759c4e5302036c0ed006e01b42b683ac80db01d403681df01da46a4940870f02a21a8401b8935011e04640939331066a077c3508037126a023c04f8151250246a438781ab07a614ec29f8bdd09622af41278ace8233077c3508037126a023c04f8151250246a499882cf024e077c3878119066a44aa08cc125000614ec29f8bdd053e27c41aa4075800604641ce81df01da05448d48341006e2dbc235809f00ea216a235c003225614ec5ee86068683077c0f4803706810e7607683c907960e741d6c1df00061b0c8ef9459094e24d21cec1df02a2049c94091a90e1e4cc41ce83358006102c87e8334873b0f2c0ef81e90683023c49a43178f52437a0abc6570c5504660ef811880eb079c303406d861201d423580ed00da0b243508075075901b618b856f0c7e19a403a81e3000615bc8ff85a90c7e18542a88c91178e18940ef870706520dac1cd812917961b8c0a881b12a7601b42f5834102ae53e421e8f3f073a520c2cb8c4b187a2aa452c8ba0868310f41a0446b814e4ce21d6c1df267200dc04f8934873b53e4620859718850d062d88c711356439218bc1df0c7604661948129068101d60ef807502a2049409381192afa0c5c49b86e4862f0e740ef807523520f2c246831722da13ac50e856f0c7d0c5eabe839d02320f1400184d108d60b248c8870b213d04660ef807502a2049c09282fb0c4a0c5c1ce83ad0dca005c46188b50232231a1d6c39d075a01d48d483cb078a123427384eb0a2a01d40ef91a9035632543b88a1d85921a84048893489cf0e741d683c50a2a134417d862517fa319c63a8a8509cd1dc603a800323fe48043718e6b163d0c5e1d6851500ea4a040ef91a90e1e05440928423078a12342b78139073a11ac15082c91aa2325400180db1da21dc418b49f18dae181a1d6c1df00ea054409391a926620f2c1e282fb091a15bc312839d13e228741648d510d4224d435083ad097a14542688bf518c22abc62c837709cd28762b7848d00ea0f141e5839d13e212f428a91a903be4cc40d580030c7e47fc2a8916d126a027426892010dc639ac58b49f18a2a46a417d800313e228741648d51156127c628a928103be46a43878151024a108c0938139143a0a841648d510d4224d44f884d1075b02441d649f18006036c4f84a1da502077c8d4884b8e1e0ca21cec0752502077c8d4870f10950c5e79c8ed1073a0c5c03549f19e723b44873839d29d6158c7cd934d23be165c87249e1876e27824c8c3b713e207344c84a15836e041c0684a1191de4bba505d14b05c2) (ReplayFast.packedGroup 6 0x9441258ef4810b1b4ca73402f800601b44eb40278abe182401383412272464c348868f0f321e8c3cd87350c26048c0e287670dc6057430e860901ea00bc1d48ae901820ce42dd8809010a1d0c2ba889c810b00ec0428708818319141ca811d01ea00bc1d487810f0a1dfc3bb883d0346203c2ca9421018215d42f785b704ae17624a2c41919911d0e3a18843284107260e48d8a9277457c07680f091cf1ea413c48cd90e205348904341868247e241fd1bb15be25145d8481b9a7225148dd4225807e08949c946d384a223322cdc45f27c110be3698f3487370e6c32883c082af195c0ab85330b3502d605a86b0882b0b742114095812a03442174067805a24049a680670ea1008601084148f0f073c4c4476d947626f223fc01508fd15ee00e857a8de303b4951419581da065236dc051127517964c8851513c1033e2f280ce8c37178461540f98d4203e22f9c1db195d15ee00889be80a7160c029445d8ac2540c89241c782d2249c94d925f083647f42e08c490dae1b6c3b6816d188217cc37882db08e211ec2bd899d186611740ea83d50c3607640e38a228c37249c05480a1000d17ce053862124be106c36b816d21f615ee05480d08a1f2dcc5b6878708c2143a1b8c37116062b741b78a6c8ad330842798c1887574eec19542a98c361e1a151c2a91845077e0ef90e283fb00a40168e528383070437b86f917d5070662186ff17dd05262ae85692159026e7a3809b1e5205240e082a31cb207f4774827901b61d520e0cf450292070416b8e5881373d1c2f9809b054639642bd83fb1e5e239c1d545f381360a8c007457b813605242d843ab849a0eac77b4209a2da23f204dc09b0412396401a8f451e8e3cdc2fa857b109a3cc479b8149009e012470e8f2e8af73d1404d8f47086a17d40a48c1c8ae704cc9ff409b8412026c72c42099e8a070641f8208829305240e08f291e8e07f440d41c1800627d477b803726fe023c7a381c1086a3cc40a48e5904a23c84957913d015649847a08f3725be07f41048f4508a63cbc134843b0be507060a48e59107e0874774414980060a8c7a28149009e01347978ee90af6087c0e04149813615cc79781490af515ce52080030ae63ca40e0c1c11e6d15ce520803300620a8c7a285ed132e03142b98ee9013637a493a4a4185463d146878229043e3c3477491850b1e24ec405457b9e520a8c7a2855d0bda29042bd939694830a8c7a2821f1dd2013404d889293eb09347a3483f83fa3d1a3acc9f50d890eae014822104de3ba412a821d26ee1d64882871d0e9201141d581f49037158472c883f0f461c7c774800f043a137e0229537075704e4150833083fb09341108ef683830a8c7a2855d03821fbc79783ab0af210d47a38f310b724c6421d81fd1021070626f809b81363ca41fe8f3d1e6e03b41518f4503823c34114865f04f225e413792f3164e11843d0d267167d07063d08811220a026c79483fd1e5e0a8c7a2826f04aa07045958ee8838321c40a5814d00de026c794826f006a03b44448d0f03811e861518f4501363ca401a80ed1112343c3d08229043e3c34774804d00ee05340a5826f0383098c0e088f7150d1e861518f4501363ca41fe8f2f01da157490c93968137026c7a3457b9ba2206204dc3b9049a3bdc047803301da02bc04d843685470a8c0768f470137343c12682511dee3c8404d85c715be46ec0758c99006647d45be42a3854603b422c82730f4235a2151c34d1e5215a40188f3727163cbc1518f3108760f0c3cc87a5222e27b49bd8ee91c923bda151c0ed1e8e0a8c0198091049a09440558ef71e4206342e391bb23ea291456f42a39e8e0d34794938b1e5e0a8c774804d236e093477b42a39e1a00c42b483c30f32441410d95371582093415082b105460b4c77b8cd5029d0c06019959e84133cdc77482250af600fc7a3934b1022206440d91050e3a1d4c10480450ed60b4c09c82a106020cac7864a058762003a2e4c3f708b50ad623f86d50dba172415a4a01953249a24d8c27904de1784135492583b201b4444818f235202340b186e0911b01b4444803311064dfa425c25f04dd20ce62b8b1a8be717cc592426988aa09a422b474d81da003a3a5c5f50189151e15880b885eb085c2a382f4866f4bb419b431d8e960c741918bcc8e97281418f8a00882b154c44680ce875f01b420a42138daa1b341d7821283271be418f81928c1706dc4b28033250117de0d6898f063e277a2cec06d066105ee036817a840f0bec00741798e9a47220a7ceff0c1640f45208f65043e15ec4258e91040e15740a780450e2a1c7c882881b1b1220cc2ce414f94823d944258e91007e40c4305903d0aba4cac80a814f054215ec10f8139124a1674408910525c20b4c195414f807e1574995857b043e1dac0a781790e921d2c09f91050e1a4b842ce942b0c8a17dc9aa484b909600b477f484b840e29047b2860b207a15ec10f855d206200cc81f85f50b3a206c3a99109049a09441508a491f66407c5ca940704de21c412f884a924b40c4305903d0bea40fa103c0ed1dfe00b406d8a411eca182c81e857b043e3a4401f80650e2a441466d82068b5b160c1fd85ac920b03b41ff93f08c17182c4828e91124a114c811492594823d9477f89251495241630587a181da183e1ff803327e1182e5208f652052)) (q (ReplayFast.packedGroup 6 0x1b22239c6a90d4e0ada1edd21b19ad0f66094814087770544197413d99ba457a03ec3750cb900162b5845d0aa5000644f8001117a01f4002813f07750006000804f0066001438883ba8003000445140058002228c45f807d027a00141fe868e800b04f4456856f0a16129400288ab11521da49ea43bb8a1214149da9348800300042858509117e227c455856107b200cc07683bb098a1e6409c87a507b600e403b43d9800222fc45e85610c621e943cc946900f9001627f813c800304f427f889f000222fc00287c90f4e1f2c3d9807d098e22f41ec843523664da445943d9915a142c45493d511550016acb807c8003142c2838509000211d423980050a5d000628585090f921f343d3879f07b20f6c29680008a5f002c297939107b5168e2d186cd0d960ea2347c8bd1b8213fe24688a6898f1424282813f0f5618c2262c50b0a12141426387d90fbe1e943cf868e827b229445588ad027a22fc6fd87f30f3e44e403e413d915a22ac452807d09fe13142b688b3057e1a546fd87f5106a04f444f44ff886a13fa262d12b0d6a22cc26283fd113e1a4445144c5917a22cc34a84c5113d1ad628585090a0a46cc1fd889f117a228c09f8dde89ff13fc45444c58cae1424282822b098a1f7c3ed8817105e4432348c5090a0a195c43b93688d1f00041ed46318a161424ac7462f8e0a168a30fd28108b5184e17a89b08c1f4bbc89e419383a6064a305c011003226a2304c1d3225d17ce60a8be31842265405f86f306ea266a2f7c12b22b5176631291cc8913009424487e48977076c05182cf0aea00920e4c6f909760722086c10d0011175e2ef91a68ba72c043378b3e8b9f553c10d82291f2917364b68aad08c62ad2138c271130d0bd613882f48b8b09c469f45bf84e21d62078c27101e116ee138860a81d309c407445b784e2202a2d6c2710fa11466138851889cf09c4273435d84e20d7219ec2710679025e138809682a309c40a8459f84e22472021c2710085165613889648b1b09c465a457d84e2268a0d9c271036515d6138886e8abf09c42f9450d84e216fa07fc27101fd134e13884d28a0709c461741e584e2079227ec2711931138613889ce89bf09c44aa42a584e20a92006c271001912ae13885d6893f09c42cf449d84e2143224dc2710a0511de13884e088bb09c4255443b84e2127a20bc2710939001e138800687bb09c41ee43c184e20f0215bc271056d1046132953a87e71194a6543df82be21721dfc2710e0219f424f43a9a5c611eca9c439584e2000c444913d0782176a1bdc20d04dd0a460e78a56841f163410740f98bc20fcc2d385a5164603e2134cb69000655fa112c27101e252d210fc13f08b90776138956d27b618ba0e2c1d1038a2aca0c8c85b0281055e13d8940824304844f1414184e207644b141058252456a072c27106f5038601a87ec817b30344ac406191ee063a023d2f315be09a2015c5df25e60502004c02b1e1e002478e856d00c247940158f0f078a011a032c517145e11dc58d406180563c3c01b806100ca026e21a959e80cb002478e802b1e1e0d342e78f15006e0184789806507f63c647888191087602041348b931e36145c592406580123c740158f0f069a173c78a803700c23c7c1268eed011e02045708d8f149e446c03292df05dd019631081dd0d7a2512022c059236d002678a8f1b008a39440148593138a3c7c2b1802b1e1e01842fa8037049a3bb410280811e2605dc2dc80bd1022206440a91170e3a1fd440f85cd0d2a026c2468f171a9a4f5420b8009220e019205ec0450b26271478f824d1dda023c570802b1e1e081401b80610102293c88d937f0bea158c98c84111e223b8c1e29578808f3c7c0158f0f00c20934776803726fd01160158f0f008e0f14022404780563c3c0308047008a3c7c2b1802b1e1e3c6c21a8f130b723c542fa80bd01361a542e6881d0e1a208441181571e3102f60158f0f008a3c6c21a8f15006a018478f848d1e32353428b824d1dda02040478119172630e2023c21f12ce3b8a022cf1f008e00ac787803500c24dfa015cf1f00563944022804d049a03947764047849a3bb2022c0451e223b8c2be804726921e643d283df093600ac7288f1513da3c4c78c86311e2e1e7c3f980610d423c6c28b80bd020a4e841d884cd09fa05dc50740bd808a3c4477193490f321e9478a89ed1e263c7c126883f1dd9011678a8ee31e3e01143a58f1c808b00ac72880610c1d00ae015805d1e3e15841488f1d138a093477692770f321e8c3cd87a5220a1c7c3868f19072a3c443ee8ee3018a08946c480450bea02f48cf81cd0e420382148c29100c209e2148c02b00ba3c7c2ff8601001e0efc3d1871f049a3bb41098ee30b9e137a109c271236e097400c82130b8907be2b685ac80c33c542af80ed00c2103406d80ed1ca2018478787551dc61614076806d0006003c8ba89fe80c3157c0768e510052036c0f783fb1e2201040308ee30b9e15f403287150f4a33bc4f6857480c301840f7c0ed1ca200a406d8f1f1e3a17d414881ef1dc63c4412683a880c3000c030457588722434789455f81da000c78f839d1e3a17d44e28b0e87531f74776439784e224ea1cad34f2712130465840538bbe014c6b4434185b6106c6ba4307872e174a033c2bf00cd095e183861f1479048e37e86b48183) (q (ReplayFast.packedGroup 6 0xcc1268fbf011e0b541288191208510b62168003180e431c0d381af093e003a216d0c708570b5c0074365941228c44b08365145102664148099085a10ac0498334886304ac95c41198862138c08c911283df000c0f7443ba68a2402056c4e9226202b219dc09d10c606aa179c5df29750ade9bf89b083d70adc19f849a82f7134c0c68594824f0bcc093833b01ce03bc20083fb03d61a8416782d102f615d43729473073b01b419741eb824e0cec04e80e7006e06ac1bf849303d60b34156c26f04aa0f5c3b141eb83d6218c9ae412785e60f1401b833b01de049c1568003080215b400790c70aed0cee17983c5006e4dfc0cb84010fd631e4007808b059e4d844d8419785e6065c19d888905e6100401b826f01a606ac13c85a5001e4f3c3b1808f13610cee179801f0fd5026e01b809a860b000c2d5429d97ae08b209bc1370ada114c14e42f385360e7419d82f30ada479401b8305062a09ba19dc2f30ada44ac01b85b10b5e09bc30080030b0a10ec18a80a1149e1efc4d8431da1261a54847431593a20204368430586fe09e4300834d0ada16bcaba843b19920b0c13791a113624a0419742f38ada15fa14ecd5b08a9002e9a687510016329a120c2411dd6023c0f48f0b04a23c044638e4f006603b4993819181d6501c1ee84ab19be0642120c24d1e15079e19d8cc9011e33542a68241053a4fbc2c68015025a137c5ca40598b1e01642704089886a00dc04880590b1e079c91480af098a03bc04484e084af118412b421b8006222431b863d10d506d686d869721b9066e17d82f3060a1804119884725f2000c0cd82a11112483c2f2889104de1c2c00785a500ba0ffc1a6861b25e6086c0da85350fce2fdc37f831d22ce4924306421b9122112c18a846104363e4a225c891120e11843d843058006169c38542f3908e09bc1058281040d08de2958232838b004400c82f310fd04be6919541022d030e55b812f038a000c4b68237137207340618aaf0982298402f926d0e721e3c6c58a92846f071455b823701862abc001896d15260c14559812f0cde118455692110f1e1f4ca32862504de1844191c3d50342128a182d1b9038908de0e280c3155e2adc25e850a838b030c5578ab7038a130425e89b92afa2aca0e2cab714c22a8c55a812f01862abc3218cbf10861e54549812f11b238d4225896c825f2a4c5de8ab681872a7455b812f12da07145598a93018626e419084c309ae1ba41b0878f08c22ad441e8aad046e2a043c18593060908de1f091d3036e08da182c12f12da07145598a93156e030c4dc86e908c22ab41f084d70f1e1ce4681805d081508de328916a83f30c8c3228d03023a07e439b41c5a58e08da097c003025e07143678b5d158e4a5c11bc30515710716530812f000648845638b5d0dae2adc03689b91566130c0e28ab50dea2a4c11b93b90ee904be55b8003156a1bd403689b90a322acc9f088070f2a04bc53045198a32000c55a88d1252e2ab455c85d11a11146603689b900062ad455b882b0f2a4b6c549444b80da26e2223c5cb13b50c164688aad060a2ad400191b912da26e454980bf0de62adc1908a6100be2752182c8d1155a2a4c2e58375115e078c4b64237839e0c84a68879310062acc261859b0a4208dc0dd8a9d155a2abc1f0847b0d8d04be3c38a9281872a4c036896d018601740978a61150255045568519063e2ada061cab715262ef437c806d12da074c1d387930f720c141ea83e101862ab42258ab4860b1be4036896d03a60e9c3c988030f1e20f4abe8ab30256366c49e8447156a466c26888c90c821764330412f80da25b4444805d00e629841828519155a20e41f086dd025e2462223d1b91566055494091a905f62a4c296844710ad14b6036896d025611849298aac888f46e48f6812b11424ae429684d081872adc37c806d12da074c1d387930f72200cabe8ab307aa0f845568519088e030c02e840f235214bc14984d08a5f01740aa91ed114214b6296863b0bb60e6c194452d8e0212641e4894e8a3302fc28c86b7156d146621c80db0b9a1184285d1b91565142603688890c9a160c3f040678ab208ac03345078cae00b415f8901257e1d3c29988230ef112268f880590911129e5b884a702be29d2282cb790b962dd227fc9130af913b624e82ce895f06ac257849087470b0c1d144c78ac6240434a8554890f000c444841e88e74e1c333435d89664c220dcc54d03710bb634084ed090e23f216ac08f25c903a6162835d00d1036630c82c705aa4de49f780d900da0cac07442d585aa1864163847305da0b849f780d901d303a400742d584de07ac44d429b869a003a133d1b3001d036613c80d90d5207ac133847305aa17742ed42998e5225aa133c0b50d4e1aa406c8a0f13a2086430c82c705360cec0f5856b0bfe105c2cf8a051531036630c82c7016a274414e40b58c3202d435383850d520e0c14e8299003e006c09681ab01b214640078cdf0501036613380d91305090612f8240816b18e405a40d98bbe03621bdc01b093902d613c8701138e02d43b28a72816b09e438089c7149e363c30c81eb259602d4263858d03b20cc41bd44c7858a0dee1bd82f687770eec13744c581ce157a25fc003111221aa183c26128f106d66048a0d097e06d2000c001060d009e0008026834700040d144758002) (ReplayFast.packedGroup 6 0x28c04e80cd06ea1d7411f8a030f1a1064412886325ea28b49c08ca306fe24520d3c0d70bd6060c0d381db0146027402c8cc2834f021c13c4157928e28cc5c980c31432048451a808714622214504926b0f261e240f181571452234429385290d9e06940d4911b08b6103c1f1923b145a08241e481a70b2e27320d3ca09146628ac32181c90c4a12620abc4391412048451a80871462258428880bf0dde1822097c12106ea28d2090ca19258e04840438a31141228bc0978961179e055c35f80c306e60fcc1b290f5260504be5178121010e28c450486fd025e030c9838793100606b498181a7124630444888a2c835b04bc0618a2f1412021c1b9879d0242532c35d81ad0636086c0d38a2a843728240438a31025e030c1b98a330c8638e44e641ad9412021c518812f01864c1c3c787d314660484a308b5d19860c8c51541a790a62d720abca09010e4a74517823712c228c451986f5076e0d843c593030efa491c51686b306b20e141c189e3140646c48ac815713e504be09781218c760482097ca09253a28cc4428121070a518409780cd13b2027425d412f945e021c5188a290d4a2732090c9e303da273204ac5b3000602d43564087928e28249338a2f0dfe021c001896124221e4c401812f28e228a42ef888724ce28bc50492110dfe04bc6b5878f107a286404a8625146604849828a2a812b22140438a1924ce28bc504812f1ad648443c988030006258437f947114524bfc33a849902d245b48b983cb07924bbc5a489eb0c6a109404a88fe825f499c5178a0924221e4c4018a190dfe021c001896103a64c0c09781210a4638fc50b4121910a19d426c847b07ce01c40d38121079218f4247412f910a13dc4438087a4ce282451786ff139a000c4b088851466251c3bd878f0f2620f44018a190b4a169c0438a2908c251c442b9303034e1c0409741a78cea090c97f412f8b4e16942c988ef129e0e5431286410cc1021e50489cd000625845178a330ef61e3c41e89470b2622142d285a7034e04bcaac80870c4a253a097ca33145e27342c98a09260604bc87a832f13e62774007805d045d069e5198701010e11b49814087945e282444284731ad6190c97f8675145605a4176404b809601dc04391b91b62251c54d81908097003c1a680770e0a012c30192712a76173a03bc267034e012c043821925de221c03b8b1f1636339c4be8d9b091a2c5c09d84bd21a101de0258227006a000c2e7804d00ee337c2f68931044206b41ec8ae3146d06b600180b0834f012c2ff81a7044e069c02585ff0bc2177493a85ce834f012c2ff8b1f12fa086c23e87af15a104ee58d8b21106613e489880c28097099c00185410432069c001804b035a055408b813a834f021c0d381ad1609069e38291b92242251c0d3819109722a6a0d6c08700060a6c025840a810f000c29e404b8fde00d4025897513be021c8e9404b8fde00d415e82190096366c17b8533082206b413f8c51017e17dc2a3455589ee221a2a3c1ad00ba263c37c89d48823337c8e942f7806a1fbc10c804b1112064434f84110bee2b8c470930f1231012e444897f0b321ae4025804d26060bdc42c8190857b22043f782bc83c30cc419481e1240914f63f7800e8a6726944d64531a50226c2297c08f2915140e00f808f0da113fe29882511695134e2b3856321c512be045808d04e112ae07680b0894b028449944a38b4a1b9a24ec2091941121624e82cc890317fc002447d8ade186425f43dd988a35ac5f8434b8c8208642c981c88583000c2c985f70cca06b2102c2af06960814160434b831a062c1a587b5095e140a1a5c2af17560b06048827904de039c2698761281209aa157c00301ca003c157923125de08641ca82c9071a0b244968968855f000c04d849881d721246b4957e8033006400880eb01da501c1ee4027855e009a121c68122c90896966858908b50126a7982ba805b03b4160848d005a01241a680350d42026c1cb80e101e20f14471948b12ce01fc1128a4f122626bc138815b08fa090c24082ef13321fa4aa387472a7e25dc27986710d26309c6188bd307260d2a240d08b211e420ca9e84cf161511f6473802c858300b43d4802d00920d34160896708fa089417786b32a8e54d43f4869512ed11f6004873b12be120217ac2dd05e90b061e2839700590896466870511cd00b60708225001201241a68035058203b401684a3091a11f444089df25de090c1fa80ad13d2249426885f7208911f60768b932afa4dac03b42c1a672128a112c34d001200b41e28049069a03b44e0822507ea0bba112d57d03c601fa043c1b10352337c255404980920ff40de40498d4214bc04382c1079a15b436786dd006a128c42680ed01e2089402484ff00fd0b0601a84a511be0124249848508fa03444b94087806a0b049ac853d01c21a8422a8cc3123245bc043891312550b0621a82c08a5f15bc2528049112514ae00182f289c3320422b86170c321b0a016d08d09c200b2251c2d10a5500b6848907b208214b4159802d284d0bd6037814d0422098c13884a305e914b68488229208114ae32c854689031204848451982aa1a8401989328a1705b46d944e1a082197c84844c5878a0d22251c06f00e605ba24fd2f1188d126e4c9825d0eb5114e0368a1888970f141774191918e3a7483580ed1112))))) (q (q (q (ReplayFast.packedGroup 6 0x764117921300da01cc22892811c3200dc89489b1060e46ec88d8804845f01b4444860a828701b449282c901e2050a10dc54d17861432104d1cd08f107160e28894840b1bfc458417b831a12940bd800e840309e44c6888911de25c4474838503da25ea0ebd2810661072e8f6839b0c9a176c1e484988393080429b8a70835b0b2424b41a78bbe121a0cac06d03290686076919c8027004c28140d981b22002078c0ed01e1025e0d880968047008c23f401b803615ea03ac07511a9066600a82b4818f00440634195835216ea0c0c5e910f505ee07684fc81cb03b40724097834a025a0b6c95d04ae0c3a0abc28b05e104b61c6838b067e0b32091c41b06bd04664448621083617f4071853b01d61b5c92f84e9141e254a075c41b21f6555c0d8829281c7106c0b690ff12b60f3c21b401d810e0004071841b16ee43fc16d83410bfa05b436b847b09ce004400e895b079a10da071c0030002145445b84f9014e2cc2043c67d000218ec89e851501c601b4a3082db20725334043832124221e3c3e993bb0d9a0ea415181a12645038e33e88890c422ddc87f91a7247a237a043d46105b62962000c0e300da502c07180030a2a021c0758001153a2f8c60e845304d2145c091878f0fa60464a30863b19860f54249847108f6548c60b41198006307409187930e7e1e3c39c8b6b068e4e7a075c001109e2a72000c51504d2038c0008cc3010e05a436b8635123e17143728131226211c48b2806d0a2e2ebc60b8c030fae1e540758c21074a2f8a075c23724222f8a000c51504d2021c07180cd01d6147428b891f000103ae88d86d724c100060018c1d03b605a400683d504d217142138425089e03ac3729263182e18d4096866b175e04649448647169a1f5400040eb819a157a071c0870a2a09a442480e30cfa177c5ad913d084a22242ed83bf0aa9038e28a826910922224043851d0a3e145c61084f90186038c60b80eb02ae0f5417d851517c60e9c3c787390fa64a245d7817b064a110a0bdc2fb024255ac9364157837a09a2075c2691112212407185df01d6555c0ab817b08b503ae13488891092177c0c0845b01d605ee06a817b1409060629d888900960fbc00792c302d245b4019864f12b505ee0db8a4f002a05ea0abd367001d038e2ef847b22ca1b54365864907d61a043fb8492810f15a428a82690a3a145c60c84f50186038c424826f25e6264c24d9263010e04d417d915b046d021e0c88b0517c6177c4ca80f9010e0c944968033297503e602f921f033e2752071c91f04d20334071911b08ae1b3c36b85870bc6176c35540e39a7245bc05185450a9e0aec19d8204812b038c04a8b3f01f24b1c0ca40f9812a2e4c59f40e38f42025604a80e31602065458f80950a2a038c33b8b4714d638240d38b3881c7038c28a80f910c22d0c04a8a6b0396055c2359257163e1b7c92c840f164e117c0cc897900da14d42928181100d066622487b72569055e07c8b43012a29ac28a819918e6055a0ccc51501f221845a1809514d6072c0368181100e24bc290845f29e614d40978b2683031e549838b0081c72c7c04a8a6b15e20d9c07c8b4303961454580818112f22c44076819924f62c9c22f85d1040e038a0ccc09514d60f7c59c41818a2a03e45a1809514d6072c94192e908d62c7c06d8b43142609dc92d8b2681f303e458f4157922e2c0207cc09514d603e459c83df160103e6001897901f22c9c95a87250f221c0433e86b106b24ba458040f9812a29ac580826f07be496c59c4095918a055c5a1800312f202542308b1f16222c9c8b985df01f22d1c380888704de271c50884170b4e06b207cc1571686000c4bc809508c22c9c5888b1f1602075c28a823f0f2607243b685c1100614d459c84f30cd902560ab8b43000625e407c8b0103ae02545a3823f06ea1e4c94c8727163e13cc59c800f0b8206020abc5ed088a09e2071c06d1602174c52194f30b261bc204acb010e9a09e4071872f29962bc41ac809481c709bc3a689791602003c02e80e303922c7a071c6ff0a2a08dca79853501c6055a0c0c05d22ce2c9a07ccb1f118a09bc0c0816703322c44198832f24ca0b24162946321e603e49774199800607244bc4181800625e40e4826f0bc20bec58092110f261c9c0018979118a2c44198832f078a499416286370c7a028443d8437256a154c20e8b26828f1ffc3fe87390cf2051c0cc818083932c44462888303b2223c0a9805d00e601bc17d8141160202dc37f89d4835b0c243088bbf08b1069e59f800312f2069c5a38377253247442308b11164e177c20d920d08aa06c41f08535157627ba0d3c00312f219f447485d706b2242c593419584f2078c5a18b47160229ac1bb8b3f0cee4a3c4bc806d23a24a6446094f30a6a117c0ca8b2682af43d4593412f819a03b41f0925524521012090c0871462048451a8157145e28243ce812f01864bfc947926b06ee25843c687912532209441386bb143203b42e588f1088e4bd44e6800f140619ac3608a2d299205cc2c9840d081613bc1f283e31f4a09bc357821707960a0c11d412f824228d40438a310b96055c51781a704622824097924525d1069e0438a31024228d42e581570f3a28240438a31034e28a449185d1025e17ea0d3c1570f3a28245178121146a021c5188885034e277442a896103b6) (ReplayFast.packedGroup 6 0x4a447a85a500da2224477839505ca19042ed81cb09ee1c041ac91b905f618942c9805d00de10041ff814d00e6124405e82a5194202dc425809301e6042c04c82f1264e030c05c81dd0402075423080dd180a3004a358722817302e4391878f13a64ba42de89b2817320f44f880b903da0252061c177027210bc4fc8d0081330264308826e817b2d54241842880cb01142b58329025223d40368889035223bc4744045808a04442b5800328b2477c076806504de000c0098d1102f901164b48111008a09e42d286a1044a06941e28437084210749e482ba808b011436281ae808b25a419882c5008a04442d2826f0d42214411240458662030c08889690d4201942b580bd0b0a05e48ef8003065e0b941e2863724ce101425180450db6105c2df81e50d02046c0cc9430817b06bc0618111078a151419880c322ea21c42a68545058a04444b486a100ca15ac001840504de0cbc5c79187017a26c411c8011010106be19880c3022225a4350856b10e20f1431b84a302f906a664891ff05ed030e06181a580ca02c2061c0c30b0615ac18240c3818618ec0d292c7260506968c4832c81870444061848d0349030e2a58065018604444b486a105f615ac2c9849123660f2c0d489c9096612d447d86d5035e10b42f38353190e0df447541a9a4ce25240f185290a4e170c5ff8a7f03521b3c9d6845b170d0696438840482230694088856b0b5e1604aba8065092216c420b8003016210dc04884e3086506962b5806512d216c400185af0b0616042979267091a0d7415d41118ad616bc2c181bc80cb0cc4032856b23ca0b246c7890280cb0b14164856b0222069416492df000609cc16281c3065e21c42378b8f04ba096c27f80651b0d0186350803700c1070e0d282c9058a0cbc2378b8f04ba0aea0d2c2c925be000c1398625052e070c0d281a913160c1c20291d3006e4dfc98182c11fee092c84643078ad61694164800307f60c1c63c8804860f000c3508ca909390a5e2d282c90d4208942a680031b1e26ec23b829682231a846c78111065d09ce05080a7078a09cc1648637149e10dc18393c908661dcc3628601077626c2183c0a70d424a84251827885ef1a84112427385921a842b5827305ee0fec1e3843509c109ce07683ff25e609cc8b9828085ef0b24350856b080a160c0be82f1844a107421b40c181820022176d53704a21c62160c2c1131d0b362768328858f1ce43e9883d057b07e49d780410de60e44ab384a9126e190c2ac93970af2189c408870d0f4a202429c88130baa11d20fbc1f709ba133c9544079941e01e425792e482df05bc1aa42b594be2c2c5798e0916250a8e1f8832e844b180424041898626062428b939e8423086425c40518422014411242939b1e4632148c49f133d09fe07680331b361c4a005c563027e002ca7042778b422a645e1410f81e6043a017c27915fe078c13f8a69167a09dc0178b4506ee388a017cb3d04ee09fc036952125d24744a65878f0e721ddc41e870304ee01b40178331032100be04a8b1d04fe29a427a8b370cfa2e1413b802f00da036c46194610c76007416d80ed078a047435991cd15ce02944768be10912101213fc0a7163909de01784c3012907e60e787ad1b1503e60fc89a1188a2fc43748c45000631246108bf10642130c1ee81bb186e03e421e847b04ed07e662284c317e20c841b08c4904fe30840fc80f9155509fe3748bf083f3311426186f703f230fc44588070f2a135c5f841f9988a000c4d08461185a177c92d841b16a611541ea8b1300be232c0fc8c3709b22ed213bc003068222da07ccc4509862fc41908d6b0dd2000437b8b13014e03e44d0426781e24b92121ccc9057505d60ba84de84771854563422f988e0c845f6420980da000c65540bd817a2b2208ec321023a21cc3318291262a10fc692415193ce08842c8838704f20d14300815106510816312834a83ef49ac94f923a83bb0ebc57e81dd075e07dc19281ed16c907de0ee83af065201dc5f541dd875e07640a9806d1112220c5fc41118d8a04420cec38704120e320a5c31d2129050e17781ed0a1d044e20281270815042e54c87c281bf55d48f28ba30db2113203bc23b00da07641178e19242601dc312810b0476076406f40778476076403b80df8286054a03bc07701be08ec03681d9045e3864909810b836e052c44686130599037e492823b00da222411b81d9045e0d6447b886924260ebc0bb82a10272067416481b7024a04ac446888315c609040c881130e5a1f6c08580df075a145c58d40df80da0d645718889076204e406f84cb040a146c02e89b103ee20b4484410b821641ba06fd38700ba222429989090c7a18dc06f89d50a2e02fc4ad8c5081bf037c3918725107a1e44330955d0f89042e0ee89b080ef090c03b810a84af197c04a410b80da22240ec823b124a0674441888d036e0b1c164921302ee0a8409c8ae30482044c39587c7032226c487e834920aa1234832810b202501de0368889046e0764492819d10b6020c117823b024a0ec4441812b036e0b2490983af02ee0a8409c827900ee155c07f84cd15c6090408987450e5633c48264243847601b444482370486050c499424383b2484c23b80f1012204ac166869b092508ee0ec921302aa08ec1ed8ada847701b4444823703b224d40478530846f)) (q (ReplayFast.packedGroup 6 0x4a6444876310b61c2a062c03104a209bc2f6814504ba04a40628f78825309bc0a2808f04be0974094803104a206ac0bb859304de10242ae8003111217b49a480c50f463b943a988cf1ed61d8c05480330176399c51f887c828b04a40bb8031049a09bc2f684ff085e4d2406287a31eaa1d4c13188cf035628dc1718329065e0a8409c88f2825300c4128824d0b2609bc2f08887000617b49a480c50f461d4c09d838d054237343b58d07025206c45cf85f1136228dc2db8e7c827713fc12e8f788253164c13785e1110e4bbc00182290252097416a80ba825313fc6598a3681b304a40bb80d9287e12347fa40d989fe00c41268ef10ade0aac06c8fae8253164c933800301364bbc01b81091112155407b8866821322245a49261141d038600188890aa902b61dc8079006217b47788fff1ff23fb42dc84c6812708cc423897f038900c6049803100f202542c990d525de000c444865721c6155400590db24ce3b2c86a8079000622242468f35027602b409f80f7111e21e2049d0d5006201e4005859304324bbc001888901c209fc04a865721c6499c86d94f9091a0f142aa813a806300c4114825721a900c682f80310aba164c2f680931f2e07ec63e40938772164c00188890212024c4f489c105ea098c2db41098b260ee42f68ecb081a04a408490bc8253163c3ee890f055e13fa06fc13f0c4501ee0cc90e1028a4242015d4a100430bac2f6892705f6008406f856d02a900860018021002211345d182eb051e17b449382fb043249fc1378409041a197422c8be3083a50742a940219746113417582fb004204a4001822124fe055c10c9575048e23e4007402185f613fc00ac0e5001d00465d182fb034a113403682eb035200ac8e285df183e005400894bb001d005603691c50bbe008400a801f00f6119c146820f0e36450c2e4402180da47142ef81a7035e008493183f70b1649fa0d7c28f00da222497c835f083a1d5c1f5855307a2055631e849880570694226806d03522e8c17582fb063e2c341778b050056450c469828d034e00cc0aa402b80563414007402b80562bb49798d69158a106c9208b0a805704a4144943b02ae0864931802a83530a4418f880c834b55f4226419d9106054a03ec07d0d39014697980508333317c799415d82ba068a0acc3b902b215842ad800521bd065600091d082fb23745af41798b962d020b8c4cd29b608d427a8a6c82a30b2c002950e82931a640da40f789a20f1421e407984de002c07b807881ff03c499340f781ee1ea41a680ff01ee1ea41a681fb04a200b407280f10fd505162b780d881ef0d342e7825d062e08a451b4079801603dc03c40ff84c6099412e825507ae13fc01b8279280e4bbc4438cb303560b8c9e78763065e0ca429d80a100ee44aa07bc26f01fe02ec12e80f7049a044691590de81ff002c13780ff000a09541eb81110006549c12682510e3220ec08dc127006e023c1988b951269044613c81270b3903fe2b680ff23bd042e16e837b19c503fe12e826504c610b407f4107800610b413181270356054207fc00509fe049c0d5819c81ef3fec1158e7c81e717fc30081ea818f394c10e8ee480f30a6c113400b99fe3f64061800b044254ca005ccff1fb2002c150807920ea079c81082ab1e4501e615c8f22801742bc03c8eb900523c8c00590aa80f301e483a8251215d01e667f8fd901da3c8c16a8177011e00cc061814903d2006403c80248187001424c40998b9600ba049caf9138101e60798b9080cb19a434288df0289010e1308042801b1b9406389430019016e01b80ae800b016c0028045000618042ff888908ba01942518079001e024c21b85c7013102f611180b980320a0204cc3b5186a09ba049c045001e00140018be480f3011414d406580060014022870a80b70114215400580da2224022800502aa00cc42688f91266283a010ccdf08b50016022815500e60ffc200806f19be01b444481390ad6016c30085ff0b4a117400285b500422f74ab691b706320504032802501060ec450082770f7a03641e086830d02482c1b493a10542002404284ff077a03dc84282d920f9019603689d0804317fc03688890c021174022856b00ca00844998080804300841374065808a337c03689b080b7011416b8154808b01144d5804500da222403283250132016c2d28601044a0f14248843704361434646853f096e101202dc0930ad6479402280b900ca0b1416482a100da04e402d89a70012406484c80f50ac64d3403c923480b701148dc856b012655d428494f90b5e160451c91e50172026403282c900da105c4d3805b092210dc271848b087a01ec475405b808a46e42b580932aea1424a7c85af0b06479405c809900ca0b14164834d091a0f3c8d4928111d6016c0b8843c80b701b4444805b10b6041a05cc04503b20194164856b1aa201dc6c78a4f235205a42d7834d196e03fa04cc099008a01b40584099808a019416480930132244c19281d907b60ebc036826f132609a42f94099864a07641ed806d046e065415b40938c760196022806d0ad60ca4032861905ba152c05a82e1097e11e452a94ad003e522a032c045065204a403688890ad623d42d2806519220892032c045065204a4049918d235201942b588f50b4a01b444485db04de0e1c11e85908127011419480650ad6) (q (ReplayFast.packedGroup 6 0xe63a680ef01ce0114269806d01b6020ca9b939310820a8401c873b1b6e150c19382dd067a0b841b18386812f10ec29b84c6810703b40078e5300da020c755809712d23b3204bc0831d563b2c02e806d12021d3c41185cb050e2f64746408384a23b2a03dd51b198101e667e8eca80bb0174001806d005e1c0c02bc07900da01ec51b833109fe0b2402b407b84de09744ab826f04ba01e41dc800311ce0db405d405d800600bc027c0ed04de013c00280790772126202bc06d09fe28dc0ef8331073a0b0c21782d3018e44e2027c079077201b411380bb0ae209744b484fe80830004053806d0006145493c801d138640e4086850e807f428c0278041005a41dc01f828500ae0022027c04f11ce0102027c041006600b401f90a3050a4dfc04080ad004d010602090a300f641dc027805c80ff0884a7f407ba146424401f804f050a2c24047809b0c06016c382826f08b2112a020c279007f00fc016804f2146158c142807b007e00b475980db0e2e53b40208f7f0fba41fa01fc03f0105017603f9536807f00fc0368097024100fe83b80db00ba3dfc0768eb3007e428c1858097801204fc84b408381da3aca02ec0ed1d66428c02e8083080e1f74142408380ba020c83b8eb301b641fc020949329fe10dc3578284810755e421b90771d66036c20e824d1a3e3f443fc8f7e80ff0a1403dc2a100120a9c15982bf012e411c852861900f64df426f407b8566411c15f90a503da0a8403d91f50b8e324405a80b10a5e10da03dcb09011e01fc122807b04e901fe12a825d1efe03a430c808f00fe41dca45856f016a18fa03fc08f07724d243cc910500fe10dc8dd808308460cac0ec89d081074ddc83f82d3052a080c1d9803f1d6501fe654937529523acc16989e4809f53fc02790a280af0b5482380270e6244641fa404f84420a12025c889006602040b7402780fe012c02b8105004d012e025802703b2000c444819c8097012c013824103b204e403f8177000622240198c79015e32a4180808f011617bc47b80830e1e18cc3cb84910f321e8c8a48ca1222e23cc58c8a1d099a5602013c04f0322009c03f926719e6321a027c02700fe0c6a013c26f004e0f1421b80a9000622242f083b50b3205ec61a804f107e171c20192650c32128a05ecb9d171a11844c240938432000c44480a9078a4994050863d142a037a03fc07f01b2024c97c8003111217bc07985a707fe066c13783b50c0200142ff80bd0372128c11e848481e7000c44480930bde25fc01985990266013c108409380fe01dc03f92670126066c0c880050c59024e03f92670126045403f80030066507c5cb80df8006222493280a1080610dc2488637009e303464284830761024e06f91710d9a024a06fc19101b2499c00180df003202a410c816d014221fa06fc19124ce000c2fb80188127024c0c840d993d201dc4e040c5999e00c2055c247136101fe0018033004e23e40728519015501ee4438c90806309a400c4027800601fa00cc031004e006486f825121220c5c584860301b218ac03d800b0442212c06295368173088405c40d984420b2405cc1e704b101ee013803121be094479983170ac6000c2f683b9013614bc03c90d9218a05dc2dc84c721c201ec246943f2199009e00280270e7602e41dc812700f21acc06c8adc8173006401380b9000a1cec27f86010bfe084c06f82ed0015037e00590e32a4e27dc79a40b9804e13fc00c8003069a0e5c13380ad84de00cc04780031112097c05640278c02001400c826f004e0d340198871072e03c448280df25e61522013c01904de001400181fd0172077c2178027020e431c2c2826300160b2c0d58a0f042e338c16983c3018f1e643b3861d1f5e09348174027818e056401340c7803209bc05c85ff04d60014001800b032e075a013c01904de02e42ff8183002610bc00281df0c02000c1dc802705860ca4170859f01e60e242a48ca8804f44e46db81fd06b217b43d18753021e07d4063886d03923b1c10e80271ec1043e871952709a902e60018019000a030c444811a803300640a48003021e001405c84ff03e6003c16a82d125be260205cc0190171043e00c8031043241740078093800600cc0494019828a04e40a48031000604a486f831720ba158c79982b3001e023c444803300320b540128177021d04a600188890296023c094414b829228dc00281df05d2196c04a41498292052c05cc0b9001d052e0a4814b02a6161436d807900062f740d58a0f0162274400783b9000622241d8843682a7054c0a4800f0172000c66f89b082a705240018889001e00cc05c808f10b62e540a9414b80620c5c11085ce829300c40a490df04a214b20a4c00f028a13fc00182d50336417c1289040828b13fc0478003111204a6007803312660b5206fc0e50b4e16940018033280e0064482888904de0e5c13380f104e24bcc21b8077004a097c4a68c63065103660a4814a818b023c001888900f202ec1dc8033072e099c056c871086e26bc8dd403184de00c42ae8003049a031400580790136037c12e842f01b202b206fc26f018a002c018825104aa15742f680df1ef200b45128eaa81bf0314005800304de178400987eb04de031400580370006178418a818d280e004c03c8031049a15742f680e503fa04a419a825f085e3d5473e80df05d1) (ReplayFast.packedGroup 6 0x8c27a807f17d1008e03c874d17c601b45038a91136a0bec29087ff0ff61ff40a387d30fc619e40be922d1782008c66194a700d651842078be924760f72011c09f014a01b450383d500f6008c5f3407b89522fba011ca910dbe008c5f489a7194901e603687ba800f01a43a682fb001601b400380018002045ca9840078e9a027c0528069019a0bec03c806b08360b6c36b807f1ad601ec68b815b09e203bc003407f85b6178c005851724b22fcc12140798e9a0bec034807900f635ac21e807f1986525494588de80ff01a404f80a500fd020e3a694610eca06b4914885e80ff01b44db8023154206ec55440238e9a01b41f6802500461b3436a8651075501ee036865280f31d3417d92110f261cfc3c78739001601b41b983df143e06245b880791ad6130c61e407980f210f2034c74d05f601b460d8a2117d6029c0e78e35154a18143c9878b0e7e1df40348c391c12057c622817f0fe201e6a30885f0c7610d424c40698872002c06d84690f821fcc60d80a7154a2fac0368a21039e133492d8b4f24b22f4c992806880e3002c00180c880d70334a63406589ca137a02fc171167608d459a405d8016000c5e440578016000c4184053814e00e2027c0e701460cec531403d87260572015c02b007a081c7498047808a126201ec02b1d5600dc75a88bb011e001475b8127007a4dfc297809b0d663ac434a8009149e0afc13e8985017a2e341e292df08c6004201ec02b1d563ad400281271d6e22ec0478037000600f48cb80b307f600245c98047057e1f3a01ec00300563ad400281271d6e1acc00482bf078a1412015ceab04b600f4027802b007e3ad42fa855d0a5e005404d81771d52002475885b900fe131c75b856f091a3ab4a1f82a105562f1c745404f80563aac12d803d006e023c9bf852f0136293c13e8b931b4500ae7558003007e3ad42fa802b29fe00ba01eceb51d4a00fc755874b1cbe00ae11088ba8043001410c40158042183c00a82fb0056000c4448021227a1acc1ac867f0cf619ac38088db04de006401e92c70ada041c0cb81371332070432e836b106e05841d0827b066d00f60108498802b00ac01080150d6500ae0018889142244f4010c00501c100764d081d300420e9c3c78739184200ac62580211626074c00e8c37007a46e4513805f275d00f600c80030d3a483420d80d500a635a45bb864a803b006401e862f003900f600191b90d3a48340d88430805730840e98021074e1e4c3c48c4b0bda249c0018c3f24ce311400e802b07ba215c0ff869d0256234c01e8aab1126177c30f928100ca333c1e6840f09b611c48d58205092900f601e918c8057499c00e8c21087a00ac228803d8006006405482f30d3900ae9338c4503a600841d387930e4e1e3c3e98c4b1626000c61b81ff0c8619bc0c9869d0bbe00ac11580dc805702dc0cf8d30803b312c07c8a26802309e45f6802b1882004400e955113fa08248e8401d801600ac62080111876029c13488990146027400e816302ce093c5ea899324822d4200ec02b014e24e41ac801c805700ac5f68b93009e55f4511402ba58e3122008cc1d00ae00f40158c4911720042015d2c700ad0046abe801100ae168c0158c32807b004401e80568057311c3768a23039a24a45f6802b2aba252c3c7879500be0b1a01ed29d1892311c37683af144647f461480bf17da00ac01e89d480af2fb402e83590022310402b8c470dd2288c48989fc80bb00446208057299601740358c49183a106c6aa847b290501ae02e80111882075437f90f90f26200c02b92b1154e071c60e405d802231040ea86ff21f21e4c39392b5185100464ce8bed00ba312494b801080bb26740368a23009e076c0538169031e0d645c9801d80da288c0058927188209a40ca85c5014602742b94011801631041048bed00ba004445a8001003a029c5ba836f154d01765f68209001631048e88195003a029c5ba8aa700da288c0e886ff21f21e4c39f878f0e720624005405781b604646fe404f839e1bcc34688b921f21e4c4018aa7009e2a9c704868d0aa2073c37988b921f21e2c3be878f107a1ddc3e987390f2a24a42d18c33188e08bc4a582bd112e4c8c260805f08e2047403880fb25b22f52027cc4110ea311a01ec05f039e08fc3c7883d0fa61ce43ca868d12522e4c2a885a31866311c11782bc807713940034039801603b420582688053002c00182a880171d3417d805d01b600e402b8563015a0a84137804f010600a40fa87490ea2441438e87f500d609442e5824d00f2025400585bd039e1ba401e81e302f1002e01d804f015a0a84a9b800b078a2bd203cc2550276362401f403d8f161df43c9873f07020e1401e923f00d24a5c533406989f648b201ed29715dd00ee034826f015a0a8402b85630e9a0bec02e806d0006036ca75804f15e6272c38b8391039e38d41288379007600f43c9813b070a068c1c084ea80d309bc0768039010602ec12e807880af015c0348f9680af1d3402b82a11e6a0ae484982bf21c60aac817861927de105407e84de80d3015c1508f35055640bc15f90e30072437c0768ecb0052044406d807b01ce0b4c077806880af3cd40768ecb005200e408890df0aba07d43a8871d01b6435409f806a80731d340228039024e02b201cc00b0072013e3a682fb009e015a056c59d0e99)))) (q (q (ReplayFast.packedGroup 6 0x10342ef801b06620cbc10c85df19ba00dc0018017051a0be4044835e814f001413783030c21015e1cb800d001609bc2f080a701560cc4197837f00ae086405281ab05c601e400991bb00b6103406240a5836e098c5f040578156002c13780a706620b0c197896900ae0e5c0068601024e02940db826301ae00c426484048157002c053826f072e00340c5818d01561c3c496837f00ee0c2401840ab836e4632052c00b04de17840d582e305ce0292053c00b25be0032052c079002616b2000c0010155028e14f86e0803b000400e404b8002012a04fc00105310276000883680fb000403e409b8002042204cc29f1429016e000805a812b000434e408f8002050a043c0010a5d020e000809a81030a7c4d7407f853e050203dc0010cb901e600089b080eb0004a454071800225ba036c29f0fc101ae14f891880d30a7c20f4065853e034202ec00113a1016614f888280af000463c405380020bba027c00113bd01060008a0e807b000447c403b8002079201cc001150d00be000937e80530a7c47b402580022662011c0010101005e14f8862801b0004058400b800209e2003c00112f5000e14f80248003001c5c98001014e001a000c00b002e000ca4c8029000203b400381db0016005c258800d08160f5401e800329321d34036812105f601841f4802300ad00360738007013a028c0ed874d01da011401781ef00b206cc006402f8e9a03b402281130b3900a600580170962001c07380a30e9a01b419d802900a600bc0228127064d00a600b80070146002c258809d01ce06ac099805700da04843a682fb00060f54011c1f922d1005e000893f000e076c04e874d01460334036826f174a1164979801b00b21b9402781830aea0c9c184837f1035001e00180230d8a1d34022806d0662005c19780291992001ca3089ff0c0d001e00180230d8a1d340368331065e005c0228029024e0544150800701da036c1b4802b001227fc2d49285043e090a014c28b059d008e00b80070082008c26f826f002e1a84036874d065e0cc40f1800b000600a401d823b051621440b580cb041650741514029974a217c914803c804709bc00b86a100da1d34197800703c6002c076800311da0b8c16f94ff0046060c11d4023802e078c00580031036116411d40178e9a01b419783310586008c00b802904dd005e011809f014a1d34036833105920b0c197800704de005c47684df239a1f0c10580cb0206124a011c74d00da0cc4011838128c20b0c19780030072017426f82e30c0e46ec913405d8e9a01b419882c906864eaa01cc0ef049200e423b8174807309bca3f874d00da0cbc0f1800305c604d430380131326091c0c083f90d8a00e2011c74d00da0cc4164832f000e078c076802309a2017401b8127275639ac17184de80470e2c0f180030e0e1d340368023065d01763a6806d09420cc201dc1e300e100be07684050001001e0f1800b0006001c01d9525160a2c8458d809500da0484001802f0e9a2bd419881bb28c22d7458b403b83c601a401d805d04de09541eb809f014a1d3405683c5086e18ec24b86b307021d8c032403b80d2033404f80a501de09bc979845910ca02b40418765070200ea034c1e3000e000c017800b168229b4581845f07be0004594927b1675001e03481e30d1a001c02f8003005e1d3417d800b13f61dc40358a4d00ba172c27c83c515fa2c942e88df70b2600f2035c0e3079a49e2034c68d00d22c12003c68d000201ac003806880d7000c04c4007800600bc005874d05f6078c003823100da26d434689fb00d6117c04786ef00ea297457b874101ce09f420d8afa80eb1d3417d9245242101ae3468afd02f24914422400780021a340f1874d05f601b44da800715fa299c1bb88450f261cfc64d818515de056c0af8b350d1232cc9c04007800e09ba034c00303c61d3417d800b00da5494097829c800f002c001802f08be01b40f189b50d1a1d3417d80ed13f601d403585cb0b26102c206806924520e7c00384590f26141c0c38a4c80eb000c017800b08be1bbc34681e30e9a0bec1168d6b14ba2bdc39e818302462bea035c68d13f601b40f189b5000600bc3a682fb05fe0c340978af680d30c341f08af6808303b4008403d81da10340004011805608ac01f400180060004008402984aa0f5c07380a511da137c2808b9f1235008e1418173011e16b417384de8003078c00040078d464ea2000c74d05f6002c0368003000240e4a6681cf29a21e4c401800708be008c61181bb14b1008e00582690006008c45b80a7153e1d34a6682fb00da286c98d8d6b00ea1b7c23d80871aaa000c00594cd06e60e1c91480408047000c005874d299a01b413482fb014e2a7c50d91ee800f002c0008269000e1d34053860500062cc417d94cd00da40e40e794d10f261cfc3c787d303e2029404f80230266137c0ad817f00521d941618c6d0739008e00582690006029c5988c27299a01b481c81cf1862047c011876507022f4c01e84410952310a011cb73112e310a003c001184e17443a682fb0006002ca66806d2072073ca688791104e1e343af87930f121bf410a85f90006002c3a694cd116e0dd40369039039e09a407680a7166207dc61c825304620a0c015822b16190006541874d05f6002c0368069000e029c000400780d21bec0038be31522) (ReplayFast.packedGroup 5 0x9bc05281ab0506304c204820d196610f437582af02b6333c03d8e47013d004e008800f00060864206800905f60054198801f00ae09bc1d18be10bc210240099309002e19540548bd0803f003c004833100220b4c001950f25de0864206801500aa17b46098ce50e0a00fca7f94f300d100460078009065d000e007801f00ae000c00d803525be002402d802f011601e40148011001e016c046802f00ae005419782dd069e1dba00fc3c5000700d496f800f0012007c01b8015006210d40508019043200e4001832f04de01f4029820b02622f84a7f4031806a4b7c0078009003e00dc02b8ce9006227fc032802f00f1007e0b1801f006e0cbc19882ad051a018c24682cf03560864052826e807301946674035806e008c007800900ea00e40458c1300f21c1401d4029809e0062004c00f006a0024014800c806b46e49518009001e00540008019006a014c2ef832500a6014417d8b1315e6297c5e88e0904da03ac5854035802a003c00092ef006a019c01b9229010e026c01c843d19660e3a033c0350022003c2508008806b00540078001134d002600781e1125a46a40358139002a1264914806d071a0024015803f04564d1c01a8067214100d600485ed006a053c55e8097203901b6914835906e20d6c92b80f71cd608844f3834e80d724b403592a3001901ae00781e1125a005417d81bf04321a1c015803f00d6366c1158bd080d7005400781bf0d0e47fc194804107ee136421e838f056901a601583571ef500be01b802e800f002c9338b6516be0064003846108ca2d8c00d8b6680a343f4028402980ee00a2026c04d00bb011409380c2809b01140268059869a1262026d177065100a60058001875e013402c8d51002a0174014816502d20054527957514721a2c20b82e50001017613780591aa2058c00a804d075e178401480450c020b3202cc05701ca01648c6404d83b2059c70c818f00ae0284054805901020ca4137884b04c6302c069402980ba076470c832505f63544527801902b63394609826f0d9e0c24018807b012a027447280a90ce61e2c014877d067208c4135804d2351017602e805700b206ac054838900bf0ca49778c1304de02e446b80d280bb0a4c01980190a56023a01ac05f0202142a010c021001e009c0d040218b4e0a6c007806f07fe0c646cd806d004209bc0678c890145006e01a85df003601ac039808300d2049402e8e4300fd01762ef805d00d5020e03585df027901ae03580c3081901ae01a92810106333a02eccdd264d00d62ef8cdd014e022401a840d004e4c9a01ac0890bbe02ac01a802707fa017403540ab801e022605388710816)) (q (ReplayFast.packedGroup 4 0x10da004c00f0012000c07880110126457a008c0ff0005003e0048219000603c400d8033002a003c00891ff0132004c037814d07f2100c0168061078a29da009c8710005004600180f124ca457a007c00301e200cc00a8871071a0e2402f80808013000c02280588007000c00780450932000c0078045024e0cc4026800d0006003c004804524c90026137800f0022000c0048045020e1262008c009003209bc93385e10442004400780030b0a1b6c30090c705ba338c0858513008100460078003008a0b3c00780030576096c02280152aa62af406089210a1e04fc07a8137077a0212004c0090022003c00a838d00020cc2008c00f00ba000a004c00f000600549338009009a004c008801715e6297c209895115d9005e0078003002a0024026801306664a140228f830d2a23aa009c00f0006499c004804d002617fc300832914160054343800f000601140088565056a18a42534013a4ce00240078003009a011400980190c0217fc51c832525020b3c13780790082010c5e1812b002e333c22d84ad0e65005e03d809f25ba382449e80248027499c00a8011838200745f840098006003c0228331024e011a001d26725de003c009822100220b740048003081a005c1a8801519ca00ac01f822b0091005e11082e325de086400c801506b2) (q (ReplayFast.packedGroup 2 0x9c933801b0066001401182b105a2001c03883110445003e0068009002a000c01085a5004e00cc2ff80050c024c9c011808d025a0f4c1cc838a801b000c0048027001e005410c81a1264e022c0068033004601e417e84c4801f000c004802703420024001806f004e0054977804b09564c9c1b48091005a) (ReplayFast.packedGroup 0 0x2c0018005007a4c9c001800518d600040134005801e000c00680190012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34458 : (runProg 6 (evenMask 217) (s34458,get4 s34458 0) p34458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h70 h74 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R (R Z7481 u108 108) u118 118),(R u1 Z3 1)⟩,⟨Z934,(R Z4991 u96 96),Z934,Z934⟩,⟨Z1860,(R Z5726 u96 96),Z1860,Z1860⟩,⟨(R u88 Z2903 88),(R Z6632 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4078 u96 96),(R Z7703 u118 118),(R Z193 u84 84)⟩,⟨Z1242,(R Z5118 u38 38),Z1242,Z1242⟩,⟨(R u106 Z2115 106),Z5828,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3162 127),(R Z6788 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4474 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1397,Z1397⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6155 u74 74) u110 110),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3292 127),(R Z7107 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4822,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1533,(R Z5555 u38 38),Z1533,Z1533⟩,⟨(R u113 Z2622 113),Z6472,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3593,(R Z7351 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3814,(R Z7590 u104 104),(R u65 Z29 65)⟩,⟨Z978,(R Z5017 u36 36),Z978,Z978⟩,⟨Z1905,(R (R Z5760 u36 36) u38 38),Z1905,Z1905⟩,⟨(R u113 Z2956 113),Z6672,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u70 Z282 70),(R Z4154 u38 38),(R Z7729 u110 110),(R u70 Z282 70)⟩,⟨Z1288,(R Z5151 u36 36),Z1288,Z1288⟩,⟨Z2198,(R Z5871 u124 124),Z2198,Z2198⟩,⟨Z3201,Z6826,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z524 15),(R Z4558 u36 36),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1413,(R (R Z5284 u38 38) u84 84),Z1413,Z1413⟩,⟨Z2477,Z6260,Z2477,Z2477⟩,⟨Z3392,(R Z7127 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z737 15),(R Z4867 u36 36),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1628 u24 24),(R Z5586 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2672 u36 36),Z6535,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3639,(R Z7392 u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R Z7636 u104 104),(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),Z5042,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1984,(R Z5783 u36 36),Z1984,Z1984⟩,⟨Z3018,(R Z6704 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),(R Z4238 u84 84),(R (R Z7792 u110 110) u118 118),(R u15 Z315 15)⟩,⟨Z1311,Z5178,Z1311,Z1311⟩,⟨Z2252,Z5990,Z2252,Z2252⟩,⟨(R u63 Z3238 63),(R Z6854 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z581,Z4674,Z581,Z581⟩,⟨Z1481,(R Z5309 u84 84),Z1481,Z1481⟩,⟨(R u113 Z2528 113),Z6318,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R (R Z7169 u74 74) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z757 79),(R Z4919 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5653 u36 36) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2739 113),Z6567,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3692,Z7431,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z162,Z3978,(R Z7672 u104 104),Z162⟩,⟨(R u88 Z1159 88),(R (R Z5064 u38 38) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2039,(R Z5806 u38 38),Z2039,Z2039⟩,⟨Z3093,Z6769,Z3093,Z3093⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4378 u96 96),(R Z7831 u104 104),(R (R Z377 u6 6) u24 24)⟩,⟨Z1371,(R (R Z5237 u36 36) u84 84),Z1371,Z1371⟩,⟨Z2321,(R Z6108 u74 74),Z2321,Z2321⟩,⟨(R u127 Z3259 127),(R Z7055 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4742 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R (R Z5533 u38 38) u96 96),Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z6420,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3531,(R Z7325 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z791 79),(R Z4969 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1796,Z5704,Z1796,Z1796⟩,⟨(R u127 Z2841 127),Z6600,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3732,Z7452,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3765,Z7487,(R u1 Z8 1)⟩,⟨(R Z941 u17 17),(R (R Z5003 u38 38) u96 96),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1868 u108 108),(R Z5739 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2921 49),(R (R Z6640 u104 104) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4098,(R Z7710 u118 118),(R u1 Z213 1)⟩,⟨(R Z1261 u17 17),Z5130,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2122,Z5832,Z2122,Z2122⟩,⟨(R u127 Z3166 127),Z6792,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z460,Z4498,Z460,Z460⟩,⟨Z1401,(R (R Z5271 u36 36) u84 84),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6162 u74 74) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z7115 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z697 u6 6),(R Z4836 u124 124),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5562,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),Z6484,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R Z7360 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3830,Z7604,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z985 18),(R Z5021 u38 38),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1917,(R Z5765 u36 36),Z1917,Z1917⟩,⟨Z2978,(R Z6680 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u70 Z291 70),Z4178,(R Z7746 u118 118),(R u70 Z291 70)⟩,⟨Z1294,(R (R Z5155 u36 36) u124 124),Z1294,Z1294⟩,⟨Z2214,Z5907,Z2214,Z2214⟩,⟨Z3216,Z6831,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z544 79),(R Z4579 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5291 u84 84),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z6276 u108 108),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3399,(R Z7136 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z744 79),(R Z4872 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5602 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u124 124),Z6546,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3645,Z7411,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R Z7641 u118 118),(R u65 Z115 65)⟩,⟨Z1075,Z5046,Z1075,Z1075⟩,⟨Z2001,(R Z5787 u36 36),Z2001,Z2001⟩,⟨(R u127 Z3056 127),(R Z6711 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4314,(R (R Z7810 u108 108) u118 118),(R u79 Z331 79)⟩,⟨Z1327,(R Z5218 u84 84),Z1327,Z1327⟩,⟨(R (R Z2266 u36 36) u42 42),Z6000,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3247 63),(R Z6866 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z590,Z4691,Z590,Z590⟩,⟨Z1491,(R Z5422 u38 38),Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R Z6330 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z7294,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4926 u84 84) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z1752 106),(R Z5659 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2750 u118 118),(R Z6576 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3699,Z7436,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3998,(R Z7679 u108 108),(R Z166 u36 36)⟩,⟨Z1171,(R Z5070 u84 84),Z1171,Z1171⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5810 u38 38),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3097,(R Z6774 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u88 Z385 88),(R Z4415 u124 124),(R (R Z7846 u108 108) u118 118),(R u88 Z385 88)⟩,⟨Z1381,(R (R Z5245 u84 84) u124 124),Z1381,Z1381⟩,⟨(R Z2342 u110 110),(R Z6122 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3263 127),(R Z7067 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4750,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u22 Z1509 22),(R (R Z5540 u96 96) u124 124),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6436 u110 110),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3555,Z7334,Z3555,Z3555⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4974,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1800,(R (R Z5712 u36 36) u96 96),Z1800,Z1800⟩,⟨(R u127 Z2850 127),(R Z6611 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3739,Z7458,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R Z7573 u108 108),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5008 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1886,(R (R Z5750 u96 96) u124 124),Z1886,Z1886⟩,⟨(R u49 Z2932 49),(R (R Z6647 u104 104) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4114 u124 124),(R Z7715 u104 104),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1267,(R (R Z5138 u36 36) u96 96),Z1267,Z1267⟩,⟨(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R Z5855 u124 124),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110)⟩,⟨Z3188,Z6817,Z3188,Z3188⟩⟩,⟨⟨(R Z481 u42 42),(R Z4522 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1405,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6167 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R Z7119 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),(R Z4855 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5573,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6496,Z2645,Z2645⟩,⟨Z3617,(R Z7375 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3845,(R Z7617 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1023,(R Z5026 u38 38),Z1023,Z1023⟩,⟨Z1922,(R Z5775 u36 36),Z1922,Z1922⟩,⟨(R Z2990 u42 42),(R Z6687 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4202 u84 84),(R Z7753 u104 104),(R (R u70 Z297 70) u86 86)⟩,⟨(R u18 Z1299 18),(R Z5160 u38 38),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2235,(R Z5958 u74 74),Z2235,Z2235⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z6835 u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4610 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R Z5301 u84 84) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2514 49),(R Z6286 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,(R Z7151 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),(R Z4892 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5612 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6555 u110 110),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3663,Z7420,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z7650 u118 118),(R u65 Z126 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z5051,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2016,(R Z5792 u38 38),Z2016,Z2016⟩,⟨(R u127 Z3063 127),(R Z6737 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4334 u38 38),(R (R (R Z7823 u104 104) u108 108) u110 110),(R u79 Z341 79)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R Z5226 u38 38) u84 84),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2301,(R Z6012 u108 108),Z2301,Z2301⟩,⟨(R u127 Z3251 127),(R (R Z6874 u108 108) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4714 u124 124),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1495,(R Z5470 u36 36),Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R Z6343 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z7298,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z765 15),(R Z4931 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1757,(R Z5664 u36 36),Z1757,Z1757⟩,⟨(R u63 Z2814 63),(R Z6588 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3716,Z7441,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z178,(R Z4014 u38 38),(R (R Z7683 u110 110) u118 118),Z178⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5103,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2083,(R (R Z5814 u38 38) u124 124),Z2083,Z2083⟩,⟨(R u63 Z3127 63),Z6780,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4434 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1388,(R (R Z5256 u84 84) u124 124),Z1388,Z1388⟩,⟨Z2347,(R Z6131 u74 74),Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R (R Z7075 u74 74) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4773 u84 84) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1513,(R Z5546 u36 36),Z1513,Z1513⟩,⟨(R (R Z2593 u82 82) u118 118),Z6446,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3566,Z7340,Z3566,Z3566⟩⟩,⟨⟨(R u22 (R u18 Z877 18) 22),(R Z4980 u96 96),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1812,(R (R Z5716 u36 36) u96 96),Z1812,Z1812⟩,⟨Z2865,Z6619,Z2865,Z2865⟩,⟨Z3745,Z7465,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7583 u108 108),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5012 u36 36) u38 38),Z969,Z969⟩,⟨Z1897,(R (R Z5756 u36 36) u38 38),Z1897,Z1897⟩,⟨(R u113 Z2947 113),(R Z6660 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4130,(R (R Z7725 u108 108) u118 118),(R u65 Z238 65)⟩,⟨Z1283,(R Z5145 u96 96),Z1283,Z1283⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R Z5860 u124 124),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110)⟩,⟨Z3196,Z6821,Z3196,Z3196⟩⟩,⟨⟨(R Z485 u42 42),(R Z4542 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1409,(R (R Z5280 u38 38) u84 84),Z1409,Z1409⟩,⟨Z2466,Z6244,Z2466,Z2466⟩,⟨Z3353,(R (R Z7123 u74 74) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z731 15),(R Z4863 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5581,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6516 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3632,(R Z7382 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R Z7627 u110 110),Z88⟩,⟨(R u22 Z1032 22),Z5031,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1977,(R Z5779 u36 36),Z1977,Z1977⟩,⟨(R u106 Z3008 106),(R (R Z6695 u110 110) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4218 u38 38) u84 84),(R Z7768 u118 118),(R u15 Z302 15)⟩,⟨(R u18 Z1305 18),(R Z5164 u38 38),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2240 u108 108),Z5980,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3233 63),(R Z6841 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z565,Z4634,Z565,Z565⟩,⟨Z1471,(R (R Z5305 u84 84) u124 124),Z1471,Z1471⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6298,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3434,(R (R (R Z7163 u74 74) u108 108) u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z752 79),(R Z4912 u38 38),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,(R (R Z5623 u38 38) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R Z6562 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3686,Z7425,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R Z7665 u118 118),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z5056 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5802 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3086,(R Z6747 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z349,Z4358,(R (R Z7827 u104 104) u110 110),Z349⟩,⟨Z1364,(R Z5232 u84 84),Z1364,Z1364⟩,⟨Z2316,(R Z6022 u118 118),Z2316,Z2316⟩,⟨(R u127 Z3255 127),(R (R Z6879 u110 110) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4734 u84 84),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1500,(R Z5510 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6404,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,(R Z7303 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4935 u84 84) u124 124),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1786 u36 36),(R Z5676 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2829,(R Z6594 u118 118),Z2829,Z2829⟩,⟨Z3725,(R Z7446 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z189,Z4046,(R Z7695 u118 118),Z189⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5110,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2108 u42 42),Z5824,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3151 127),Z6784,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4454,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1393,(R (R Z5262 u84 84) u96 96),Z1393,Z1393⟩,⟨Z2364,(R (R Z6143 u74 74) u104 104),Z2364,Z2364⟩,⟨(R u63 Z3271 63),(R Z7096 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z678,(R (R Z4782 u84 84) u124 124),Z678,Z678⟩,⟨(R u22 Z1518 22),(R Z5550 u36 36),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2597 49),Z6460,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R Z7346 u104 104),Z3578,Z3578⟩⟩,⟨⟨Z922,Z4986,Z922,Z922⟩,⟨Z1817,(R (R Z5721 u38 38) u96 96),Z1817,Z1817⟩,⟨(R Z2881 u24 24),(R Z6624 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3756,(R (R Z7470 u104 104) u110 110),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R Z7483 u110 110),(R u1 Z4 1)⟩,⟨(R Z938 u17 17),(R Z4993 u38 38),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5727 u96 96),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6635 u104 104) u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z194,(R Z4082 u36 36),(R Z7705 u104 104),Z194⟩,⟨(R Z1256 u17 17),(R Z5127 u96 96),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u106 Z2116 106),Z5829,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3163 127),(R Z6789 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4478 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,(R (R Z5267 u84 84) u96 96),Z1398,Z1398⟩,⟨Z2401,(R (R Z6156 u74 74) u110 110),Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R Z7110 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z694,(R Z4824 u124 124),Z694,Z694⟩,⟨Z1536,(R Z5556 u38 38),Z1536,Z1536⟩,⟨(R u113 Z2623 113),(R Z6474 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3594,Z7352,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3820,Z7596,(R u65 Z31 65)⟩,⟨Z979,(R Z5018 u36 36),Z979,Z979⟩,⟨Z1906,(R Z5762 u36 36),Z1906,Z1906⟩,⟨(R u113 Z2958 113),(R (R Z6675 u108 108) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 Z284 70),Z4158,(R Z7730 u118 118),(R u70 Z284 70)⟩,⟨(R u18 Z1290 18),(R Z5152 u36 36),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2210,(R Z5882 u74 74),Z2210,Z2210⟩,⟨Z3202,(R Z6827 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z531 15),(R Z4570 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,(R Z5287 u84 84),Z1414,Z1414⟩,⟨Z2478,Z6264,Z2478,Z2478⟩,⟨Z3394,(R (R Z7130 u74 74) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z741 15),(R Z4868 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,(R (R Z5598 u36 36) u96 96),Z1629,Z1629⟩,⟨(R Z2673 u36 36),Z6536,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3641,(R (R Z7393 u110 110) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R Z7638 u108 108),(R u1 Z100 1)⟩,⟨(R Z1071 u86 86),Z5043,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1989,(R (R Z5784 u36 36) u124 124),Z1989,Z1989⟩,⟨(R u63 Z3024 63),Z6707,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4242 u84 84),(R Z7794 u118 118),(R u15 Z318 15)⟩,⟨Z1315,Z5189,Z1315,Z1315⟩,⟨Z2261,Z5991,Z2261,Z2261⟩,⟨(R u63 Z3239 63),Z6860,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z585,Z4676,Z585,Z585⟩,⟨Z1482,(R (R Z5310 u84 84) u124 124),Z1482,Z1482⟩,⟨(R u113 Z2529 113),Z6320,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R (R Z7170 u74 74) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z758,Z4920,Z758,Z758⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5654 u38 38) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2743 113),Z6568,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3694,(R Z7432 u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3982 u84 84),(R Z7673 u108 108),(R Z163 u36 36)⟩,⟨(R u88 Z1161 88),(R Z5065 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2040,(R Z5807 u38 38),Z2040,Z2040⟩,⟨Z3094,Z6770,Z3094,Z3094⟩⟩,⟨⟨(R Z378 u24 24),Z4390,(R (R Z7832 u104 104) u118 118),(R Z378 u24 24)⟩,⟨Z1375,(R (R Z5238 u38 38) u84 84),Z1375,Z1375⟩,⟨Z2338,(R Z6110 u74 74),Z2338,Z2338⟩,⟨(R u127 Z3260 127),(R Z7057 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4745,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1506,(R Z5534 u96 96),Z1506,Z1506⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6424 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3536,(R Z7330 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z793 79),(R Z4970 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1797,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1797,Z1797⟩,⟨(R u127 Z2846 127),(R Z6603 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3733,Z7453,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,Z7567,(R u1 Z9 1)⟩,⟨Z960,(R Z5004 u96 96),Z960,Z960⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5741 u96 96) u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2927 49),(R Z6643 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4100,(R Z7712 u104 104),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1262,Z5134,Z1262,Z1262⟩,⟨Z2135,(R Z5833 u124 124),Z2135,Z2135⟩,⟨Z3175,Z6807,Z3175,Z3175⟩⟩,⟨⟨Z465,Z4502,Z465,Z465⟩,⟨Z1402,(R (R Z5272 u36 36) u84 84),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6163 u74 74) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R (R Z7116 u74 74) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u70 Z705 70),(R Z4839 u36 36),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5564 u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),Z6490,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,Z7367,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,Z7611,(R u1 Z39 1)⟩,⟨(R u18 Z986 18),(R Z5023 u38 38),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1918,(R (R Z5766 u36 36) u124 124),Z1918,Z1918⟩,⟨(R Z2986 u42 42),(R (R Z6682 u108 108) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4182 u124 124),(R (R Z7749 u104 104) u108 108),(R (R u70 Z294 70) u86 86)⟩,⟨(R u18 Z1296 18),(R Z5156 u36 36),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2215,Z5915,Z2215,Z2215⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6832 u104 104),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4590 u38 38),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5298 u84 84),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6280 u110 110),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3412,(R Z7142 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z745 79),(R Z4873 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5604 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6548,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3647,Z7412,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,Z7642,(R u65 Z116 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),Z5047,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2002,(R (R Z5788 u36 36) u124 124),Z2002,Z2002⟩,⟨(R u127 Z3057 127),(R Z6712 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4322,(R Z7815 u118 118),(R u79 Z334 79)⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z5222 u84 84),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6002 u104 104),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3248 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z599,Z4694,Z599,Z599⟩,⟨Z1492,(R Z5429 u124 124),Z1492,Z1492⟩,⟨(R u113 Z2533 113),(R Z6336 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z7295,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4927 u36 36) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z1753 106),(R Z5660 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u22 Z2768 22),Z6580,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3701,(R Z7437 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4002,(R (R Z7680 u108 108) u118 118),(R Z167 u36 36)⟩,⟨Z1181,(R (R Z5071 u84 84) u124 124),Z1181,Z1181⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5811 u38 38),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3124,(R Z6775 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u70 Z390 70),(R Z4416 u124 124),(R Z7852 u118 118),(R u70 Z390 70)⟩,⟨Z1382,(R Z5246 u84 84),Z1382,Z1382⟩,⟨(R Z2343 u110 110),(R Z6124 u74 74),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3264,(R Z7070 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),(R Z4758 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R (R Z5542 u36 36) u38 38),Z1510,Z1510⟩,⟨(R u113 Z2569 113),Z6440,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3560,(R Z7336 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4975,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R (R Z5713 u36 36) u96 96),Z1808,Z1808⟩,⟨(R u127 Z2852 127),(R Z6612 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3741,(R Z7459 u118 118),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R Z7576 u118 118),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),(R Z5009 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1892 u38 38),(R (R Z5752 u96 96) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2940 113),(R (R Z6648 u104 104) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4116 u124 124),(R (R Z7716 u104 104) u118 118),(R u65 Z232 65)⟩,⟨Z1268,(R (R Z5139 u38 38) u96 96),Z1268,Z1268⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),Z5856,(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110)⟩,⟨Z3191,Z6818,Z3191,Z3191⟩⟩,⟨⟨(R Z482 u42 42),(R Z4530 u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1406,(R (R Z5276 u36 36) u84 84),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6168 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,(R Z7120 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4857 u96 96) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5575 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z6500,Z2647,Z2647⟩,⟨Z3618,(R (R Z7378 u104 104) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3847,(R Z7618 u108 108),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u22 Z1025 22),(R (R Z5027 u38 38) u124 124),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1923,(R Z5776 u36 36),Z1923,Z1923⟩,⟨(R Z2991 u42 42),(R Z6688 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4206 u84 84),(R (R Z7761 u108 108) u118 118),(R (R u70 Z298 70) u86 86)⟩,⟨(R u18 Z1302 18),(R Z5161 u38 38),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2236 u108 108),(R Z5960 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3228 u110 110) u118 118),Z6836,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4614 u38 38) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,(R Z5302 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R Z6288 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R (R Z7155 u74 74) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z749 79),(R Z4899 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5615 u36 36) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6556 u110 110),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3665,Z7422,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,Z7657,(R u65 Z127 65)⟩,⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),(R Z5052 u124 124),(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨Z2019,(R Z5793 u38 38),Z2019,Z2019⟩,⟨(R Z3068 u124 124),(R (R Z6741 u74 74) u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4338,(R (R Z7824 u104 104) u108 108),(R u79 Z343 79)⟩,⟨Z1341,(R Z5227 u84 84),Z1341,Z1341⟩,⟨Z2303,(R Z6016 u110 110),Z2303,Z2303⟩,⟨(R u127 Z3252 127),(R Z6875 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4718,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1496,(R Z5472 u36 36),Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R Z6344 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,Z7299,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z766 15),(R Z4932 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1761,(R Z5668 u36 36),Z1761,Z1761⟩,⟨(R u63 Z2815 63),Z6591,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3719,(R Z7442 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z182,Z4026,(R Z7685 u118 118),Z182⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5104 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2104 u42 42),(R Z5815 u38 38),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3128 63),Z6781,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,Z4438,Z406,Z406⟩,⟨Z1389,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1389,Z1389⟩,⟨Z2351,(R Z6132 u74 74),Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R Z7079 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4774 u36 36) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1514 22),(R Z5547 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2594,Z6448,Z2594,Z2594⟩,⟨Z3572,(R Z7341 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u22 (R u18 Z882 18) 22),(R Z4982 u38 38),(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1813,(R (R Z5717 u38 38) u96 96),Z1813,Z1813⟩,⟨Z2870,Z6620,Z2870,Z2870⟩,⟨Z3746,(R Z7466 u118 118),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,Z7585,(R u65 Z25 65)⟩,⟨(R u18 Z972 18),(R Z5013 u36 36),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1899,(R (R Z5757 u36 36) u38 38),Z1899,Z1899⟩,⟨(R u113 Z2952 113),Z6663,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4138,(R Z7726 u108 108),(R u65 Z239 65)⟩,⟨Z1285,(R Z5147 u96 96),Z1285,Z1285⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,⟨Z3197,(R Z6822 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z512,(R (R Z4546 u96 96) u124 124),Z512,Z512⟩,⟨Z1410,(R (R Z5281 u38 38) u84 84),Z1410,Z1410⟩,⟨Z2467,Z6248,Z2467,Z2467⟩,⟨Z3355,(R (R Z7124 u74 74) u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z732 15),(R Z4864 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5582 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2669,(R Z6518 u110 110),Z2669,Z2669⟩,⟨Z3633,(R (R Z7388 u108 108) u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R Z7630 u118 118),(R u1 Z89 1)⟩,⟨Z1063,Z5032,Z1063,Z1063⟩,⟨Z1978,(R Z5780 u36 36),Z1978,Z1978⟩,⟨(R u106 Z3010 106),(R (R Z6696 u110 110) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4222 u84 84),(R Z7774 u118 118),(R u15 Z305 15)⟩,⟨(R u18 Z1306 18),Z5166,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨(R u63 Z3234 63),Z6845,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z576,Z4636,Z576,Z576⟩,⟨Z1478,(R Z5306 u84 84),Z1478,Z1478⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R (R (R Z7165 u74 74) u108 108) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z753 79),Z4915,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5630 u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z6563 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3689,(R Z7427 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z139,Z3923,(R (R Z7668 u104 104) u108 108),Z139⟩,⟨(R Z1154 u24 24),(R Z5059 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5803 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3087,Z6764,Z3087,Z3087⟩⟩,⟨⟨Z353,(R Z4362 u124 124),(R (R (R Z7828 u104 104) u110 110) u118 118),Z353⟩,⟨Z1366,(R (R Z5233 u84 84) u124 124),Z1366,Z1366⟩,⟨Z2317,(R Z6023 u118 118),Z2317,Z2317⟩,⟨(R u127 Z3256 127),(R Z6881 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,Z4737,Z618,Z618⟩,⟨Z1501,(R Z5519 u124 124),Z1501,Z1501⟩,⟨(R u49 Z2544 49),Z6410,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,Z7304,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z786 79),(R Z4936 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1787 u36 36),(R Z5679 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6595 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3726,(R Z7448 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4050,(R Z7698 u104 104),(R Z190 u84 84)⟩,⟨Z1235,Z5111,Z1235,Z1235⟩,⟨(R u106 Z2110 106),Z5825,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3152 127),Z6785,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4462 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R (R Z5263 u84 84) u96 96),Z1394,Z1394⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6144 u74 74) u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3272 63),(R (R Z7100 u74 74) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z684,(R Z4815 u96 96),Z684,Z684⟩,⟨Z1519,(R Z5551 u38 38),Z1519,Z1519⟩,⟨(R u49 Z2598 49),Z6464,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,(R Z7348 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z924,Z4987,Z924,Z924⟩,⟨Z1847,(R (R Z5722 u38 38) u96 96),Z1847,Z1847⟩,⟨(R Z2883 u24 24),Z6627,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3758,(R Z7471 u104 104),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R (R Z7484 u110 110) u118 118),(R u1 Z5 1)⟩,⟨(R Z939 u17 17),(R Z5000 u124 124),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5730 u96 96) u124 124),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2912,(R (R Z6636 u104 104) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z206 1),(R Z4086 u38 38),Z7706,(R u1 Z206 1)⟩,⟨(R Z1259 u17 17),(R Z5128 u36 36),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 Z2119 106),(R Z5830 u124 124),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3164 127),Z6790,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4482,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6159 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),(R (R Z7111 u74 74) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4825,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1545,(R (R Z5557 u38 38) u124 124),Z1545,Z1545⟩,⟨(R u113 Z2624 113),(R Z6476 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,(R Z7355 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7602,(R u65 Z34 65)⟩,⟨Z980,(R (R Z5019 u36 36) u124 124),Z980,Z980⟩,⟨Z1911,(R Z5763 u36 36),Z1911,Z1911⟩,⟨Z2965,(R (R Z6676 u108 108) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u70 Z286 70),Z4170,Z7731,(R u70 Z286 70)⟩,⟨Z1291,(R Z5153 u36 36),Z1291,Z1291⟩,⟨Z2211,Z5890,Z2211,Z2211⟩,⟨Z3203,Z6829,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z539 79),(R Z4574 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1423,(R Z5288 u84 84),Z1423,Z1423⟩,⟨Z2479,(R Z6268 u104 104),Z2479,Z2479⟩,⟨Z3395,(R (R Z7132 u74 74) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z742 79),(R Z4870 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R (R Z5599 u38 38) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2679,Z6539,Z2679,Z2679⟩,⟨Z3642,(R Z7395 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R Z7639 u110 110),(R u1 Z103 1)⟩,⟨(R Z1072 u86 86),Z5044,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1990,(R Z5785 u36 36),Z1990,Z1990⟩,⟨(R u63 Z3025 63),Z6708,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4246 u84 84) u124 124),(R Z7800 u104 104),(R u15 Z320 15)⟩,⟨Z1318,(R (R Z5212 u36 36) u84 84),Z1318,Z1318⟩,⟨(R (R Z2263 u36 36) u42 42),Z5992,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3242 63),(R Z6861 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z586,Z4678,Z586,Z586⟩,⟨Z1483,(R Z5311 u84 84),Z1483,Z1483⟩,⟨(R u113 Z2530 113),(R Z6322 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7171 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z759 15),(R Z4923 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z1749 106),(R Z5655 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2744 113),Z6572,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3696,Z7434,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3990,(R Z7676 u118 118),(R Z164 u36 36)⟩,⟨(R u88 Z1162 88),(R Z5068 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2050,(R Z5808 u38 38),Z2050,Z2050⟩,⟨Z3095,Z6771,Z3095,Z3095⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z4406,(R (R Z7843 u108 108) u110 110),(R (R Z379 u6 6) u24 24)⟩,⟨Z1376,(R Z5243 u84 84),Z1376,Z1376⟩,⟨Z2339,(R Z6112 u74 74),Z2339,Z2339⟩,⟨(R u127 Z3261 127),(R (R Z7061 u74 74) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4747,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1507,(R Z5538 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2549 49),Z6428,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3538,Z7331,Z3538,Z3538⟩⟩,⟨⟨(R Z810 u96 96),Z4971,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1798,(R (R Z5709 u36 36) u96 96),Z1798,Z1798⟩,⟨(R u127 Z2847 127),(R Z6604 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3735,(R Z7454 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3773,Z7570,(R u1 Z16 1)⟩,⟨Z961,(R Z5006 u96 96),Z961,Z961⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5748 u96 96) u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2929 49),(R Z6644 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4102,(R (R Z7713 u104 104) u108 108),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1264,Z5135,Z1264,Z1264⟩,⟨(R u106 Z2170 106),Z5853,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3177,(R Z6811 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z471,Z4510,Z471,Z471⟩,⟨Z1403,(R (R Z5273 u36 36) u84 84),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6164 u74 74) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,(R Z7117 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4849 u36 36) u96 96),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5565,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2635 113),Z6492,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R Z7368 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3842,(R Z7615 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨Z990,(R Z5024 u38 38),Z990,Z990⟩,⟨Z1919,(R Z5767 u36 36),Z1919,Z1919⟩,⟨(R Z2988 u42 42),(R (R Z6683 u108 108) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u70 Z295 70),Z4186,(R Z7751 u104 104),(R u70 Z295 70)⟩,⟨(R u18 Z1297 18),(R Z5157 u38 38),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2229,Z5922,Z2229,Z2229⟩,⟨(R Z3225 u118 118),Z6833,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4598 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1444 u84 84) u124 124),(R Z5299 u84 84),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨(R u49 Z2509 49),Z6283,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3413,(R (R Z7143 u74 74) u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4874 u38 38) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5606 u96 96) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2696 u84 84),(R Z6551 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3651,Z7413,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,Z7644,(R u65 Z117 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5049 u124 124),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2003,(R Z5790 u38 38),Z2003,Z2003⟩,⟨(R u127 Z3061 127),(R Z6733 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4326 u96 96),(R Z7820 u104 104),(R u79 Z335 79)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5224 u84 84) u96 96),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2295,(R Z6003 u104 104),Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R Z6868 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z608,Z4696,Z608,Z608⟩,⟨Z1493,(R (R Z5464 u36 36) u38 38),Z1493,Z1493⟩,⟨(R u113 Z2534 113),Z6339,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,Z7296,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4928 u38 38) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z1755 106),(R (R Z5661 u96 96) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2774 u38 38),(R Z6583 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3703,(R Z7439 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z172,(R Z4006 u96 96),(R Z7681 u108 108),Z172⟩,⟨(R u88 Z1218 88),(R Z5072 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2055 u36 36),(R (R Z5812 u38 38) u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3125 63),Z6776,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4422,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1383,(R (R Z5248 u36 36) u84 84),Z1383,Z1383⟩,⟨(R Z2344 u110 110),(R Z6128 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3265 63),(R Z7071 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4759 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1511 22),(R Z5543 u36 36),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2570 113),(R Z6442 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3561,(R Z7338 u108 108),Z3561,Z3561⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R Z4977 u124 124),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1809,(R (R Z5714 u36 36) u96 96),Z1809,Z1809⟩,⟨Z2859,(R Z6615 u110 110),Z2859,Z2859⟩,⟨Z3742,(R Z7461 u104 104),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,Z7577,(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R Z5010 u96 96) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1894 u38 38),(R (R Z5753 u36 36) u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R Z6651 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4118,(R Z7717 u104 104),(R u65 Z233 65)⟩,⟨Z1273,(R Z5140 u96 96),Z1273,Z1273⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5857,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3194,Z6819,Z3194,Z3194⟩⟩,⟨⟨(R Z483 u42 42),(R Z4534 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1407,(R (R Z5277 u38 38) u84 84),Z1407,Z1407⟩,⟨Z2454,Z6234,Z2454,Z2454⟩,⟨Z3351,(R (R Z7121 u74 74) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4859 u36 36) u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5577,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2654,(R Z6508 u104 104),Z2654,Z2654⟩,⟨Z3619,(R Z7380 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R (R Z7623 u108 108) u110 110),(R u65 Z65 65)⟩,⟨(R u22 Z1026 22),(R Z5028 u38 38),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u70 Z1957 70),(R (R Z5777 u36 36) u124 124),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u106 Z2997 106),(R Z6691 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R Z4210 u84 84) u96 96),(R (R Z7764 u110 110) u118 118),(R (R u70 Z299 70) u86 86)⟩,⟨(R u18 Z1303 18),(R Z5162 u38 38),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2237 u108 108),Z5968,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z6837 u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4618 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1469,(R Z5303 u84 84),Z1469,Z1469⟩,⟨(R u49 Z2516 49),Z6291,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3420,(R (R (R Z7156 u74 74) u104 104) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z750 79),(R Z4910 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5616 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6559,Z2700,Z2700⟩,⟨Z3666,Z7423,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R Z7658 u118 118),(R u65 Z128 65)⟩,⟨Z1129,Z5053,Z1129,Z1129⟩,⟨(R Z2024 u104 104),(R (R Z5794 u38 38) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3079,(R Z6745 u74 74),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z344 79),Z4350,(R (R (R Z7825 u104 104) u108 108) u118 118),(R u79 Z344 79)⟩,⟨Z1343,(R Z5229 u84 84),Z1343,Z1343⟩,⟨Z2304,Z6019,Z2304,Z2304⟩,⟨(R u127 Z3253 127),(R (R Z6876 u108 108) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4719,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1497,(R Z5476 u38 38),Z1497,Z1497⟩,⟨Z2541,Z6346,Z2541,Z2541⟩,⟨Z3498,(R Z7300 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z767 15),(R Z4933 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,(R Z5669 u36 36),Z1765,Z1765⟩,⟨(R u63 Z2820 63),Z6592,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3722,Z7444,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z185,Z4034,(R Z7690 u104 104),Z185⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5105 u36 36),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2105 u42 42),(R (R Z5816 u38 38) u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3136 63),Z6782,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4446,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1390,Z1390⟩,⟨Z2352,(R Z6136 u74 74),Z2352,Z2352⟩,⟨(R u63 Z3269 63),(R (R Z7080 u74 74) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R (R Z4775 u38 38) u84 84),Z669,Z669⟩,⟨(R u22 Z1515 22),(R Z5548 u36 36),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2595 49),Z6454,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3574,Z7343,Z3574,Z3574⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4983,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1814,(R (R Z5719 u38 38) u96 96),Z1814,Z1814⟩,⟨Z2871,(R Z6622 u118 118),Z2871,Z2871⟩,⟨Z3747,(R Z7468 u104 104),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R Z7586 u118 118),(R u65 Z26 65)⟩,⟨(R u18 Z973 18),(R Z5015 u36 36),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1900,(R (R Z5758 u36 36) u38 38),Z1900,Z1900⟩,⟨(R u113 Z2953 113),Z6664,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z275 70),Z4142,(R Z7727 u110 110),(R u70 Z275 70)⟩,⟨Z1286,(R (R Z5148 u36 36) u38 38),Z1286,Z1286⟩,⟨Z2191,(R Z5864 u124 124),Z2191,Z2191⟩,⟨Z3199,(R Z6824 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z518 15),(R Z4550 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1411,(R (R Z5282 u38 38) u84 84),Z1411,Z1411⟩,⟨Z2468,Z6252,Z2468,Z2468⟩,⟨Z3357,(R Z7125 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z734 15),(R Z4865 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5583,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6520 u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3635,(R Z7389 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,Z7631,(R u1 Z90 1)⟩,⟨Z1064,(R Z5034 u124 124),Z1064,Z1064⟩,⟨Z1981,(R (R Z5781 u36 36) u124 124),Z1981,Z1981⟩,⟨(R u106 Z3011 106),(R Z6700 u110 110),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4230 u84 84),(R (R Z7780 u104 104) u118 118),(R u15 Z308 15)⟩,⟨Z1307,Z5167,Z1307,Z1307⟩,⟨Z2248,Z5984,Z2248,Z2248⟩,⟨(R u63 Z3235 63),(R Z6846 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z579,(R Z4642 u124 124),Z579,Z579⟩,⟨Z1479,(R Z5307 u84 84),Z1479,Z1479⟩,⟨(R u113 Z2526 113),Z6314,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R (R Z7166 u74 74) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z754 79),Z4916,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5639,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R Z6564 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3690,Z7428,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,Z3927,(R Z7670 u104 104),Z141⟩,⟨(R u88 Z1156 88),(R (R Z5062 u84 84) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,(R Z5804 u38 38),Z2029,Z2029⟩,⟨Z3088,Z6767,Z3088,Z3088⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4366,(R (R Z7829 u104 104) u110 110),(R (R Z374 u6 6) u24 24)⟩,⟨Z1369,(R Z5234 u84 84),Z1369,Z1369⟩,⟨Z2318,Z6027,Z2318,Z2318⟩,⟨(R u127 Z3257 127),(R Z6883 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4738,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1502 22),(R Z5530 u124 124),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6412,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3527,(R Z7305 u118 118),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z788 79),(R Z4957 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1788 u36 36),Z5693,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6596 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3727,Z7450,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4054 u84 84),Z7699,(R Z191 u84 84)⟩,⟨Z1236,(R Z5113 u124 124),Z1236,Z1236⟩,⟨(R u106 Z2112 106),(R Z5826 u124 124),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3153 127),(R Z6786 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4466,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5264 u84 84) u96 96),Z1395,Z1395⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6148 u74 74),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3273 63),(R Z7104 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z690,(R Z4816 u36 36),Z690,Z690⟩,⟨(R u22 Z1520 22),(R Z5553 u38 38),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2610 49),(R Z6468 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R Z7349 u110 110),Z3589,Z3589⟩⟩,⟨⟨Z925,(R Z4989 u124 124),Z925,Z925⟩,⟨Z1848,(R (R (R Z5723 u38 38) u96 96) u124 124),Z1848,Z1848⟩,⟨(R Z2884 u24 24),Z6628,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3759,(R (R Z7472 u104 104) u118 118),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R Z7486 u118 118),(R u1 Z7 1)⟩,⟨(R Z940 u17 17),(R (R Z5002 u36 36) u96 96),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1867 u104 104),(R Z5738 u96 96),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z6639 u104 104) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4090,Z7709,(R u1 Z207 1)⟩,⟨(R Z1260 u17 17),(R Z5129 u38 38),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2121,Z5831,Z2121,Z2121⟩,⟨(R u127 Z3165 127),(R Z6791 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4494,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1400,(R (R Z5269 u36 36) u84 84),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6160 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7113 u74 74) u108 108),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4827 u96 96),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5558 u38 38),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),(R Z6480 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,Z7359,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R Z7603 u118 118),(R u1 Z37 1)⟩,⟨(R u18 Z984 18),(R Z5020 u36 36),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1912,(R Z5764 u36 36),Z1912,Z1912⟩,⟨Z2966,(R Z6679 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u70 Z288 70),Z4174,(R Z7739 u118 118),(R u70 Z288 70)⟩,⟨(R u18 Z1293 18),(R Z5154 u36 36),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2212,Z5902,Z2212,Z2212⟩,⟨Z3210,Z6830,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z543 79),(R Z4578 u36 36),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5290 u84 84) u124 124),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6272,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3397,(R (R Z7135 u74 74) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z743 79),(R Z4871 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R Z5600 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2685,(R Z6543 u104 104),Z2685,Z2685⟩,⟨Z3644,(R Z7397 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,Z7640,(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),(R Z5045 u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1999,(R (R Z5786 u36 36) u124 124),Z1999,Z1999⟩,⟨(R u63 Z3037 63),(R Z6710 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4250 u84 84),(R (R Z7801 u104 104) u118 118),(R u79 Z328 79)⟩,⟨Z1321,(R (R Z5213 u38 38) u84 84),Z1321,Z1321⟩,⟨(R (R Z2264 u36 36) u42 42),Z5996,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3244 63),(R (R Z6865 u104 104) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z588,(R Z4686 u124 124),Z588,Z588⟩,⟨Z1490,(R (R Z5312 u84 84) u124 124),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z6328,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R (R Z7172 u74 74) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z760 15),(R Z4924 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1751,(R Z5657 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2745 113),(R Z6575 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,Z7435,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3994,(R (R Z7678 u108 108) u110 110),(R Z165 u36 36)⟩,⟨(R u88 Z1165 88),(R Z5069 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5809 u38 38) u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3096,(R Z6772 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4414 u124 124),(R (R (R Z7844 u108 108) u110 110) u118 118),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1377,(R Z5244 u84 84),Z1377,Z1377⟩,⟨Z2341,(R Z6120 u74 74),Z2341,Z2341⟩,⟨(R u127 Z3262 127),(R (R Z7066 u74 74) u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4749 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1508 22),(R Z5539 u96 96),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6432 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3553,Z7332,Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4973,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1799,(R (R Z5711 u36 36) u96 96),Z1799,Z1799⟩,⟨(R u127 Z2849 127),Z6608,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3737,(R Z7456 u108 108),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3774,(R Z7571 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨Z963,(R Z5007 u96 96),Z963,Z963⟩,⟨Z1871,(R Z5749 u96 96),Z1871,Z1871⟩,⟨(R u49 Z2930 49),(R (R Z6646 u104 104) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4106,(R (R Z7714 u104 104) u110 110),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1265,Z5137,Z1265,Z1265⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5854,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3182,(R Z6816 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z480,(R (R Z4518 u38 38) u96 96),Z480,Z480⟩,⟨Z1404,(R (R Z5274 u36 36) u84 84),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6166 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R Z7118 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z4850 u38 38) u96 96),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6495,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,Z7374,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R (R Z7616 u104 104) u118 118),(R u1 Z44 1)⟩,⟨(R Z995 u24 24),(R Z5025 u38 38),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1920,(R Z5774 u36 36),Z1920,Z1920⟩,⟨(R Z2989 u42 42),(R (R Z6684 u108 108) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4194 u84 84),(R (R Z7752 u104 104) u118 118),(R (R u70 Z296 70) u86 86)⟩,⟨Z1298,(R Z5159 u38 38),Z1298,Z1298⟩,⟨Z2230,Z5942,Z2230,Z2230⟩,⟨(R Z3226 u110 110),(R Z6834 u108 108),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4606 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5300 u84 84),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2511 49),Z6284,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3415,(R Z7144 u74 74),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z747 79),Z4890,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5608 u36 36) u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6552 u108 108),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3661,(R Z7416 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R Z7647 u108 108),(R u65 Z118 65)⟩,⟨(R u22 Z1085 22),Z5050,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2015,(R Z5791 u38 38),Z2015,Z2015⟩,⟨(R u127 Z3062 127),(R Z6736 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4330 u36 36),(R (R Z7821 u104 104) u118 118),(R u79 Z340 79)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z5225 u36 36) u84 84),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2300,(R Z6011 u108 108),Z2300,Z2300⟩,⟨(R u127 Z3250 127),(R Z6872 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4710,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1494,(R Z5469 u36 36),Z1494,Z1494⟩,⟨(R u113 Z2536 113),Z6340,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,Z7297,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z764 15),(R Z4929 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z1756 106),(R Z5662 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2806,(R Z6584 u108 108),Z2806,Z2806⟩,⟨Z3704,(R Z7440 u110 110),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z176,(R Z4010 u36 36),(R Z7682 u110 110),Z176⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5093 u38 38),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5813 u38 38),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3126 63),(R Z6777 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4426 u96 96),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1387,(R Z5254 u84 84),Z1387,Z1387⟩,⟨(R Z2345 u110 110),(R Z6130 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3266 63),(R Z7072 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4770 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,(R Z5545 u36 36),Z1512,Z1512⟩,⟨(R u113 Z2575 113),(R Z6444 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3563,(R Z7339 u110 110),Z3563,Z3563⟩⟩,⟨⟨(R u22 (R u18 Z876 18) 22),Z4978,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1810,(R (R (R Z5715 u36 36) u96 96) u124 124),Z1810,Z1810⟩,⟨Z2860,(R Z6616 u110 110),Z2860,Z2860⟩,⟨Z3743,(R Z7463 u108 108),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,Z7578,(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z5011 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1896 u38 38),(R (R Z5755 u36 36) u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6656 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4122 u84 84),(R Z7724 u108 108),(R u65 Z237 65)⟩,⟨Z1282,(R Z5144 u96 96),Z1282,Z1282⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z5859,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨Z3195,Z6820,Z3195,Z3195⟩⟩,⟨⟨(R Z484 u42 42),(R Z4538 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1408,(R (R Z5279 u38 38) u84 84),Z1408,Z1408⟩,⟨Z2465,Z6236,Z2465,Z2465⟩,⟨Z3352,(R Z7122 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),(R Z4860 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5579 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,Z6512,Z2665,Z2665⟩,⟨Z3620,(R (R Z7381 u104 104) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3849,(R Z7626 u108 108),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 Z1027 22),Z5030,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z5778 u36 36),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u106 Z3001 106),(R Z6692 u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z300,(R (R Z4214 u36 36) u84 84),(R Z7766 u118 118),Z300⟩,⟨Z1304,(R (R Z5163 u38 38) u124 124),Z1304,Z1304⟩,⟨(R Z2238 u108 108),Z5970,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3232 63),Z6838,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z562,Z4626,Z562,Z562⟩,⟨Z1470,(R Z5304 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6292,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,(R (R Z7157 u74 74) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z751 79),(R Z4911 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5621 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),Z6560,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3680,Z7424,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,Z7664,(R u65 Z129 65)⟩,⟨Z1148,(R Z5054 u124 124),Z1148,Z1148⟩,⟨(R Z2025 u104 104),(R Z5795 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3085,(R (R Z6746 u74 74) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z346 79),Z4354,(R (R Z7826 u104 104) u108 108),(R u79 Z346 79)⟩,⟨Z1363,(R Z5231 u84 84),Z1363,Z1363⟩,⟨Z2314,Z6020,Z2314,Z2314⟩,⟨(R u127 Z3254 127),(R Z6878 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4726,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1499,(R Z5477 u38 38),Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z6348,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,(R Z7302 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z768 15),(R Z4934 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1782,(R Z5671 u36 36),Z1782,Z1782⟩,⟨(R u63 Z2826 63),(R Z6593 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3724,Z7445,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4042 u124 124),Z7694,(R Z188 u84 84)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5106 u38 38),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2107 u42 42),Z5823,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3140 63),Z6783,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4450,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,(R (R Z5260 u84 84) u96 96),Z1392,Z1392⟩,⟨Z2358,(R Z6140 u74 74),Z2358,Z2358⟩,⟨(R u63 Z3270 63),(R Z7081 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,(R Z4780 u84 84),Z671,Z671⟩,⟨Z1516,(R (R Z5549 u36 36) u124 124),Z1516,Z1516⟩,⟨(R u49 Z2596 49),Z6456,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3575,Z7344,Z3575,Z3575⟩⟩,⟨⟨Z917,Z4985,Z917,Z917⟩,⟨Z1815,(R (R Z5720 u38 38) u96 96),Z1815,Z1815⟩,⟨Z2876,(R Z6623 u118 118),Z2876,Z2876⟩,⟨Z3749,(R (R Z7469 u104 104) u108 108),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,Z7587,(R u65 Z28 65)⟩,⟨(R u18 Z974 18),(R Z5016 u36 36),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1901,(R (R (R Z5759 u36 36) u38 38) u124 124),Z1901,Z1901⟩,⟨(R u113 Z2955 113),(R Z6668 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z277 70),(R Z4146 u96 96),(R (R Z7728 u110 110) u118 118),(R u70 Z277 70)⟩,⟨Z1287,(R Z5149 u36 36),Z1287,Z1287⟩,⟨Z2197,(R Z5869 u124 124),Z2197,Z2197⟩,⟨Z3200,(R Z6825 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4554 u36 36) u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1412,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1412,Z1412⟩,⟨Z2469,Z6256,Z2469,Z2469⟩,⟨Z3359,(R (R Z7126 u74 74) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4866 u36 36) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1627 u24 24),(R Z5584 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2671 u36 36),Z6524,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3637,(R (R Z7390 u108 108) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R Z7632 u118 118),(R u1 Z91 1)⟩,⟨Z1065,Z5035,Z1065,Z1065⟩,⟨Z1983,(R Z5782 u36 36),Z1983,Z1983⟩,⟨(R Z3013 u124 124),(R Z6703 u118 118),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4234 u84 84),(R (R Z7789 u108 108) u118 118),(R u15 Z309 15)⟩,⟨(R u18 Z1308 18),Z5168,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2249,Z5988,Z2249,Z2249⟩,⟨(R u63 Z3237 63),Z6853,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z580,Z4646,Z580,Z580⟩,⟨Z1480,(R (R Z5308 u84 84) u124 124),Z1480,Z1480⟩,⟨(R u113 Z2527 113),Z6316,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R (R Z7167 u74 74) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z755 79),Z4917,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5648 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),Z6566,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3691,(R Z7429 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z158,Z3974,(R (R Z7671 u104 104) u118 118),Z158⟩,⟨(R u88 Z1158 88),(R (R Z5063 u36 36) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2038,(R (R Z5805 u38 38) u124 124),Z2038,Z2038⟩,⟨Z3091,Z6768,Z3091,Z3091⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z4370,(R (R Z7830 u104 104) u118 118),(R (R Z376 u6 6) u24 24)⟩,⟨Z1370,(R (R Z5236 u84 84) u96 96),Z1370,Z1370⟩,⟨Z2319,Z6028,Z2319,Z2319⟩,⟨(R u127 Z3258 127),(R Z7053 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4740 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R (R Z5532 u36 36) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z6416,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3528,Z7306,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z789 79),(R Z4968 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1789 u36 36),Z5701,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),Z6599,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3729,(R Z7451 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4074,Z7702,(R Z192 u84 84)⟩,⟨Z1239,Z5114,Z1239,Z1239⟩,⟨(R u106 Z2113 106),Z5827,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3154 127),Z6787,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4470 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R (R Z5265 u84 84) u96 96),Z1396,Z1396⟩,⟨(R Z2372 u38 38),(R (R Z6152 u74 74) u108 108),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3274 63),(R Z7106 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4817 u38 38),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1532,(R Z5554 u38 38),Z1532,Z1532⟩,⟨(R u113 Z2621 113),Z6470,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3591,Z7350,Z3591,Z3591⟩⟩,⟨⟨Z926,Z4990,Z926,Z926⟩,⟨Z1854,(R (R Z5724 u38 38) u96 96),Z1854,Z1854⟩,⟨(R u88 Z2892 88),(R Z6631 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3760,(R Z7473 u104 104),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34458 ok34458)
