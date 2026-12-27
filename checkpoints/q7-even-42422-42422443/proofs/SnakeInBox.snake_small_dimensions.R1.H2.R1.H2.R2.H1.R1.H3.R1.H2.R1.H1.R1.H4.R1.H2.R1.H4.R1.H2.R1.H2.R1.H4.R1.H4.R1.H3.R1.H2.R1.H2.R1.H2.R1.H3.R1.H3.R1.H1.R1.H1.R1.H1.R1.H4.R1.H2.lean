import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s19422 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822347314543632957468) (lf 90117) (lf 90117)) (node (lf 3288719377) (lf 134148203995210) (lf 3288719377) (lf 3288719377)) (node (lf 8121098345) (lf 1044936275599589432) (lf 8121098345) (lf 8121098345)) (lf 3318163)) (node (node (lf 9731956875) (lf 95669055324206) (lf 9731956875) (lf 9731956875)) (node (lf 1564847) (lf 74772965261320) (lf 1564847) (lf 1564847)) (node (lf 1974505) (lf 9003056058540317540434) (lf 1974505) (lf 1974505)) (lf 878301993364799516)) (node (node (lf 3959660571) (lf 8855446081551400173658) (lf 3959660571) (lf 3959660571)) (node (lf 102158438020455122562727954) (lf 765693304540315668) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727329235005) (lf 1135039060579942512)) (node (node (lf 15100813457) (lf 6375899172) (lf 15100813457) (lf 15100813457)) (node (lf 68725987057755) (lf 4966613028) (lf 68725987057755) (lf 68725987057755)) (lf 3391773) (lf 1134992876326060056))) (node (node (node (lf 2483101701) (lf 1080949680529866780) (lf 2483101701) (lf 2483101701)) (node (lf 1089973376620322962) (lf 74771354189832) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1925291) (lf 134148203774012) (lf 1925291) (lf 1925291)) (lf 3482023)) (node (node (lf 9731956873) (lf 1008922876307046484) (lf 9731956873) (lf 9731956873)) (node (lf 6912860231) (lf 1044909887320719368) (lf 6912860231) (lf 6912860231)) (lf 16309182643) (lf 131952938975299)) (node (node (lf 33537050976269) (lf 74773166637064) (lf 33537050976269) (lf 33537050976269)) (node (lf 64327672045637) (lf 9002839851673342902292) (lf 64327672045637) (lf 64327672045637)) (lf 2105595) (lf 6198808649475800924176)) (node (node (lf 15503646855) (lf 6376095792) (lf 15503646855) (lf 15503646855)) (node (lf 1827035) (lf 1099005860212703268) (lf 1827035) (lf 1827035)) (lf 3359031) (lf 131952938975256))) (node (node (node (lf 1237127) (lf 8855256902879259574312) (lf 1237127) (lf 1237127)) (node (lf 12282388631) (lf 891787497707962376) (lf 12282388631) (lf 12282388631)) (node (lf 16980418733) (lf 14496120900) (lf 16980418733) (lf 16980418733)) (lf 3359103)) (node (node (lf 1220629) (lf 819750797746552878) (lf 1220629) (lf 1220629)) (node (lf 180326886834184) (lf 101158828245004) (lf 180326886834184) (lf 180326886834184)) (lf 8121147479) (lf 954870335869190202)) (node (node (lf 778267) (lf 6375899148) (lf 778267) (lf 778267)) (node (lf 47834326425623) (lf 7748524305053594992660) (lf 47834326425623) (lf 47834326425623)) (lf 1056893) (lf 819749699845537808)) (node (node (lf 57728185999369) (lf 6376095804) (lf 57728185999369) (lf 57728185999369)) (node (lf 1892581) (lf 101161244229680) (lf 1892581) (lf 1892581)) (lf 3227973) (lf 123153356161048))) (node (node (node (lf 5033517067) (lf 8265123222106065813544) (lf 5033517067) (lf 5033517067)) (node (lf 67623924949019) (lf 1098953083654111240) (lf 67623924949019) (lf 67623924949019)) (node (lf 16040943823) (lf 118760544108614) (lf 16040943823) (lf 16040943823)) (lf 981891930814890000)) (node (node (lf 1237015) (lf 8265096221399022469198) (lf 1237015) (lf 1237015)) (node (lf 1843407) (lf 14496071692) (lf 1843407) (lf 1843407)) (lf 2056315) (lf 1080980471888609364)) (node (node (lf 1564815) (lf 891794096455729172) (lf 1564815) (lf 1564815)) (node (lf 123159866687700) (lf 4563796004) (lf 123159866687700) (lf 123159866687700)) (lf 3244301) (lf 819734305072136208)) (node (node (lf 1053944579064430763) (lf 134155384815684) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7852564517) (lf 1044943972181000240) (lf 7852564517) (lf 7852564517)) (lf 3539279) (lf 963864888726962204)))) (node (node (node (node (lf 1138821) (lf 8265096193911231774748) (lf 1138821) (lf 1138821)) (node (lf 7583703081) (lf 122609640112210) (lf 7583703081) (lf 7583703081)) (node (lf 131957033582820) (lf 8560181064089500958776) (lf 131957033582820) (lf 131957033582820)) (lf 3473761)) (node (node (lf 11745222795) (lf 100067101835318) (lf 11745222795) (lf 11745222795)) (node (lf 1441222253529661472) (lf 7748524298456525225992) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7852679251) (lf 1099005860212703324) (lf 7852679251) (lf 7852679251)) (lf 963877533110681628)) (node (node (lf 10537361547) (lf 1135026961187274842) (lf 10537361547) (lf 10537361547)) (node (lf 8929206034056162730178) (lf 81368424251412) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980599029) (lf 94567663861776)) (node (node (lf 417827) (lf 14965882916) (lf 417827) (lf 417827)) (node (lf 68725718605853) (lf 127550328700964) (lf 68725718605853) (lf 68725718605853)) (lf 3440927) (lf 837761893560287256))) (node (node (node (lf 4630618117) (lf 819749701456150568) (lf 4630618117) (lf 4630618117)) (node (lf 16443187349) (lf 6789068426640514777096) (lf 16443187349) (lf 16443187349)) (node (lf 1974507) (lf 127550328750140) (lf 1974507) (lf 1974507)) (lf 3309941)) (node (node (lf 5570207763) (lf 1080981569856733270) (lf 5570207763) (lf 5570207763)) (node (lf 127008023109831) (lf 81367081844748) (lf 127008023109831) (lf 127008023109831)) (lf 68727597867109) (lf 954870335063883822)) (node (node (lf 85837127663781805736280084) (lf 74773166784520) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12544308438262509764628) (lf 945837291111677972) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2056439) (lf 7822122127965194256400)) (node (node (lf 126456052383878) (lf 101161445589048) (lf 126456052383878) (lf 126456052383878)) (node (lf 1585337444088922204) (lf 93463454973994) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3522875) (lf 1080959575597105176))) (node (node (node (lf 1677860873) (lf 837761897721184296) (lf 1677860873) (lf 1677860873)) (node (lf 3825655849) (lf 7305676339897124077576) (lf 3825655849) (lf 3825655849)) (node (lf 1957999) (lf 1098993765584617540) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 46731190542357) (lf 1080959576134516782) (lf 46731190542357) (lf 46731190542357)) (node (lf 12175328513094792527882) (lf 115454224236556) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577880247) (lf 1135014320964337722)) (node (node (lf 10551960966120767406094) (lf 14496292876) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 135804250415315) (lf 9002902902068126203924) (lf 135804250415315) (lf 135804250415315)) (lf 8657969249) (lf 963864887921655824)) (node (node (lf 128105521160329) (lf 6375948356) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925351) (lf 6174507056) (lf 1925351) (lf 1925351)) (lf 3162439) (lf 6862945485923151052828))) (node (node (node (lf 15944059559947) (lf 8855446054063609479208) (lf 15944059559947) (lf 15944059559947)) (node (lf 855786745484361882) (lf 7305739390291907379208) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040714415) (lf 1098987168514932806) (lf 16040714415) (lf 16040714415)) (lf 1135014318145765392)) (node (node (lf 12282159251) (lf 8265123242996786741326) (lf 12282159251) (lf 12282159251)) (node (lf 15101190289) (lf 1044943972181000204) (lf 15101190289) (lf 15101190289)) (lf 8255135803) (lf 1008923977362178134)) (node (node (lf 2214830105) (lf 945837291984273428) (lf 2214830105) (lf 2214830105)) (node (lf 15034163412) (lf 127550328537124) (lf 15034163412) (lf 15034163412)) (lf 3375377) (lf 8265105194513416765456)) (node (node (lf 1417386) (lf 122610043633734) (lf 1417386) (lf 1417386)) (node (lf 2007269) (lf 127550328897584) (lf 2007269) (lf 2007269)) (lf 3342675) (lf 94568469954588)))) (node (node (node (node (lf 1204359) (lf 8265105201110486532124) (lf 1204359) (lf 1204359)) (node (lf 11289920815357025861650) (lf 14967046236) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131957033582760) (lf 1044953873154637880) (lf 131957033582760) (lf 131957033582760)) (lf 3162467)) (node (node (lf 13892968591) (lf 1080966176693944378) (lf 13892968591) (lf 13892968591)) (node (lf 581699) (lf 118756383211528) (lf 581699) (lf 581699)) (lf 16577896691) (lf 1135014318951071772)) (node (node (lf 14698111123) (lf 74773166129160) (lf 14698111123) (lf 14698111123)) (node (lf 8929206034056095482002) (lf 1044916484390125588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1056879) (lf 927820693310210064)) (node (node (lf 1315106069256880132) (lf 6376095780) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 68725718556701) (lf 14496120868) (lf 68725718556701) (lf 68725718556701)) (lf 3227941) (lf 1080956277062172696))) (node (node (node (lf 10000343173) (lf 963864889532268584) (lf 10000343173) (lf 10000343173)) (node (lf 16376021140) (lf 7748299118475156291592) (lf 16376021140) (lf 16376021140)) (node (lf 1925293) (lf 127557845188668) (lf 1925293) (lf 1925293)) (lf 3449251)) (node (node (lf 10403094675) (lf 1135026964408533082) (lf 10403094675) (lf 10403094675)) (node (lf 1035941177349128326) (lf 118757188075532) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13724936103172250566740) (lf 927848737836482614)) (node (node (lf 87971467575444) (lf 81370235961356) (lf 87971467575444) (lf 87971467575444)) (node (lf 134704738771093) (lf 1098959680723976212) (lf 134704738771093) (lf 134704738771093)) (lf 2023615) (lf 6420223621556246741008)) (node (node (lf 26940786647049) (lf 118760075100216) (lf 26940786647049) (lf 26940786647049)) (node (lf 17248821465) (lf 1044928579018244138) (lf 17248821465) (lf 17248821465)) (lf 3375425) (lf 100063611633688))) (node (node (node (lf 92918464454789) (lf 8855364989270316662824) (lf 92918464454789) (lf 92918464454789)) (node (lf 3825541145) (lf 828737101985349640) (lf 3825541145) (lf 3825541145)) (node (lf 7584210991) (lf 127550328897604) (lf 7584210991) (lf 7584210991)) (lf 131954482479139)) (node (node (lf 10537312403) (lf 1008906380142968886) (lf 10537312403) (lf 10537312403)) (node (lf 61028197556295) (lf 101159633616908) (lf 61028197556295) (lf 61028197556295)) (lf 1112522164304265398) (lf 1008919579315667022)) (node (node (lf 1564833) (lf 81370236092436) (lf 1564833) (lf 1564833)) (node (lf 135804116164807) (lf 118757188665364) (lf 135804116164807) (lf 135804116164807)) (lf 17249050849) (lf 1135001673762045968)) (node (node (lf 10994736881380117200906) (lf 14496292932) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1925315) (lf 4966613040) (lf 1925315) (lf 1925315)) (lf 3162443) (lf 8264898035527627112476))) (node (node (node (lf 1206980094170578948) (lf 9298239969427482083368) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9224227823600260169882) (lf 74771354583048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1657395039200723048) (lf 127550328897610) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 113262784528408)) (node (node (lf 14429905047) (lf 8265123246295321624660) (lf 14429905047) (lf 14429905047)) (node (lf 16175079569) (lf 127550328897548) (lf 16175079569) (lf 16175079569)) (lf 16980598971) (lf 1008926176385433690)) (node (node (lf 2214797329) (lf 81370236551188) (lf 2214797329) (lf 2214797329)) (node (lf 104576584825608357357961242) (lf 891813885987192868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522833) (lf 1080943083460100112)) (node (node (lf 1360147563827027982) (lf 1098987173548294214) (lf 1360147563827027982) (lf 1360147563827027982)) (node (lf 15638257863) (lf 118759604322360) (lf 15638257863) (lf 15638257863)) (lf 3424599) (lf 7822239228152575868956)))) (node (node (node (node (lf 1597587) (lf 9298140883638609985564) (lf 1597587) (lf 1597587)) (node (lf 12550824083) (lf 127550328922204) (lf 12550824083) (lf 12550824083)) (node (lf 7181262891) (lf 108856349327420) (lf 7181262891) (lf 7181262891)) (lf 3285391)) (node (node (lf 26939175837705) (lf 1008919577772163150) (lf 26939175837705) (lf 26939175837705)) (node (lf 1728707) (lf 9002956938666584981512) (lf 1728707) (lf 1728707)) (lf 16577880275) (lf 116561320181844)) (node (node (lf 8043618171440365453450) (lf 74773166522376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 51132995624981) (lf 7305739396888977145876) (lf 51132995624981) (lf 51132995624981)) (lf 1007711) (lf 1008885487810838544)) (node (node (lf 12282306695) (lf 105015708942384) (lf 12282306695) (lf 12282306695)) (node (lf 778331) (lf 14496268324) (lf 778331) (lf 778331)) (lf 3162411) (lf 100067101294616))) (node (node (node (lf 1122439) (lf 1135001675372658728) (lf 1122439) (lf 1122439)) (node (lf 1396180759429439510) (lf 74770012209160) (lf 1396180759429439510) (lf 1396180759429439510)) (node (lf 2072817) (lf 118760543928388) (lf 2072817) (lf 2072817)) (lf 3375485)) (node (node (lf 14161207443) (lf 131952939040880) (lf 14161207443) (lf 14161207443)) (node (lf 4765294601) (lf 108856349065228) (lf 4765294601) (lf 4765294601)) (lf 16980549861) (lf 1080971125167358006)) (node (node (lf 270359) (lf 97862910623756) (lf 270359) (lf 270359)) (node (lf 134154714497172) (lf 118757188468756) (lf 134154714497172) (lf 134154714497172)) (lf 2105473) (lf 8855193839290336739344)) (node (node (lf 57727112224777) (lf 6375899196) (lf 57727112224777) (lf 57727112224777)) (node (lf 942181) (lf 101159096746032) (lf 942181) (lf 942181)) (lf 3506497) (lf 1008919572671741976))) (node (node (node (lf 92368641532036) (lf 954855488033030184) (lf 92368641532036) (lf 92368641532036)) (node (lf 12416639145) (lf 945830694041813000) (lf 12416639145) (lf 12416639145)) (node (lf 16175194347) (lf 1044943972181033030) (lf 16175194347) (lf 16175194347)) (lf 878304191582781456)) (node (node (lf 117108525670533) (lf 8265105217603160948794) (lf 117108525670533) (lf 117108525670533)) (node (lf 12322920488879339913230) (lf 14496006156) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 13872528070710259515448) (lf 963886881576763476)) (node (node (lf 1564827) (lf 105013293121556) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061472918) (lf 1098959680724238356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3187075) (lf 8264925050528321617936)) (node (node (lf 102815948431499) (lf 14966030404) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852597349) (lf 127550328700976) (lf 7852597349) (lf 7852597349)) (lf 3342667) (lf 783720903631814684))) (node (node (node (lf 5301739535) (lf 927837192293302318) (lf 5301739535) (lf 5301739535)) (node (lf 8389107741) (lf 1044909887320457224) (lf 8389107741) (lf 8389107741)) (node (lf 1657395039200673840) (lf 1044953874899468370) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 123158389325848)) (node (node (lf 10330428896601853558792) (lf 9298167936022699835476) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 63228026216531) (lf 891794094777729044) (lf 63228026216531) (lf 63228026216531)) (lf 16846250171) (lf 1080987068958376032)) (node (node (lf 6509830161) (lf 6375735332) (lf 6509830161) (lf 6509830161)) (node (lf 122060489244826) (lf 14496006180) (lf 122060489244826) (lf 122060489244826)) (lf 3375385) (lf 837755296490422296)) (node (node (lf 1071961176664260750) (lf 14496292938) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577781959) (lf 891813885987291192) (lf 16577781959) (lf 16577781959)) (lf 3490139) (lf 7822257242551085383708))))) (node (node (node (node (node (lf 90119) (lf 8265069172313467502620) (lf 90119) (lf 90119)) (node (lf 7583703087) (lf 118761349439570) (lf 7583703087) (lf 7583703087)) (node (lf 66528037642281) (lf 1098979471933341752) (lf 66528037642281) (lf 66528037642281)) (lf 3375457)) (node (node (lf 9731956871) (lf 1135002775152721966) (lf 9731956871) (lf 9731956871)) (node (lf 4094107697) (lf 1044909887320522760) (lf 4094107697) (lf 4094107697)) (node (lf 2105585) (lf 127557845188700) (lf 2105585) (lf 2105585)) (lf 878304192388087836)) (node (node (lf 6107144219) (lf 1008926171352268890) (lf 6107144219) (lf 6107144219)) (node (lf 102158438020456222074355730) (lf 765693305077186580) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 14020102025499227619420) (lf 138551552344184)) (node (node (lf 123156108116112) (lf 14965833764) (lf 123156108116112) (lf 123156108116112)) (node (lf 53332555816989) (lf 115454224400420) (lf 53332555816989) (lf 53332555816989)) (lf 3490077) (lf 94569274605592))) (node (node (node (lf 4630585349) (lf 9298239962830412316700) (lf 4630585349) (lf 4630585349)) (node (lf 12416606357) (lf 891787497707765768) (lf 12416606357) (lf 12416606357)) (node (lf 16040943787) (lf 118760543928380) (lf 16040943787) (lf 16040943787)) (lf 3506545)) (node (node (lf 10805715081) (lf 1080980470345105492) (lf 10805715081) (lf 10805715081)) (node (lf 5302181895) (lf 1098953083654471688) (lf 5302181895) (lf 5302181895)) (lf 9224480056519836713138) (lf 131954482970736)) (node (node (lf 51129237020685) (lf 122604673908744) (lf 51129237020685) (lf 51129237020685)) (node (lf 51132995510293) (lf 81368424349716) (lf 51132995510293) (lf 51132995510293)) (lf 2105591) (lf 774704907478597648)) (node (node (lf 100067236446342) (lf 127556167467056) (lf 100067236446342) (lf 100067236446342)) (node (lf 1827031) (lf 828755793683021866) (lf 1827031) (lf 1827031)) (lf 3424567) (lf 11543707672))) (node (node (node (lf 13355901063) (lf 819747499211669544) (lf 13355901063) (lf 13355901063)) (node (lf 16577388723) (lf 118756382900232) (lf 16577388723) (lf 16577388723)) (node (lf 1876141) (lf 6174621764) (lf 1876141) (lf 1876141)) (lf 3383707)) (node (node (lf 15944596496403) (lf 8855392014166615818286) (lf 15944596496403) (lf 15944596496403)) (node (lf 58829979639883) (lf 4026925068) (lf 58829979639883) (lf 58829979639883)) (lf 8121147447) (lf 1008913531397734458)) (node (node (lf 188431) (lf 108858027065356) (lf 188431) (lf 188431)) (node (lf 12618104422856248672278) (lf 972886381095862292) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658034801) (lf 837764098355052560)) (node (node (lf 12416524425) (lf 127556167467068) (lf 12416524425) (lf 12416524425)) (node (lf 1925349) (lf 1044936275599491120) (lf 1925349) (lf 1925349)) (lf 3260741) (lf 131949449314328))) (node (node (node (lf 11476787339) (lf 8855419032465845207080) (lf 11476787339) (lf 11476787339)) (node (lf 11585104750433446215706) (lf 8560090965708674318344) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16040943791) (lf 1044953874094161990) (lf 16040943791) (lf 16040943791)) (lf 1008913528579162128)) (node (node (lf 3691192343) (lf 8043744299713359953998) (lf 3691192343) (lf 3691192343)) (node (lf 1974479) (lf 6174572556) (lf 1974479) (lf 1974479)) (lf 8389615707) (lf 116561319755860)) (node (node (lf 1826959) (lf 1004411578487455764) (lf 1826959) (lf 1826959)) (node (lf 123159866687700) (lf 108856349163556) (lf 123159866687700) (lf 123159866687700)) (lf 3260685) (lf 7896134284241535614992)) (node (node (lf 1053937981860438154) (lf 108858027098182) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6778560549) (lf 14496268336) (lf 6778560549) (lf 6778560549)) (lf 3162451) (lf 981879287236476956)))) (node (node (node (node (lf 1204357) (lf 8855392004271011168284) (lf 1204357) (lf 1204357)) (node (lf 62125695639569) (lf 1098993765584724050) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080992019110461608) (lf 118759604437048) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490145)) (node (node (lf 13892706443) (lf 1135007173199233078) (lf 13892706443) (lf 13892706443)) (node (lf 1441222253261226016) (lf 972886380290555912) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 7852679219) (lf 981891931620196380)) (node (node (lf 12550643867) (lf 1080987063925211232) (lf 12550643867) (lf 12550643867)) (node (lf 8043744303020015894674) (lf 891794094777827348) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17249050869) (lf 783705503086870544)) (node (node (lf 1315073083908046852) (lf 115455096930340) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 68725987057749) (lf 134148203773988) (lf 68725987057749) (lf 68725987057749)) (lf 3490079) (lf 927833887449874456))) (node (node (node (lf 2483200005) (lf 837764099965665320) (lf 2483200005) (lf 2483200005)) (node (lf 12349489300) (lf 666607515668217864) (lf 12349489300) (lf 12349489300)) (node (lf 16175161517) (lf 1044950569250865212) (lf 16175161517) (lf 16175161517)) (lf 3252619)) (node (node (lf 3422773267) (lf 117659287879766) (lf 3422773267) (lf 3422773267)) (node (lf 118211393151111) (lf 828743699054886924) (lf 118211393151111) (lf 118211393151111)) (lf 68727597867093) (lf 1008913530592428078)) (node (node (lf 85837127663781805736280076) (lf 1044940126038065160) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 134704738771155) (lf 118757188403220) (lf 134704738771155) (lf 134704738771155)) (lf 2056431) (lf 8264843985735028801552)) (node (node (lf 126456052433030) (lf 105015709040696) (lf 126456052433030) (lf 126456052433030)) (node (lf 12987084341976450695200) (lf 1044928579018194986) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178813) (lf 95665565057048))) (node (node (node (lf 2751602697) (lf 9297996775047603634216) (lf 2751602697) (lf 2751602697)) (node (lf 3825655833) (lf 765686708410073096) (lf 3825655833) (lf 3825655833)) (node (lf 7584211051) (lf 14496268356) (lf 7584211051) (lf 7584211051)) (lf 3539327)) (node (node (lf 10182728842672787832836) (lf 9297996782744185028662) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12175328519691862294538) (lf 6174408716) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577781975) (lf 954876383787122766)) (node (node (lf 1319067) (lf 6376095756) (lf 1319067) (lf 1319067)) (node (lf 119311441748119) (lf 972892978165727252) (lf 119311441748119) (lf 119311441748119)) (lf 1056881) (lf 1008900884195442704)) (node (node (lf 127555698237576) (lf 14965882948) (lf 127555698237576) (lf 127555698237576)) (node (lf 1990887) (lf 127550328635440) (lf 1990887) (lf 1990887)) (lf 3375433) (lf 7822176177757792567324))) (node (node (node (lf 9887580933094851559428) (lf 1008898683561574440) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1126004372998078634) (lf 972878683709046792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8855513644349823500462) (lf 9003056051943247773766) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107212852920344)) (node (node (lf 14429642899) (lf 8855419053356566134862) (lf 14429642899) (lf 14429642899)) (node (lf 1974497) (lf 118761349333004) (lf 1974497) (lf 1974497)) (lf 16980599027) (lf 1080981571400237142)) (node (node (lf 2214830097) (lf 1004418175557320724) (lf 2214830097) (lf 2214830097)) (node (lf 1794139) (lf 134148203610148) (lf 1794139) (lf 1794139)) (lf 3440913) (lf 8855401004873196158992)) (node (node (lf 1433647) (lf 108864469696582) (lf 1433647) (lf 1433647)) (node (lf 7047274567) (lf 134148203970608) (lf 7047274567) (lf 7047274567)) (lf 3391829) (lf 1135001674567352348)))) (node (node (node (node (lf 1597575) (lf 8265123215508996046876) (lf 1597575) (lf 1597575)) (node (lf 12550856883) (lf 127558315868264) (lf 12550856883) (lf 12550856883)) (node (lf 131957033566376) (lf 1098997068683182136) (lf 131957033566376) (lf 131957033566376)) (lf 3260771)) (node (node (lf 7600842263877932630150) (lf 102266125090874) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 614467) (lf 1044909887320571912) (lf 614467) (lf 614467)) (lf 16846332147) (lf 107214062059566)) (node (node (lf 12550627467) (lf 666607518017028104) (lf 12550627467) (lf 12550627467)) (node (lf 1744981) (lf 1098959680723877908) (lf 1744981) (lf 1744981)) (lf 1056863) (lf 954842291477086224)) (node (node (lf 12282355881) (lf 14966030372) (lf 12282355881) (lf 12282355881)) (node (lf 12839492374438441861204) (lf 118761349333028) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3260709) (lf 92367030124568))) (node (node (node (lf 9933226117) (lf 1008900885806055464) (lf 9933226117) (lf 9933226117)) (node (lf 16376070292) (lf 666607517815701512) (lf 16376070292) (lf 16376070292)) (node (lf 16980517093) (lf 127550328897596) (lf 16980517093) (lf 16980517093)) (lf 3506553)) (node (node (lf 12013707411) (lf 1080987067414872160) (lf 12013707411) (lf 12013707411)) (node (lf 1035945575395639430) (lf 1044916484389896204) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104664576213) (lf 954870335600754742)) (node (node (lf 10738704538) (lf 122605478772748) (lf 10738704538) (lf 10738704538)) (node (lf 134154915848402) (lf 891794094777991188) (lf 134154915848402) (lf 134154915848402)) (lf 1958111) (lf 6862945479326081286160)) (node (node (lf 57727649128485) (lf 122610043519032) (lf 57727649128485) (lf 57727649128485)) (node (lf 15101272225) (lf 118758665060394) (lf 15101272225) (lf 15101272225)) (lf 3408193) (lf 1135009369000722456))) (node (node (node (lf 79174032212100) (lf 927833890268758056) (lf 79174032212100) (lf 79174032212100)) (node (lf 8120639529) (lf 74770817613832) (lf 8120639529) (lf 8120639529)) (node (lf 7449960527) (lf 134148203970628) (lf 7449960527) (lf 7449960527)) (lf 107212047581200)) (node (node (lf 117108525670547) (lf 1080963974181027894) (lf 117108525670547) (lf 117108525670547)) (node (lf 43435743043599) (lf 118759604289548) (lf 43435743043599) (lf 43435743043599)) (lf 70926621122665) (lf 1080977173353726030)) (node (node (lf 1826977) (lf 122605478903828) (lf 1826977) (lf 1826977)) (node (lf 118211661586583) (lf 1044953870738718740) (lf 118211661586583) (lf 118211661586583)) (lf 17248952545) (lf 6715398548333900709904)) (node (node (lf 102816082665643) (lf 14967046212) (lf 102816082665643) (lf 102816082665643)) (node (lf 1990851) (lf 115454224400432) (lf 1990851) (lf 1990851)) (lf 3244363) (lf 8855193845887406506012))) (node (node (node (lf 1206980094371930116) (lf 1134999473396580392) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4094124061) (lf 891787497708158984) (lf 4094124061) (lf 4094124061)) (node (lf 1657386792662138928) (lf 134148203970634) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 116561319460888)) (node (node (lf 963870385950048390) (lf 981901275053113428) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 131956429406352) (lf 828743699055018004) (lf 131956429406352) (lf 131956429406352)) (lf 16846315739) (lf 1080983770423492698)) (node (node (lf 270361) (lf 122605479362580) (lf 270361) (lf 270361)) (node (lf 104576584825608357357895706) (lf 118759604289572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178773) (lf 756690501989793816)) (node (node (lf 1360147563759878158) (lf 1098987168514957382) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1908967) (lf 101161244262456) (lf 1908967) (lf 1908967)) (lf 3490135) (lf 819740902141902876)))) (node (node (node (node (lf 873778601320824964) (lf 8855446047466539712540) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16308986035) (lf 134148203995228) (lf 16308986035) (lf 16308986035)) (node (lf 13355992209000575352874) (lf 14496071740) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3375473)) (node (node (lf 10035172900632860393480) (lf 1080977171810222158) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11953940565910645915652) (lf 118756383358984) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16577880243) (lf 117660831809622)) (node (node (lf 1286173) (lf 105012487815176) (lf 1286173) (lf 1286173)) (node (lf 64327135158341) (lf 828743700263141396) (lf 64327135158341) (lf 64327135158341)) (lf 974959) (lf 1080943082922508304)) (node (node (lf 15503646889) (lf 12818350128) (lf 15503646889) (lf 15503646889)) (node (lf 778327) (lf 127557845188644) (lf 778327) (lf 778327)) (lf 3309867) (lf 113261241024536))) (node (node (node (lf 13355786375) (lf 8855220874082240544808) (lf 13355786375) (lf 13355786375)) (node (lf 12416639155) (lf 828737101985251336) (lf 12416639155) (lf 12416639155)) (node (lf 16980517037) (lf 108857825738820) (lf 16980517037) (lf 16980517037)) (lf 3391869)) (node (node (lf 12013756563) (lf 1135039059036438640) (lf 12013756563) (lf 12013756563)) (node (lf 7047012361) (lf 14495809548) (lf 7047012361) (lf 7047012361)) (lf 16980549845) (lf 107214598504502)) (node (node (lf 778273) (lf 101161445556236) (lf 778273) (lf 778273)) (node (lf 134154915848340) (lf 81370035027988) (lf 134154915848340) (lf 134154915848340)) (lf 8658067577) (lf 756683910288834576)) (node (node (lf 31339370061833) (lf 14965833788) (lf 31339370061833) (lf 31339370061833)) (node (lf 876647) (lf 101159633616944) (lf 876647) (lf 876647)) (lf 3522881) (lf 981901273039798296))) (node (node (node (lf 1138699) (lf 9298113868637915480104) (lf 1138699) (lf 1138699)) (node (lf 12416630952) (lf 118756382998536) (lf 12416630952) (lf 12416630952)) (node (lf 16175194343) (lf 972892981521170502) (lf 16175194343) (lf 16175194343)) (lf 927848735286345744)) (node (node (lf 14295474325) (lf 9298167921729048674362) (lf 14295474325) (lf 14295474325)) (node (lf 16040714439) (lf 127550328635404) (lf 16040714439) (lf 16040714439)) (lf 13872496543863466164280) (lf 981901280086278228)) (node (node (lf 1826971) (lf 81370236354580) (lf 1826971) (lf 1826971)) (node (lf 9076798001593970114710) (lf 9003056024455457079316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3285391) (lf 8855220860888101011472)) (node (node (lf 129205167038635) (lf 127556167467076) (lf 129205167038635) (lf 129205167038635)) (node (lf 7047258181) (lf 134148203774000) (lf 7047258181) (lf 7047258181)) (lf 3359055) (lf 819749700650844188))) (node (node (node (lf 5301723147) (lf 954858790057574446) (lf 5301723147) (lf 5301723147)) (node (lf 1423205656064114716) (lf 74771757301768) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16175194345) (lf 1098997070428012626) (lf 16175194345) (lf 16175194345)) (lf 131954482479128)) (node (node (lf 10330428900450345598984) (lf 8265123247394833252438) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 50033618214931) (lf 81370034765844) (lf 50033618214931) (lf 50033618214931)) (lf 16846119099) (lf 123158389522528)) (node (node (lf 794657) (lf 122607492284452) (lf 794657) (lf 794657)) (node (lf 1126021967331868826) (lf 6174507044) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3424537) (lf 954848888546885656)) (node (node (lf 3288719401) (lf 6376095818) (lf 3288719401) (lf 3288719401)) (node (lf 2023655) (lf 101160036368440) (lf 2023655) (lf 2023655)) (lf 3178845) (lf 8264979100320919928860))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9298086840443081441308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695688721) (lf 122610043732050) (lf 62125695688721) (lf 62125695688721)) (node (lf 7584161833) (lf 972886383511781432) (lf 7584161833) (lf 7584161833)) (lf 3408225)) (node (node (lf 11745239183) (lf 1008906383632629814) (lf 11745239183) (lf 11745239183)) (node (lf 4094042145) (lf 1098953083654275080) (lf 4094042145) (lf 4094042145)) (node (lf 17248952553) (lf 134154915053660) (lf 17248952553) (lf 17248952553)) (lf 927848736091652124)) (node (node (lf 6107389979) (lf 9298167939321234718810) (lf 6107389979) (lf 6107389979)) (node (lf 120410953392339) (lf 828743699055116308) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792889672658288700) (lf 702640708586242064)) (node (node (lf 303139) (lf 108864469516324) (lf 303139) (lf 303139)) (node (lf 68725718605909) (lf 14496071716) (lf 68725718605909) (lf 68725718605909)) (lf 3522845) (lf 783718697226534936))) (node (node (node (lf 1409392645) (lf 1134992876326813724) (lf 1409392645) (lf 1409392645)) (node (lf 16443187379) (lf 118756382703624) (lf 16443187379) (lf 16443187379)) (node (lf 16846250155) (lf 108857825738812) (lf 16846250155) (lf 16846250155)) (lf 3539313)) (node (node (lf 87970662170760) (lf 116559776251988) (lf 87970662170760) (lf 87970662170760)) (node (lf 47834057990151) (lf 9003056017858387312648) (lf 47834057990151) (lf 47834057990151)) (lf 2007157) (lf 13087637624)) (node (node (lf 51131384569877) (lf 122610043125768) (lf 51131384569877) (lf 51131384569877)) (node (lf 64327672045589) (lf 891794094777925652) (lf 64327672045589) (lf 64327672045589)) (lf 2105583) (lf 6420169578360718196752)) (node (node (lf 126456052433064) (lf 122607492481074) (lf 126456052433064) (lf 126456052433064)) (node (lf 1827023) (lf 93463454810154) (lf 1827023) (lf 1827023)) (lf 3506487) (lf 138550008840216))) (node (node (node (lf 1630343) (lf 9297978760649094119464) (lf 1630343) (lf 1630343)) (node (lf 9076653869361651925142) (lf 1044909887320260616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2072749) (lf 118761349333060) (lf 2072749) (lf 2072749)) (lf 3441023)) (node (node (lf 46731190509587) (lf 8855401021365870575662) (lf 46731190509587) (lf 46731190509587)) (node (lf 12175328519692063694914) (lf 4563795980) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7986667575) (lf 1080971125435793466)) (node (node (lf 778263) (lf 6375948300) (lf 778263) (lf 778263)) (node (lf 12618104422856248573974) (lf 891794096254402580) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8658034785) (lf 927836090902626320)) (node (node (lf 15637881001) (lf 108864469516356) (lf 15637881001) (lf 15637881001)) (node (lf 1990885) (lf 4563894320) (lf 1990885) (lf 1990885)) (lf 3293509) (lf 774711505353768988))) (node (node (node (lf 11476885643) (lf 981877085797302312) (lf 11476885643) (lf 11476885643)) (node (lf 138001260109995) (lf 828737102253850632) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911055) (lf 1098997069622706246) (lf 16040911055) (lf 16040911055)) (lf 1080971122617221136)) (node (node (lf 5838675991) (lf 8265105228598277226574) (lf 5838675991) (lf 5838675991)) (node (lf 1695889) (lf 127550328700940) (lf 1695889) (lf 1695889)) (lf 8389615675) (lf 1135023667417153620)) (node (node (lf 8191210140627507527822) (lf 81370236403732) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14564376788) (lf 14495907876) (lf 14564376788) (lf 14564376788)) (lf 3293453) (lf 8043708236831480463376)) (node (node (lf 1053944578930204810) (lf 122608834658374) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1908965) (lf 127557845188656) (lf 1908965) (lf 1908965)) (lf 3227987) (lf 1008900885000749084)))) (node (node (node (node (lf 1597573) (lf 954848890963263516) (lf 1597573) (lf 1597573)) (node (lf 7583703057) (lf 1099000918718709842) (lf 7583703057) (lf 7583703057)) (node (lf 1080992019110461608) (lf 972892980581646392) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3514795)) (node (node (lf 11745222791) (lf 927843789363068986) (lf 11745222791) (lf 11745222791)) (node (lf 1597507) (lf 891787499184635912) (lf 1597507) (lf 1597507)) (lf 8255332403) (lf 1008913529384468508)) (node (node (lf 14698127515) (lf 9298240000213807661152) (lf 14698127515) (lf 14698127515)) (node (lf 8929188018558074372242) (lf 118757188304916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140754468946164) (lf 819734300642705424)) (node (node (lf 1315106069458231330) (lf 122609640030244) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 53332555767837) (lf 108857825738788) (lf 53332555767837) (lf 53332555767837)) (lf 3522847) (lf 954855485616750616))) (node (node (node (lf 4630683653) (lf 927836092513239080) (lf 4630683653) (lf 4630683653)) (node (lf 16376070322) (lf 666607516205088776) (lf 16376070322) (lf 16376070322)) (node (lf 2072811) (lf 1098993765584617532) (lf 2072811) (lf 2072811)) (lf 3375481)) (node (node (lf 5570453523) (lf 1008926174841929818) (lf 5570453523) (lf 5570453523)) (node (lf 1035945575865442498) (lf 81367887151116) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13724918087124272316500) (lf 107214061633582)) (node (node (lf 87971467575444) (lf 1098983321566609416) (lf 87971467575444) (lf 87971467575444)) (node (lf 119311307530389) (lf 81370034962452) (lf 119311307530389) (lf 119311307530389)) (lf 2056383) (lf 8855139796094808195088)) (node (node (lf 1384489) (lf 101161445654584) (lf 1384489) (lf 1384489)) (node (lf 12987084341976450695200) (lf 891806189674348586) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3277117) (lf 1008906378532012056))) (node (node (node (lf 2751668233) (lf 7896134297435675148328) (lf 2751668233) (lf 2751668233)) (node (lf 8120639543) (lf 8560054936911655288840) (lf 8120639543) (lf 8120639543)) (node (lf 7584211047) (lf 127557845188676) (lf 7584211047) (lf 7584211047)) (lf 116561319460899)) (node (node (lf 10182981044251920580612) (lf 8043708257722201391158) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99740291233317385788735498) (lf 127550328537100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577781943) (lf 963883583041880142)) (node (node (lf 1319063) (lf 127550328922124) (lf 1319063) (lf 1319063)) (node (lf 135804250415303) (lf 945837291782946836) (lf 135804250415303) (lf 135804250415303)) (lf 1056865) (lf 1080958478233501712)) (node (node (lf 1400875) (lf 115455096930372) (lf 1400875) (lf 1400875)) (node (lf 1892547) (lf 134148203708464) (lf 1892547) (lf 1892547)) (lf 3424585) (lf 7895963154052764991516))) (node (node (node (lf 1206973497100812292) (lf 9298167911833444024360) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1126004372998078618) (lf 828737104401334280) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1974385) (lf 115454895603786) (lf 1974385) (lf 1974385)) (lf 107214597963800)) (node (node (lf 12282159239) (lf 9298167932724164952142) (lf 12282159239) (lf 12282159239)) (node (lf 1843345) (lf 14496268300) (lf 1843345) (lf 1843345)) (lf 16980599019) (lf 117660831383638)) (node (node (lf 270365) (lf 118757188689940) (lf 270365) (lf 270365)) (node (lf 51133398278219) (lf 101159096746020) (lf 51133398278219) (lf 51133398278219)) (lf 3457297) (lf 8265123208911926280208)) (node (node (lf 1360113478899417102) (lf 108858027245638) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 16040927463) (lf 118759201734706) (lf 16040927463) (lf 16040927463)) (lf 3359063) (lf 7600842270470639566876)))) (node (node (node (node (lf 1204363) (lf 8855419025868775440412) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 134154915053663) (lf 12282388627) (lf 12282388627)) (node (lf 7449960523) (lf 1044936275599786040) (lf 7449960523) (lf 7449960523)) (lf 3342691)) (node (node (lf 1187857) (lf 1135009372222488634) (lf 1187857) (lf 1187857)) (node (lf 680003) (lf 945830694713180168) (lf 680003) (lf 680003)) (lf 16443662547) (lf 107214598930486)) (node (node (lf 14698111115) (lf 1004384089891045384) (lf 14698111115) (lf 14698111115)) (node (lf 51132995625029) (lf 828743699323617300) (lf 51132995625029) (lf 51132995625029)) (lf 1007735) (lf 963849490866044944)) (node (node (lf 11745435783) (lf 127556167467044) (lf 11745435783) (lf 11745435783)) (node (lf 12839366271999406669852) (lf 115454895603748) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3309861) (lf 1134999473395925016))) (node (node (node (lf 9597689991) (lf 1080958479844114472) (lf 9597689991) (lf 9597689991)) (node (lf 1396146674501828630) (lf 8559955857719852957704) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1974501) (lf 1099005860212703292) (lf 1974501) (lf 1974501)) (lf 3539321)) (node (node (lf 14161191059) (lf 123156846018656) (lf 14161191059) (lf 14161191059)) (node (lf 8486466157489704943750) (lf 101158828146700) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980549875) (lf 981891933365026870)) (node (node (lf 10537353364) (lf 6375637004) (lf 10537353364) (lf 10537353364)) (node (lf 118761551708308) (lf 81368827068436) (lf 118761551708308) (lf 118761551708308)) (lf 1958079) (lf 7895963147455695224848)) (node (node (lf 31338833158153) (lf 1044940129259290680) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153045214564909216) (lf 1044928579018391594) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3440961) (lf 963883575726948376))) (node (node (node (lf 92368171745412) (lf 8265096200508301541416) (lf 92368171745412) (lf 92368171745412)) (node (lf 8120639513) (lf 74771354484744) (lf 8120639513) (lf 8120639513)) (node (lf 7449927759) (lf 1099005860212703300) (lf 7449927759) (lf 7449927759)) (lf 878287698908119056)) (node (node (lf 14295408787) (lf 9298086856935755857978) (lf 14295408787) (lf 14295408787)) (node (lf 61028197523471) (lf 101161244229644) (lf 61028197523471) (lf 61028197523471)) (lf 66528306077753) (lf 113262784872526)) (node (node (lf 1269911) (lf 81370236289044) (lf 1269911) (lf 1269911)) (node (lf 8191327264458147414166) (lf 1098997066267262996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304157569248) (lf 7822203192758487072784)) (node (node (lf 96218878664843) (lf 12818546756) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089999768121016514) (lf 14496071728) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3260747) (lf 756690507358601244))) (node (node (node (lf 1171471) (lf 819750801236213806) (lf 1171471) (lf 1171471)) (node (lf 8389107771) (lf 118756383096840) (lf 8389107771) (lf 8389107771)) (node (lf 1657395039200722992) (lf 1099005860212703306) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 117660831105048)) (node (node (lf 10330320810210796666888) (lf 9298140914424935563348) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1728595) (lf 81367887282196) (lf 1728595) (lf 1728595)) (lf 16846315707) (lf 119859854639194)) (node (node (lf 6509830169) (lf 1044916484390510612) (lf 6509830169) (lf 6509830169)) (node (lf 138003407855771) (lf 101161244229668) (lf 138003407855771) (lf 138003407855771)) (lf 3277077) (lf 94568469200920)) (node (node (lf 11745452175) (lf 115455096930378) (lf 11745452175) (lf 11745452175)) (node (lf 16040911047) (lf 1044936275599523896) (lf 16040911047) (lf 16040911047)) (lf 3359067) (lf 9297978754052024352796)))) (node (node (node (node (lf 872488965) (lf 1008892086491807772) (lf 872488965) (lf 872488965)) (node (lf 133603213631667) (lf 1099005860212703327) (lf 133603213631667) (lf 133603213631667)) (node (lf 1958123) (lf 6174572604) (lf 1958123) (lf 1958123)) (lf 3441009)) (node (node (lf 10035244966473436872712) (lf 113261241368654) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1630279) (lf 1044953869933412360) (lf 1630279) (lf 1630279)) (lf 16846315731) (lf 123158389948512)) (node (node (lf 33537051025429) (lf 74773166587912) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734814781461) (lf 828743701471100948) (lf 46734814781461) (lf 46734814781461)) (lf 909407) (lf 79172890460176)) (node (node (lf 12282355847) (lf 6375899184) (lf 12282355847) (lf 12282355847)) (node (lf 778319) (lf 127550328897572) (lf 778319) (lf 778319)) (lf 3359023) (lf 116559775957016))) (node (node (node (lf 1171591) (lf 783718702192640040) (lf 1171591) (lf 1171591)) (node (lf 12416639127) (lf 74770817515528) (lf 12416639127) (lf 12416639127)) (node (lf 1974445) (lf 1044943972181000260) (lf 1974445) (lf 1974445)) (lf 3416479)) (node (node (lf 14161240211) (lf 138550008840312) (lf 14161240211) (lf 14161240211)) (node (lf 7046995977) (lf 127550328438796) (lf 7046995977) (lf 7046995977)) (lf 1135041812513980628) (lf 1135014320695902262)) (node (node (lf 221207) (lf 6375833612) (lf 221207) (lf 221207)) (node (lf 1761367) (lf 1044916484390289428) (lf 1761367) (lf 1761367)) (lf 8658067569) (lf 9297915697060171284496)) (node (node (lf 57728186064937) (lf 6375948348) (lf 57728186064937) (lf 57728186064937)) (node (lf 942187) (lf 891813885987192880) (lf 942187) (lf 942187)) (lf 3547567) (lf 1008922871206674456))) (node (node (node (lf 2885787659) (lf 8855401018067335692328) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 74772965097480) (lf 1531963) (lf 1531963)) (node (lf 16175194319) (lf 945864779573641286) (lf 16175194319) (lf 16175194319)) (lf 954870333050617872)) (node (node (lf 14295408773) (lf 9298239979323086733370) (lf 14295408773) (lf 14295408773)) (node (lf 13893165199) (lf 108856349327372) (lf 13893165199) (lf 13893165199)) (lf 13872528070710259417144) (lf 1008922871206674467)) (node (node (lf 1237135) (lf 122605479165972) (lf 1237135) (lf 1237135)) (node (lf 123709622509781) (lf 101158828245028) (lf 123709622509781) (lf 123709622509781)) (lf 3318163) (lf 783705508053106704)) (node (node (lf 102816082649227) (lf 127550328922180) (lf 102816082649227) (lf 102816082649227)) (node (lf 7047258149) (lf 118760543928368) (lf 7047258149) (lf 7047258149)) (lf 3457359) (lf 927836091707932700))) (node (node (node (lf 5301723143) (lf 1008901985586118702) (lf 5301723143) (lf 5301723143)) (node (lf 1564859) (lf 945830694041976840) (lf 1564859) (lf 1564859)) (node (lf 1974511) (lf 1044950569250947154) (lf 1974511) (lf 1974511)) (lf 13087211544)) (node (node (lf 10330428900450345582600) (lf 8855446079352376918102) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 102158438020456222141603906) (lf 1044916484390027284) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 9298289549712696230074) (lf 1135030264486920288)) (node (node (lf 10805813393) (lf 6375833636) (lf 10805813393) (lf 10805813393)) (node (lf 137453853434010) (lf 127550328635428) (lf 137453853434010) (lf 137453853434010)) (lf 3490073) (lf 1008892084880637976)) (node (node (lf 26941189333009) (lf 14966030410) (lf 26941189333009) (lf 26941189333009)) (node (lf 1892551) (lf 118759604387896) (lf 1892551) (lf 1892551)) (lf 3244381) (lf 8855274910680699322396))))) (node (node (node (node (node (lf 1106053) (lf 8043735265026314502172) (lf 1106053) (lf 1106053)) (node (lf 3288670225) (lf 115455097012306) (lf 3288670225) (lf 3288670225)) (node (lf 8121032745) (lf 891813887463702584) (lf 8121032745) (lf 8121032745)) (lf 3440993)) (node (node (lf 13892722831) (lf 1080963977670688822) (lf 13892722831) (lf 13892722831)) (node (lf 1441222253529727008) (lf 891787497976676360) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1990771) (lf 1099005866923688040) (lf 1990771) (lf 1990771)) (lf 954870333855924252)) (node (node (lf 10537361555) (lf 9298239996915272777818) (lf 10537361555) (lf 10537361555)) (node (lf 133605092925651) (lf 81367887380500) (lf 133605092925651) (lf 133605092925651)) (lf 14020102025499227422780) (lf 756683904919994384)) (node (node (lf 352291) (lf 6375948324) (lf 352291) (lf 352291)) (node (lf 51133398294557) (lf 6174572580) (lf 51133398294557) (lf 51133398294557)) (lf 3359007) (lf 819747494782369816))) (node (node (node (lf 2483134469) (lf 783720904437121064) (lf 2483134469) (lf 2483134469)) (node (lf 16443138197) (lf 1044909887320064008) (lf 16443138197) (lf 16443138197)) (node (lf 16980517099) (lf 1044943972181000252) (lf 16980517099) (lf 16980517099)) (lf 3277173)) (node (node (lf 3422724115) (lf 1008923975818674262) (lf 3422724115) (lf 3422724115)) (node (lf 98531217821735768159698950) (lf 81366276538380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 68727597867123) (lf 138551552737404)) (node (node (lf 51131384569869) (lf 105012488011784) (lf 51131384569869) (lf 51131384569869)) (node (lf 64327135043605) (lf 81368827002900) (lf 64327135043605) (lf 64327135043605)) (lf 2105535) (lf 6862891436130552741904)) (node (node (lf 126455515512966) (lf 118759201955890) (lf 126455515512966) (lf 126455515512966)) (node (lf 1843297) (lf 891806189405896746) (lf 1843297) (lf 1843297)) (lf 3522871) (lf 819750793317302296))) (node (node (node (lf 1122313) (lf 8855274917277769089064) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 765686708007419912) (lf 1515577) (lf 1515577)) (node (lf 1135039063198040236) (lf 115454895603780) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3473791)) (node (node (lf 15944596496389) (lf 8855446057362144362542) (lf 15944596496389) (lf 15944596496389)) (node (lf 12175256455500754599946) (lf 108856349163532) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577880279) (lf 107214866939962)) (node (node (lf 778255) (lf 115455096930316) (lf 778255) (lf 778255)) (node (lf 119311441748167) (lf 8560181044298291658772) (lf 119311441748167) (lf 119311441748167)) (lf 1056889) (lf 954857688666898448)) (node (node (lf 15637749897) (lf 12818399300) (lf 15637749897) (lf 15637749897)) (node (lf 1876163) (lf 115454224334896) (lf 1876163) (lf 1876163)) (lf 3342661) (lf 6420223628153316507676))) (node (node (node (lf 93468824289419) (lf 9298140890235679752232) (lf 93468824289419) (lf 93468824289419)) (node (lf 138001260044443) (lf 828737102790721544) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911023) (lf 1044943972181180486) (lf 16040911023) (lf 16040911023)) (lf 107212048367632)) (node (node (lf 5838921751) (lf 8855401038958056620110) (lf 5838921751) (lf 5838921751)) (node (lf 16175079631) (lf 118760543928332) (lf 16175079631) (lf 16175079631)) (lf 8255266907) (lf 981902379597906006)) (node (node (lf 1318945) (lf 122605479215124) (lf 1318945) (lf 1318945)) (node (lf 15034163414) (lf 6174408740) (lf 15034163414) (lf 15034163414)) (lf 3326221) (lf 8855391997673941401616)) (node (node (lf 1053944579064422538) (lf 945864786217418822) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16443580645) (lf 134154915053616) (lf 16443580645) (lf 16443580645)) (lf 3277139) (lf 1080958479038808092)))) (node (node (node (node (lf 1138823) (lf 9298113862040845713436) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 14496292956) (lf 1466419) (lf 1466419)) (node (lf 128108541542568) (lf 118759604584504) (lf 128108541542568) (lf 128108541542568)) (lf 3539297)) (node (node (lf 13892706439) (lf 1008908582655885370) (lf 13892706439) (lf 13892706439)) (node (lf 565315) (lf 9002902895471056437256) (lf 565315) (lf 565315)) (lf 7718199347) (lf 107212853674012)) (node (node (lf 12550627475) (lf 1135030259722158176) (lf 12550627475) (lf 12550627475)) (node (lf 8929206032956583854226) (lf 81370034864148) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1056887) (lf 837748699420622864)) (node (node (lf 10773348921001831055364) (lf 14967046180) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 68725987057693) (lf 1044943972181000228) (lf 68725987057693) (lf 68725987057693)) (lf 3178789) (lf 1008898681950502936))) (node (node (node (lf 4630814725) (lf 954857690277511208) (lf 4630814725) (lf 4630814725)) (node (lf 134152768077972) (lf 7305577260705321746440) (lf 134152768077972) (lf 134152768077972)) (node (lf 16980467885) (lf 14496268348) (lf 16980467885) (lf 16980467885)) (lf 3424633)) (node (node (lf 10134659219) (lf 1080983768879988826) (lf 10134659219) (lf 10134659219)) (node (lf 963883583311200390) (lf 81368424022028) (lf 963883583311200390) (lf 963883583311200390)) (lf 13724936101522781798484) (lf 1135014320159031342)) (node (node (lf 87971467575444) (lf 1098953083654496264) (lf 87971467575444) (lf 87971467575444)) (node (lf 134704470319253) (lf 1044916484390223892) (lf 134704470319253) (lf 134704470319253)) (lf 2023663) (lf 774711504548462608)) (node (node (lf 31339370061861) (lf 101161445703736) (lf 31339370061861) (lf 31339370061861)) (node (lf 1585337444088922144) (lf 8560181056392919564330) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3350935) (lf 1080963973643681816))) (node (node (node (lf 92918464454791) (lf 8043708250025619996712) (lf 92918464454791) (lf 92918464454791)) (node (lf 66524279136281) (lf 801715503818473480) (lf 66524279136281) (lf 66524279136281)) (node (lf 7584211023) (lf 134154915053636) (lf 7584211023) (lf 7584211023)) (lf 123158389325859)) (node (node (lf 10182981046450943836164) (lf 8265123229802647207990) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1695823) (lf 101159096745996) (lf 1695823) (lf 1695823)) (lf 16577650871) (lf 981897981551394894)) (node (node (lf 1319055) (lf 134148203995148) (lf 1319055) (lf 1319055)) (node (lf 119311441649815) (lf 9002956945263654748180) (lf 119311441649815) (lf 119311441649815)) (lf 17249050865) (lf 94567664648208)) (node (node (lf 10994736874783047434250) (lf 122609640030276) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1990891) (lf 108856349327408) (lf 1990891) (lf 1990891)) (lf 3457353) (lf 8043537106642709839900))) (node (node (node (lf 1206980094371930122) (lf 1080956277599633448) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1126004372998013082) (lf 8560117987306438590472) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 62129856913457) (lf 14496268362) (lf 62129856913457) (lf 62129856913457)) (lf 107214866432024)) (node (node (lf 14429642887) (lf 8265105231896812109908) (lf 14429642887) (lf 14429642887)) (node (lf 1974417) (lf 127557845188620) (lf 1974417) (lf 1974417)) (lf 16980599003) (lf 1135024766928781398)) (node (node (lf 6509830173) (lf 122610043224084) (lf 6509830173) (lf 6509830173)) (node (lf 67626206978131) (lf 101159633616932) (lf 67626206978131) (lf 67626206978131)) (lf 3490065) (lf 8855446040869469945872)) (node (node (lf 11142328842871013457934) (lf 1044943978019749958) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16577798375) (lf 101159633649720) (lf 16577798375) (lf 16577798375)) (lf 3408215) (lf 8855220867485170778140)))) (node (node (node (node (lf 1597579) (lf 981870488727535644) (lf 1597579) (lf 1597579)) (node (lf 16308953267) (lf 134155385634932) (lf 16308953267) (lf 16308953267)) (node (lf 8255266891) (lf 1098979471933538360) (lf 8255266891) (lf 8255266891)) (lf 3506539)) (node (node (lf 26939175854093) (lf 954876382243618894) (lf 26939175854093) (lf 26939175854093)) (node (lf 1630403) (lf 8560235080896750436360) (lf 1630403) (lf 1630403)) (lf 16443662515) (lf 113262785298510)) (node (node (lf 14698373275) (lf 105012487553032) (lf 14698373275) (lf 14698373275)) (node (lf 64327672045651) (lf 828743699860488212) (lf 64327672045651) (lf 64327672045651)) (lf 1007727) (lf 981863889643962384)) (node (node (lf 15503581353) (lf 134148203995172) (lf 15503581353) (lf 15503581353)) (node (lf 794719) (lf 1098993765584617508) (lf 794719) (lf 794719)) (lf 3326245) (lf 95669054717976))) (node (node (node (lf 10134560903) (lf 94569275260968) (lf 10134560903) (lf 10134560903)) (node (lf 11437512781245968695318) (lf 9002677715489687502856) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16175112365) (lf 108856617779268) (lf 16175112365) (lf 16175112365)) (lf 3187075)) (node (node (lf 12013723795) (lf 1135030262943416416) (lf 12013723795) (lf 12013723795)) (node (lf 7047012421) (lf 4563697676) (lf 7047012421) (lf 7047012421)) (lf 16443662549) (lf 1008913531129298998)) (node (node (lf 10738704532) (lf 93464864047116) (lf 10738704532) (lf 10738704532)) (node (lf 1098997070630109332) (lf 945837291111743508) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 9445859000902036996286) (lf 8043537100045640073232)) (node (node (lf 57728185999397) (lf 12818350140) (lf 57728185999397) (lf 57728185999397)) (node (lf 876645) (lf 828760191729549360) (lf 876645) (lf 876645)) (lf 3473729) (lf 981897974504865816))) (node (node (node (lf 92368641532038) (lf 8855392010868080934952) (lf 92368641532038) (lf 92368641532038)) (node (lf 66524279021593) (lf 891787497708060680) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449731119) (lf 108857825771590) (lf 7449731119) (lf 7449731119)) (lf 107213927612432)) (node (node (lf 10537312389) (lf 9298113878533520130106) (lf 10537312389) (lf 10537312389)) (node (lf 12322920488879339945998) (lf 1098979471933243404) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13872528070710259515496) (lf 1135020368882270286)) (node (node (lf 1269903) (lf 122605479100436) (lf 1269903) (lf 1269903)) (node (lf 9076798002144061571222) (lf 1044916484390486036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371) (lf 7895990169053459496976)) (node (node (lf 129204361732267) (lf 6376095812) (lf 129204361732267) (lf 129204361732267)) (node (lf 1876069) (lf 6174572592) (lf 1876069) (lf 1876069)) (lf 3293515) (lf 9297915703657241051164))) (node (node (node (lf 3154255887) (lf 837765199745728558) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860061) (lf 74772965195784) (lf 68723570860061) (lf 68723570860061)) (node (lf 13577380161132323209264) (lf 118761349414994) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 119859854393368)) (node (node (lf 10330428900450345598996) (lf 1008922872817385556) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 50033618231379) (lf 81368424153108) (lf 50033618231379) (lf 50033618231379)) (lf 16846250203) (lf 1135026965952036954)) (node (node (lf 270353) (lf 1099000914557960212) (lf 270353) (lf 270353)) (node (lf 137453853434066) (lf 1044936275599491108) (lf 137453853434066) (lf 137453853434066)) (lf 3293461) (lf 819740897712504856)) (node (node (lf 16040452267) (lf 122609640030282) (lf 16040452267) (lf 16040452267)) (node (lf 1958119) (lf 1098979471933276216) (lf 1958119) (lf 1958119)) (lf 3391835) (lf 7600896313666168111132)))) (node (node (node (node (lf 1409359877) (lf 9298167905236374257692) (lf 1409359877) (lf 1409359877)) (node (lf 133603213598867) (lf 666607512983797768) (lf 133603213598867) (lf 133603213598867)) (node (lf 2056427) (lf 127550328700988) (lf 2056427) (lf 2056427)) (lf 3457393)) (node (node (lf 10035244966473436856328) (lf 981901278542774356) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 5839118407) (lf 1098997065461956616) (lf 5839118407) (lf 5839118407)) (lf 16846315699) (lf 131952938975267)) (node (node (lf 51129505521677) (lf 891817738707189768) (lf 51129505521677) (lf 51129505521677)) (node (lf 64327135158293) (lf 8560117993903508357140) (lf 64327135158293) (lf 64327135158293)) (lf 14093889000144529899614) (lf 1134986279256260624)) (node (node (lf 15503646895) (lf 14965833776) (lf 15503646895) (lf 15503646895)) (node (lf 1843423) (lf 134148203970596) (lf 1843423) (lf 1843423)) (lf 3326259) (lf 123156845821976))) (node (node (node (lf 13355835527) (lf 9297942731852075089960) (lf 13355835527) (lf 13355835527)) (node (lf 16577405111) (lf 74771354386440) (lf 16577405111) (lf 16577405111)) (node (lf 2072805) (lf 1098987168514752580) (lf 2072805) (lf 2072805)) (lf 3539325)) (node (node (lf 14161436819) (lf 8855256906177794457646) (lf 14161436819) (lf 14161436819)) (node (lf 180326886850568) (lf 93463052107788) (lf 180326886850568) (lf 180326886850568)) (lf 2023543) (lf 927848738104918074)) (node (node (lf 221199) (lf 12818350092) (lf 221199) (lf 221199)) (node (lf 65426781003847) (lf 1098959680724041748) (lf 65426781003847) (lf 65426781003847)) (lf 8658067553) (lf 783720902826508304)) (node (node (lf 57727649128457) (lf 122609640030268) (lf 57727649128457) (lf 57727649128457)) (node (lf 106994141370981130044981282) (lf 118759604289584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821) (lf 1008926169741606936))) (node (node (node (lf 5033271307) (lf 9298122875837170237480) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 1044909887320358920) (lf 33539064487979) (lf 33539064487979)) (node (lf 16175194287) (lf 8560235114981610897478) (lf 16175194287) (lf 16175194287)) (lf 963877532305375248)) (node (node (lf 954848892909928580) (lf 1135009369001230394) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1071978770998018190) (lf 4966613004) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 13872528070710125199416) (lf 1008922877850550356)) (node (node (lf 1826967) (lf 891817739512496148) (lf 1826967) (lf 1826967)) (node (lf 123159866687700) (lf 4026925092) (lf 123159866687700) (lf 123159866687700)) (lf 3178765) (lf 8855256889685120040976)) (node (node (lf 837765199746654346) (lf 134148203995204) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7852564549) (lf 108857825738800) (lf 7852564549) (lf 7852564549)) (lf 3490127) (lf 954857689472204828))) (node (node (node (lf 5301985295) (lf 1080959579624177710) (lf 5301985295) (lf 5301985295)) (node (lf 1564855) (lf 118756383162376) (lf 1564855) (lf 1564855)) (node (lf 16175194345) (lf 1098993765584699474) (lf 16175194345) (lf 16175194345)) (lf 138551552344088)) (node (node (lf 1269787) (lf 9298167937122211463254) (lf 1269787) (lf 1269787)) (node (lf 102157552558725185994768402) (lf 1098959680723779604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2072701) (lf 131954482544752)) (node (node (lf 15100813469) (lf 12818350116) (lf 15100813469) (lf 15100813469)) (node (lf 53332555817045) (lf 108856349327396) (lf 53332555817045) (lf 53332555817045)) (lf 3522841) (lf 85769960259608)) (node (node (lf 62125695688745) (lf 127550328922186) (lf 62125695688745) (lf 62125695688745)) (node (lf 1908841) (lf 101161244327992) (lf 1908841) (lf 1908841)) (lf 3277149) (lf 837755300651417628))))))
set_option maxRecDepth 524288 in
private def p19422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe40d34d1d821a0df21b9c4e306e5144608b84fb06f911e6064812888e711e428884729a3705bc6874d1982da345e2a582889a2b15bc2dc4d13810a3262688c54d0511341630f847699bf113c14f82d8997b16ec3124cb58c460eba652c57d0b71325e14f82be96d7343c311c60b0c4515c62b8809c8f0f176c2b4464b88d23262324c09d0ae211da323c55b0b85191627183708c87343c320c507006f189c3024035806a00dc0b2440b87ca102a31ec1490c2915c62b886248c03138c300463b80f2027231bcb6107be2daa318c53f071e343a2d4c5a90c1d18ae1cb8ca48bdf13042f743ab8a8a0eaa02cc24f00b1188613e8d048bef0e842fb460d8502337a124c7870491073e20c81ce8c030e6465e45f987c206422dec3dd1969062e0c2818a83a3061c0e842cd85260b32164c177192d084614982c883130624108429b851e0a6a153c291054d0bf614a82fc86070a5418142ff852a0bfa1b9c39906e50b5e1ce82d68b1316f42c445bb8b7a16ea2d4c5bd0b51169e2de85a68aff16f42bf45718b7a15c20a4c60d0291160e30685828bbf18342ef45af8c1a17e22b7c60d0add15f6306857c8b2f16bc2cb45678b5e159a2cfc5af0b3d159630085648c3f188430f45dd8c4217722e7c6210b9d17c631885f08b9b18c42e646278c7a18ea2f5c63d0bd5184632186108aaf190c2ab45f58c8617d22f6c6430bd9176e32185da8b43190c2d046198c32189a2ffc6190bfd16b630c85ac8bfb18ac2fe45d38c56174a2b0c62b0ac1163631b858c800b18dc00245e38c6e178a28fc6470a3d185e325851e8c2b192428f46138c8a147a308c6410a3d106e30b841a877f184c1df458d8c220efa2c5c615077d05262c581488b1316340a445878b1205222abc587029100162ab800486e30e641b8434387360d0a1a2c39b06890b661ce82d8858f0a4c16342cb85260b2a162c29305890c0614a83009a1f0e5c1d543a9872e0ea2686c17b19f909ae13e826a99bb09f466e4ced853233b2661c3fd19850eb60bc83ac876b15341da4cc589423312654c28f1951342e0bf8136996700ec65940b184fa02c216fc3a505bd0dde1d0837686130a64184427184fa09c2134c27d04d10c4614c831086170a6418542b3852e0aca1adc3a306b50d661d1835886af0e8c1ab424584fe0912158c29705610ab614b82ac855f0a5c157430f85320c3a1aac3a306a90dee1d0837a86f30e841bc437d87420df215ac2970569338e14c8ce2994f0e8c6534caf84fe32ba684c0f71a0f181c2bdc6310af507e60d181a907ee07e22f9c60d0be5168e31885a29a0b074c13446298b8a18a2681c5770c513406213843307a90ad602283fd056933fe27884eb044102360468089003533f61cb854d075533ee5878bc902422b2a65fc54d071a03246168cbf19ed33e6277850c99ef05b41398101025133d618f8c468bef045404081648bdf15141cd8cf505ee17d42fb86430c7a180c2f783ab02720d0a207c3e5081d16162de858499df05ec6774cf5820a13a417b837084d713c413543af872e0eba679c3f3081d33c66268b530646320a22dc45b08b20f5263fc6070c5f18c43174c2d872e05bc1c683aa8f0f094c12a824d0f0d30861f9840a8f632d64629831d18fd09263d882489087210c3f44b31966230b418e8c2099df0e5c2a683ab19760a22421c273112509b613e826c8f630944125884284931ec4124879299db02d41874ceb97260c545c24ce987460e7c1b14ce78442006c0ee811304dd339601c81a899c70e841d1830899c30fec1fb853699bf074c135430d853202d41864cdd89e209b266dc2990619336620e83d499af00c402a45d787e606922cec5d70b39335603b81f084df09f41374cd384fa13c41374cd1821604ca667c46708c60f52631cc63189a0aec61c4c63857a0ae463145c58c0217122bbc6010aed2a8e54a8aa306362a02666c3c9079613f264ac3fd1929332e22880770c06190c2ce81f09993150414343ad872e15241d64cc78b32163a0e7c061039d331605f8310998708ec64a4cc18c86167265fc6050b0318f42c044ed89da13ac1ea4cbd82060dca65dc5b90c17183430543b582f60a2a09bc39f076904d609a814b026d32e62788536996f17b43218578996b06cc0c74cb3878e0f04158418d830a0632656c185195932c615b8bfc8abb15745fe4caf899e03c4122455d99660f5c65785c50aba16546584cb380522b4a657ccaf07d2304a657c28f07ae32bc14d4cb196e606460c28190995f0c8460745d18ba218dc2df4cad804e0642655c00f0012014a654c3df005a0c9c14d4ca7899e03c41ab4ca582de05241d585870c86180a651c5930aeb18642ba4ca18ba218dc2af4c9f81ca130464ec0fb1937137427cc57d0c1a18ca02cc0e3098608e426e85a10c8618b202bc059000e015a058c4f904d502be05880af02c9326614081f88c370e9423482de8bcf147c23b86410baf190c30d45c98c6e17422acc5590b91166631b85988ab7156c2f3459b8ba618ac2f2456d8b3615742eb40ef8c1203b6310856c81d703ac077801a81d303b4074801a992f01dc100809c992b01140d44c93809e014400d4c0d97fa0c546064c91829a05540994c8f829e055c0994a8b856e0af4545418f830a063a646c03d008205923aec203041a1d72645c17b050d) (ReplayFast.packedGroup 6 0x284e1a08a1289af135c31786129a0b31fc26e4d03865a279a671c48b095d23e607281750a7e34246874341873e0e8c1b3433f87460e944e342d3873e0e8440788f5070623e203ec341067e0b4c168863c80f701ec03e80048f770e7c1d087ba998b340c25747bd848a085c0cd83d48f771eec3de83830ef507be03f81ee93ab275419c4cb993de0a2a4f8c62308ed27be68285b693d700e402a49e787460e8418549db892a338a185c0b50615275614c8cc4938f00ec15749c58aa2342a4e1c345136f0aec26e49b58702201a08bc4fb022e09ba1d5c397071612ac1d58c7f09b115d62a78cb8877b02f41958cda86030ef418045638aea158a4d5c4ef06ed268e02f806c933704341bd4995899e3632010c02700422882323c6470535261601783e3053524fe056893e92bf0f8c4acc02f032124fe2478300925b378c30a459f805e37622c5c5bb0c6906260c4859f0b15225613c8894925702d406f49278786247e1e784bc923700bc48d47a7849a09543d3491b9236063a256c4870959246e6e785948597017c1b682ca8a5b0f2c0d540238046377c2968047124e2612296c92b125a008c1ee8191125624b401183dd1bbe09fc14085950b8a246c14d891f056e00e40d583cb0626377c296815906fa27ac18a832313ce33b44af491b8b2a159449f891b138e00e40368071012a27540918d6d12b124ae4968027005e24fa011c92b0046268c6f389b50506270a495c0231256249c4ed497f807235b2496c92d12fd261648d82bb138924b60118ddf132a0adc4c249278046377c15e82b913dd175e24a8cda804709fc14085d7035a071c49689ab07c2266c48d8023031e16542e2829b0642249a4cdc92d13560f8413f82810bae06b4010818f1356008449683e1094a09fc14085d7038a377c2ca85c513360a6c18d8dc6933716542b28021133624fc04c89c700d926ae13f82810bae071c6ef89851bf225fa496c92d04fe0a042eb81c51356266c14189b6925b09fc14085d7038e377c48b89f11259245e1f383f31be5008e0178023122d27c615c89f09bf70f9c6f94df98572245a4e3c05f138d37de1f284089beb07a421081e69b8f08b46e382b913cd37ce2408408923f0adc15e891e9be308044134def846608b413e827f1bdb02cc1104d6f89f203da2cec2051ade167466a4deb835600e40e54de9892a02d41978cda9bcf070c6da4de580ba01b2108c4190421378e1ce807f02913786126870c9bbf09fc1408ddd87fa01140d54ddb805e0f8c6ecc29b0b8e165c0c84dd780be372a6eac34700760aca6e9c06108320b2a6e8c05f00e1373e2e2829a9b9b16942be80f69b9716542b280709b93125425e4dc784fa09fc6e2c0bf094208826e1c18b1b8315840364dbf849622226dec27d050234e22c8c05d00e115862b085909b770d1c1864db98c32164a6dbc49519d936d613f82811b6700e40d14d6f88a235ba6d8c4e50c2136be2d085b09a93127c6a44d5f803602346af4dad8056062a6d5cc9903ae065c1ea4da982fa04ca695c1171a5500de29f8036810705d40248d0681030204041801a9a2b34541454da78a9a36960bc83ae9b47131407382389b430e3c0954d9f81ca13041a14be197c20ae45ec4d9d841e1294118485b871e216a6cdc1b516d136662c086051a1d28ee51d8d9916ee06c45e14d99837e06e45ae4a3b94a229bc0d98a3a8b4f05d42d34d978c0e1824317861f09ba146c23845a7875e364c2d3860e9b0b093c6c24d95910e364e12780e3098608e26c8c40110d1363e3cf88b3110a100402c4c6198c2312c15b8c82956304940938ab09847308c60d82b7186122c66c788b107061faa6c7c381071e1f8a658c40110e530166088cb118093636078835a9b17138c3214d8982ea03ea6c3c4c109b136160718d7c9b07041c09640bd817a02e40b24d818266334408481e49aff002400780549afb1514697c1751a5d35ee085826e9af301246a84d6381ce358a6bbc42103c534460bd8d10882705fc66841df8bc2045c0ef826e882310441e084129aeb0c141ab4d73809203ea6b8c4e30a0d35be10284749adb00c40294d6b871605d401b4d6981e20d6201bcd0f006e14126b3c3110671190e29f86429acb0a641bc4131821604c26b1c4c5046d178608a837c8b1316242f047878f0e02722c2c5850255161e2bd85869ac316142824d5f83aa32626aec3fd008a0aca325c0910c95356e23482f2806b00c401a801a8c7f15ec2da828a83bf18fc0ef4d598a56348a6abc5ed0c060eba6aac1070212324a131c10104c5354e08381090035098e13b82629aa3038c07d4d4f821a04ca6a6c40500961922683c3af1a0e03f26a5c4c70a6d352624d853683df115c0f74d478b72182c1d74d3d821634f26a2c1d31a46055c6694d4384f215041444d4182d618c4320c2770c8134fe29f8d0e999708146654d3d83a6348c69dc52b04dd098e27282629a7310840f04d378c4e16ca2e7c5cf0c1134d6024809c9a67030407a4cb5996a11d2698c179009234be1d78d0701f515ae2bd856a813f012404f80ef075d34b66608568994b0a1c65280fa9a5713ec1bd4437886e0f52694c29f098a039c1a2464189ca0e3c29f86409a4f01e416c82bb08ed348622882031a4134960428d2383a63262690cd19197a11d231fc11706f916162c2863e9a3f)) (q (ReplayFast.packedGroup 6 0x383604383e51c4d021e04382ed11660f940e582471bb338346d587e704f210fc45d4d8d84f2222a631c14305b1021e71982ed010d2a2e6318a8a9ae31004717408787ca07dc0e582470a56383421f808719160df40b3854b1b1a059c6ec88ad116e0e2413c8cc91a6e35c26c6c2470a5611246a18d8d080209bc4214e339c7a38866b58e329b6f38846db81fb10fd2dfe15e82bb16fd39063cb82030f4138fe05780f29a8715246a183ae9bff15346974c9d8986038c64e44f989f203ea64bcdff192e1e8c0c98dfc9c7b0f0c1e089fc9c77080c43e4e3984aa1e5a71bc32d06b537fe12a8dfe9c6b03ec27c84d89c671d34718c20110fd38be2a180589c5b00bc0c74e2b8022014a714c4ab09bd389e0e58d790802150c12c8dbb00b2389610687409c4705b413c8cc89c4336dc41a4e1d804e38746f24e1f804e01bc70ec561031d161608185851ae104e61ae8d0a81fb137c319857d01f303f409c80f89c3704f409441ff864e376a0fec1ff106a1d340fe887e9ad335a441a82070e9928167098045140938660878c929c2f151c6524e158f22092c4204ca582e63292709c045034d36be2c582869937130c64d899e954b151c0b98dae95172a745458a7e951f2a3c55282b7150938460248aa29c1f2cf41d28b5a9c1b05f40434e0b8986038c31e4e099bce1e82703c545104f05d41d741ff904e07fc105873e904f1cbc10288269c0b0124026872e85b70b6c02282b09c071cbc0268708992f080c3cb45cb853e325c1a285ed0b9536be6c98daf050d380612a88a49bff080c1258881032622226fec24d0f3137e610188808b9f173c1d74d578a86355a6f9c2ed106518d631686350b4216ec11c8139050d379e0b98d8c9bbf05ec6824dd982fa06043f24dcf9a120eba6e3c29f068936ee10687089b6f080c10488269b2b064c6ca4dab82f636326d0c4071069021e0438d9b82ba02924b3cd0d1976259a6c6c54d1a8e259a6c5c209106d35e6106874e9ad7080c106873e9a0b34141d7408787860f0429a8c8b014a021c042846a80e7130c26e406f80e600040374d69841a08243974d57898611c426e862f0c39353e3a882750e85350e3048d278c3e11c2690c86f04aa1e42683c2550f41340e0fb846a905720e413a882a995b080c3ec4c8b8296055c0524a1782fa04b2504c03b05612816234892293fb0b9423549f785b6248a4f4c835080220da4f2c17d0149201e45d827511210ef640383bc93b7333c6d549cb82ea341a04fc171013d0eae29d83aa937f0e046c5459d88a216724ddc16f1b41269629f8d6a933f05c46bc41df89f6077a4c1c54b1a4115d6013818e84fb09f42ba497b80520a6a47bc4cf11ed0086017802092e70cb46dd496b82da350a318c17f1a9d073e0b78630830f061c0e749678a9a322a4b1c32f1b6d167e1f183230b3d256651d81af037a29124abc4cf1ad1254e1f683ef0a6d00160c280050b1e062a499c4c3046d045e0e98116924b0f341e3840892470fd41584915807e0592483c1bb0382366a1d2c321064e2d5a043c3a5010e0592482c17301ed23de6c680f106560d6233ac67507a923d60b6817702e61c12479c5fd0bc920661c68b508adf113c03c85b90b6e15bc2ef861f1a4e0272230c46107a91f8e03c844f05b11b7624b84bc8aef05bc094436f849a092c3e042fb8a8a361a15ac54502ea355c6cf4295852a1b7415a42959032260c1ee836f052a0bec015818f0b2a15dc0158807139e02a44dd80cf024a276214ac3ff0fc60a521b7c81906de260a180c36d06020b2a17dc2b5056e0c4c17d4819856e0ad2403c32b13b50ad61a082b48fc70cc46744295852a24ca36ec2b713a516f64118907070624322c4c0270b7912c621081e4867f05ec2a6828b1976343214aca13052a25742588963067e0af448a44b1856e2572256c8f311ee0e0c40644538b120b5a20dc58701e90a561a0829486df06cc4cf429593a60a541b78a13142e106c26a89b314260ad422982bb12490ad61d183a5056a27a2229c031038627aa20dca1700520f6c1cf83a106420a6c2e1861908360ccc47988f7070212c220dc32107b60e8c1d080b5095a0c421b7c36f1412340c508436f852a0dbc17a834106650a5650989530fc60a541b7cce914210a5614a82a5854a0c5417dcce913a50a964ed839f07460d845024295852a017c4ed82a506da273c1ed80290536171c2b38071024e26fa157c421088d0a961d0815302b620640998806852b276c4fb89fd13960f6c0148315053616fc2f18295127e25ea14ac9fd13b627dc18a802907b60a6c2df8295073e0e8c1d2836f11ea23bc47086dd05f20bec03d82af13ca0fac152858d000a114c02e82d70bbe106a157c3a3074a0abc01d82bd124523d64fe815302b60e041c188f50266203a47ac15302b6111409987de90330e7c1d0881911e2227c1c7844511e920661cf83a1071a0e44456844512091f8e4ed815302b625cc4b3812f12d60db41cf83a11032227c3f1838d115920661b68957073e0e8440388130716111440c4953942625644b9896700be254c013898d0b2a15940388957824e255a4c6c3dd195926261b6893e92f7089c4d24959865e0c4c50989591306264c4c6898907b600a414d836d0b7e178c49f822712f5256650983130662274c01383dd05360f742e3859712b1) (q (ReplayFast.packedGroup 6 0x324c6454087810e039c50284390a8a08e43f3895908c9039e21c82550a5e01342a282391b6e1f9c12c80e712b2228a073ccbf185a224407089fc810f08e40268087089214bc07388b30d3a355c45b845d0a8e09540b9845b11320e74098822f111e09d414385b11b62130c2608885114e096407882f4826305cc12a8547116e21f43f28279050e16e42d88cc102622a94442413180fe14ac224852f04b2085c17a80e102aa378c0f98101039a09c444740e784aa039c00b823908b205f406d813105de22ec44882751bb1116600b823905de350a117c10b1ac5039e11c80e705de005a10ec11303c5039e0ba852b1176228c12a8c970a2a0eac3f3880709863364443401784720134043889b16a60874073822f0e9a005c08ece3d0e81005e39f845d0e8a01fc12a865708b614ac292852f1b56047439180171a9e12d4286411d84aa047407082f4845f01345a9821d01ce226c1178a0508b108be026821d04aa14bc026821d113605d411c8e310d42181c2d18545010e14ac1008693196e220c22d82f5042e12d4070822f0182373a10ec7970e11039e123804d1136123411c8087043a1d3432b845b04b21d042618d6b0e8e038c0ba86a101ce181c3a485a31c8a337a08ec54502ea0e5c3508dab1b9e180c08e85569ad705d41d584390ea10876026889b048e087422cc20102ea1a84303857b133e21d210ec04d04b2123200bc4590a56042c6bd826d03c6087400b4d6388b214ac136826f0436078c00bc01708b527f6109824488cb228c44380e3185908e611c804d08ca0f2c23683cf13f934a60ba83aa9a1310742234879840621e266cc10b042609b263fc0db0269256625d88aa91a731fc26d48ab8a56149428645359c3603da15ac255056914ce2be8633080213721f6c3ed0811119602680870406149429a85330a5633843498cd888c3080c43d4239809a35aa11ac46508c1013602682350472117c6c5845f0f42117c45c85450326169c44340e782f6153412683af01ce181a445c17111a508e622f823504721d3234ac21b04d918763f382791175177e29d84ab09b108e622f82350f42117c11a88b908be08d40268193110e093c26180e3133e15e42d0823888c7092c4454235846a0bb46dd8d79009a11240c98a0501563892073c62f01ce12946c34235809a08d445a845f0326152c6c742358a9201340bd8e270c0e18bc11a84630d361e8a231c1930f3108d60bd8e270c0e18bc2d185f112b202142a4846308ce11a404385df0d2a281430e80e31a5e011c34d889d046a279469487e9115630b44528cdf8a5614bc18384b7094508d610782348d37100403946958326013230ec4491c8622222efc5df0c3a0f54719840100e60a6414b869b132a1a52502c2551b7d1a5e14c84a107a9187635283d48bbf1a5c1ea44c58d3a0f5217ac21704890b5e2ef8cde809b117c0438d69098a117c3d086a3199e0bb422f883504a2013429788b30a9a34bc07080e511520bd41ad849505ad131622f861c85eb119c50240e7898a039c295852f0be2168c17a4c2d82ea03246848c2c9ab730440d98b72856b039415a8d87063e373a5c7cb8f05722e224acc45f1ab5143e2008da089bf06c45cd42f58686358c17a820f0945136e26f850f09b506ee4ac81bb1475355e6ab883296a72d4c3a7489b91361d2a62cca8718b20af461b4df384ea139425585049be3018c0f14dd984aa379a4d2c367134a0da26b7c1e300c602926abc1fb10f9341613c87e4934b0c144ca451582ea0eac2558515134932de12a8de704ea09e443b87d9021609b41078213126621d2043c435010d2d4e100888092af096420b48d3809208da3cbc2010f2d226e100887c90ff35bc26c46a18a8a0eba34fcd0919f91236246869f03f61cfa34fc72f091b081c6f84417842632ba160c54510dd02ae2008d56810f021c16087a0810f02ac6db84691ad20b0404383e907822824023883505da0b5e1288173116615346f38dff027a038c0728887115226544ab82f511660ebc30185f50c0e18bc295852511720da420384df060a143468288af1176145428083708543052c1bd426184aa092c46940ab8582021c1eb8b530e9a080443f87a108d2226c2248193015508de0728e33031332dc07d40ab917209542a38079073a05dc350869f110e130c071899f0af216842ed86110aae08dc16c82d7082e0984055848d054206225a9c8b90f42011c5a98d8b85da22ca5a9c2550a8e0fa45a94d4391761f9c64bc38f04f2259a5a9c9cb1b0a0304443825904650b06160861d841235a42248d8b1c8637ca238c1751a850b061608d79058235ac2a58449080211c430e862f03263894039c24d00e50b0617682c096872ce45a182b716a50b0604383e5008e152c2248c97087e376445a879f116e10040b984710c3a18942e6862f0b760b0471484df050e376c2808b9c9bb3152c0238e430f4622f46f389cb04f2030409a87e8810f021c6b482ed1bb138ce0728e329bb3391c04388351ad2376445c4e49842633726ecc2531bb222ca723c0871ad20bb4723493381c624ca723c087041220cc2248e431b15391610789329c8710040bd8d429c7b15142d34e33853e38be26083449c4f15241d74e0d8a920ea26cac4011a85021e71980871c1a0f940e588b90e9a091c3d08193110e36542d2857d133d) (ReplayFast.packedGroup 6 0xb362ff839480c30e741cc806108320b32008c01101bd16262c4899c971f0e741cc8b8e89130e641cd848905f92e3e02f82c691e7048c17f88f307292dfe091839485ff0e641cd80a905fd10de16385c90bf50d560a68354885710ac21b4a3f808a28fa573cc8d0355291e5d38bab0576291a520cae115ce0adc577449d893a2dfc5c74a3f87fa0ac2513ca451526289c52683e1004e061c6638190893b291451f82b71481126624e84990a6d370e18b8b82972b0c6c5ca4dbf8926124429b4da18386015a281c4e3070a140a4d9c0d101ae02322bbc2790aed26c64d989b102c9345614581430b6a15ec6b948bf82ee092c31f899e885f10bc45f409d82ee0272324c17700f2152c2278648813b345404e4d9b841a314a6ccc0e51c5d35ce0b88d729b1f15246d24be58a3611da1dac25507690d4e1a980430565296e06b81348ecf296c5f282bd17a91cc6398883b04021ce23aac7670ea90fe61fc85369b17254c2044731841a080c3984d878e7608344374c8182ee329263acc7519120db464044678a86119a48fc3e9123e111a184c495061135ee1f984089a070f2c2044beb8e8e08344514a05940a2f52587cd0317ae2fac1938b0e9ad70c8c5e94d6387820f242234d5797ae0af452e4923829e055c50b892301ae02026a7c41f088d14962a1852499ef151c552c17b1549284e0608cf6852b0a5450947c78f8e080c3e947c984ea1f226a3c123024e2c1a631c29718c5208e13a88228bfb07dc2fe490d920224341c4881a997b101423945ef86fe17ba211c42319790bd626482f49267093c4994d4389de34725dec3fd1c2501f61ce807c88a70e742294bbb97862eec15b8bbc9a23048470f4c6387ea0f52626c00b002201525d9cddb189928266318bb28bfb00e4504437b82aa0dea2e0c3930bfa1702681cd0316260c845844d03864a0c8c5ed4cdf97d22f7c15b8bd68f83094c3e04cd9810a02920d2c3f703492dae5df8c11037e29aa23ac54916d611d25f0cbe118a509ae109826a997b0fdc6814cb78f06095441b4cb581c611660b780c908b132965f08d1694a32f0c5dd82bd14a131ae6d588329447288c15b8a26985b0af415c8c6a97cf12ec1b44be1997a30b2108c06104212a66190831515312f3e1908dda9743067412d4a5794ae096a5b2c3df17412d366ed8a5494eb08cc53a822c961b08cc52bc23b046128261fb81a692570cb449546378c6e0f841f18bda940b2f9c1938b0c93df297c0db8a38895f122425748df932a0d9a468c8d114be295c15b8a5491a32f8415d82bd179d1d7e52d8b6503722f92250c4a10ebd1eb602e8dc28eef152c4f78d188d3b28146fe87a28b531a742d4469f91be1f9a34ec2550eed1496713840113e1119e200847686df0dbc46882550f5908e61768439088a1a7c2338469047228242958525002e1a7428684bb06d22f72453c8d5114d1a865a6831b167508e634f843905da1a8c34e82388aef040c1c18576847311a421f852f0d4208e4667829906b60d9c5454bdd97ca2f7415b8bd48d3f10e434f4c6387ba3872629c54b0515235612a88d4985b152c23a46239c1a188c2394ae982e603d2552cd47076913565df8be509aa2f9a53ac0b301bd289615c8ae893fb152465a4819819220621d7c17b0a9a0ebc65d8d10911f223c3f249c3997a345a46fc2731121223e139888e8f7b09643de48db84b203c43de421d84d6087466e481f82f605cc0b6877c8ff7207c13a82790ff5207e46d8273103d1fce0e98d7a8b531fcc125877e84c7073c2d4826291a30dbc46848a7914e19f23ffc8df04ea09e43ff48df904a09cc46f49bb89560e2c01b44f981ca13e46c34479872211e22e5c0490802130407285ca91930e6c260863c9187053409b40ab849e02aa3b5c24f15491d4e3b587528e4f09d413c87268ecf083410088c28eab1d9c1018754918f08ac11684b701bd23160bd83ae917f11041ea476b841a1daa392c2030e491d7e05f830e8ea71d4c3af47618ec209546f047618e3a092c3b0476f8a8e377a3b5c201117d1d4e10187528eaf1dbc3b587568eb323143ac476f84021dba462c20d118d1dbe10688c48eb31d643b7476b84061daa463c201118d1d764dd875d040223224ddc75d0ee11ea63d4820d04061c2a3d4c71b04021ea23acc2030eb102d605a8332924703440964777849a1dda46ac24d0cd9229e12586ba913712d410b822c90ff044c70c45cf8b9e0afa43dc547050d201e13988d48d3f107434f47af849a1eba3a2cc3118360af453a473f8846079a351c14d1b351a8602289228d3f0b941fb846a8d3b0f941f6469398a6322415b8c688b1710045508c670572314201fc03f05610d16260829f18c60d1229ac21319ba055412245159c6e0d9a232c2bd1449116e00a80de810f093c043427184aa09c2073c25501cd11661c6869e85b70e3c6cc89ba810f14ec0b480c90956021a11cc4b5115507ce1fa82da809b05b413c8cc90b16177a00bc01705d608e402681f284e3039426081730a8e09e46648ca50b6a17c431789c2845f21ec100874683e738c4098c2ed0e99039e064817304f20e4466485b50b7215ec2c18534810f038c261887e802f08e400b808705de1e82043c0170472021c17788b8810f005c11c808705de22ca043c017010e0bbc11c804d0d4636dc6d48109020e)))) (q (q (ReplayFast.packedGroup 6 0x2d0263cc67f05f61c0c0ba8037074e0a5c14c83330672030470386070af603dc12788df0d790bee14b829901ca038c7354037894a00dc33f87031c0e181c31782550a8a0a5c14c84d905f601f62618e6a806f129429f807d18f200dc3358c4704aa1364319860b118900de14c8279192e0e3c01b825509c2138c1bb867698f30a643478279071e00dc27084e306ee1bd2637c4010d71311e14b82990982130c65e492d88ae24b203ec07d15f7030409a407d98fe01f22b8c6e7132a1ad203ec31305960cc403e40379a6e00dc0ba866a80fb14fc1d38297053215c45938b2516522cb41c78e5b0cd635941bb817501fe05540ab852909c214ac1ad82df0d1201f43424571874e311c2b88b3b1bb62bea623c2991a5609d413c86828f0f113c3c34c418de234ac36144778a96080c23b4c0d889e11445f6c6d101221aaa5c9c0790cb92e460b681030251141627185410a0926260ad85368c8f00bc1f1864713112d2e1f18e2c95d7042c1344abb852e0a6461c82b718f20c6c643430387360e6418145e980a639ba165c00d002639bc16580528b8b0f8c48d42cb988e0a6404a85c5170a2e445c98ceb157600a402f806d0abe159c2e485c7059625ea2e2cc471cde004c006829900aa06b42e28c41188a0db45758b4b06660cd41138bed127e17a42cb818b004e2b825a5c2990db631f46b28e4f06ee1b940a58521026e3962575c299188a0c5c18c8c4f167208a46068c1b05062f522e2ce6f001a004c02a81ad012a006414c83e3005e063c2ca85c505360c4c18a83231696037c08d8e1f15d5311e5cc8c4b18de00bc623809515da017c03685650b2a257a623cc471cdd0b2e1db82cb173139be14b8a8b09022492356c451089e1b5404886ac9cdb0ddc37b4e6b8d7a265437745719cb615c43484e698cee34ac3374e67852e0a6407180e51ccb1adc633c9950dd10ea62a283a8987b0a5c14c8c67187a0c5462f4e639cc61bec2a486fe9cc7150c2a286f89cc31c0436b87030cfe172c3774e5f8532036c19a46c98e021b2436b86f70e0619fc35e844f0a8604141ce807909d205c470545718ae21bf265ec681132a1a222b8c3830ded012e65e804b0ae1397622789fc8c8319040e74e5b9cb60e241c786f09cb71a341c0868a9cb339641c8838f0dbd3966343838b0d192a5654a86869caf036c19c4e55842608b2729c4bb066539461b68a9698fb0a644d5409188d20a5c04882de988f004c0068052863f0a6462e8c47063e2cea62ec297053231f415b8c5d063a2d1263ecc7d063a2d5a63bcc7718960c6c6424a958cd6004c006865500a601245188a9515020c745194a9586320c545164a31853228c454a832314f9393e0868d649c9b0a5c725cc5108372a0415d8c3a82cf1a1c34c86df02ce19cc0b882ed0cb9059e34c86df02ce03fc08686db073204d406082e10ce60bb436588f90cba01e4024841a9c8b0a5c224844f05be1b2a34cc69902ce043436d810b0d821114372817b04ea26fa4dcc29700ee01e472248f9852e0a6407180e51c8d186e048861a82cf359436d8c91026a04cc060816702fa05fc339865d0dbe392c36089b90dca0e0434c88f904aa1b8a47cc297053223e436c835b0a521fcc19f82010d5126e636f86731c92337427886b3044e092c286854f13721b82314c3df0c51392e099817f0dbe059c6b286db1c9639344df86e49c9b111434c4e4b84ea1a6422286e49c8f1acc4ca86d89c8b1b2c30d86a89c872c9c596836d1651208e65b88229c7f081c3914e3785c628fa4ddc27513752ece5d98b9a9c630fa46ff4e2f85ca28fa714cb771bb63002712ca3f05ca015a70dc499061d38661a383388b9f152420085ce883b107420f85369b0f08246c34e13888610c41ea4e0d909209d44394e0383a607a26ffcccf07aa108464c4de39bc61e426fec86910ae1e4440c87d291bb10742108d12904720cc3e28c9710711ff641187fd04f22372411c27310451cb639682010fdd378e103871a9b0f1c1c10687908ee3361c10482070ee135e66bc88b88eb708240fd82070eb5328e36e822a95fb328c6d64abd957a048c57e4de1837a06bc5cd418981ca06246cc4ddf9c06012c02487829bb30f142044d1984e634626eac24b04062f822c2c3890b0935461258d509b1f0824106873c9a970c844bd4be585da014a14ac2951b7d2ede1d18d4a8fc70c1469547c39a9208823c3c20d1949187e104879284bf2e8c5db825f177117ae13087c28b6f0f8c4bd44dd8a8616d42db862f0c3e2f9426e43299a1e0ca42f586048d2b05dc10680790f0e1f8a27ac4f50d2927c610284510a9227c46c74d618942265231fc0f902e618fa6a3ce3f02c93196294835a96cb0f8c1ee8c008ac30f6c5b2406b804e06442b0806a98b709443e14c3998b630e2554c3c907861022508cd530259276604c806c9327351c554812515850d8619c83608ac727644c940cd8ac603324ecc9d91bb60e7c1898369142118a618d897b0c5212ba62dcc650636316a69bc38f02de00da4dccd8f1976366a088c115022125564e089b906462552663c5051a6e21ea64dcd3705110136126804c88f30e446b084788223044400d4c8d849e326a279c3f106b5131e27984f707a9116e004845a87df0fbc26383d48b1316244c04bab92e60f2c6ea4ba78642283a20cc1230baa) (ReplayFast.packedGroup 6 0x197437086b3077f150c283435580260034029865700f205c4024831f0d72038c1278587133d0c7e14b82990802162c5418315152d0be61cc80550cf61a242a1844f0a3e100469342f181fe0bb417882e100aa00dc342865b138a0bac1b286710da60cf42a18401191a0b6a178c23701fe015401b8013052e0bc4365838705d61b4c49284010b1631446b68c5c85e30b8407f42d584aa05cc6cd420f80aa00dc14b8299041d08de02a82370de6150c01b86db01fe0a5c14c82ed05c2198449286cf080230f414f86e7132a1ad46468676859708345f0423785d603fa107c4c10986391a09fc29705321304261857081ff00dc1b482ca80ab0b2c02a8075806e0da202ac2eb006e1b8c1e983c7124a015425e870300ea1bd4727868f0722006400682970d26037c18f407580aa1c0c1e983c7006e12f449286e300260a5c14c83850cfa1a4c18f82ed1ada3844333405585c21b5463e89250dfe1ab4009800d052e0a64176805500a61aec4ca813e80ab19f4009800d052e0bb43338053009201545408a8d056e2a8202ac2ed0cce05c403c80e318fa1bd41cc80370dc60e1c34784130d8e0414229855706da15e46998a30806f01543528445006d015602a8439006d015614b829901fe265402a8075114e0a5c14c89950a8a2314303862f041e129419c80c1046e19b434d867a846f05ec14b8299132a15146e780e101c60d6c63784bf0edd083e26c84db098631ba0c4c1751b9d03fe02a803705320d9c729405585d60f441e68055006e0f1c1e9855101fe19d437584010312004c0068be4831300dc2a880ff124a31f4176865f046e012454940ff852e0a641ae8355026d01d602a8037052e0a642e586e9132a1adc33c824f00ea398c37c8a130d1a14cc33c8169052e0a644ca86b701c600dc07b80c109760ce203ac3d3078e0f441e6843b0989015619e80370976083c19e80550b6200da02aca89006e31f414c80e509760154345816900ea15e419c80c104aa03da03ac5ed006e015425d833d041e31f471982e10d9d015601b84bb01ca2a24260839b052e1a0431980550caa151c12a8e1701f606242bc857b0b420bc42a889590a1a1384278861301fe155c03a82d505be1afc139868481ff040c07f42f18d1a198c08186b10aad01563198681006e095407284c1073613fc189828d0a8e05cc07d8e350312327c2bc857b07b20fac2f68d9f05f212bc30c8401056e01541df864f05e2194202ac013001a139c309841514f62fec0e180548c672c242bc857d0c6617b46cc84c10a8e09544db4b09806e12ec072829904aa241406083388d0300dc25d833d074e083e1b38299066503fe07f81050d063374724820f12661a02544c03714270a6425d8e568df705f466c45b198fa004c00682ed05d6014c492813f0b611bb615b8b088cab05a40b8865480fb0a5c14c84c100f91b3614c86111b62138c62046ab81ca2412344c3d3078e0f441e68297053213042618675132a19b226bc38f19dd11b6109822a818f082c6a6407b8b96303420084d6806f00dc06386fb00f61a3423686f901b61bf429d82991cbe0ce425285698df6172c33c8e67052e0a64177866306ce05c402489951c6a093c35b446d88da15a22e5c297053213042618e648ad300dc063807b0d1a036c37c8c0d0dfa1bec29d82970532100472f8e4f06720d9c37884a5132a0e6427184d709861ada063c2ed00f6004c00680531cde0d742b48c7f0cd6195434480c705c21a122d8c2e10ce115a603d8c7f0d1d026e2b4809a8a0f1004646413f852e0a6409f8237053e141c2d886ab009219942e586668d570a5c14c867d0cf6172e200858b06da317a2d8c29705322a341b68a888a0f198437986770b961bd211bc3d3078e0f441e68297053219d4376865f0dd61b9c02484011ca2162a09fc3d3078e0f441e6813f053e19d4376865f0dd601242008a92827f0a5c62c40c7809205c412a823681870bac380407b806e01ec37e82ed0cd20bac17082cb06ba398203dc0370a0e19e437d8a130cc601ec35582e50da201fc22b86cc80f7284c331853b02d2399c327828d052e0a6404886d104f20954464839d0b6a16e42d8857b0b0616bc48280c3018e0bbc37c8c0d0d9a04fc03d855f17da1bc469583770d8635942948db102aa0d6c26086e897db0e2430089a30255284e733827904aa012470b48c984aa388a366c53b02d2399c14b82990d9a1bc46b2837701fe055429484e106b6232437446cd8a7605a4733829705320e6427181030292382c30a86b70982319a358c07900ee2fb2283c2cb06ba0bb417082eb02da09e428386b10f0e1bfc33d82710dd51ac6329866704e2197a283c6710d9a09c436a4129853239a201bc12918f2321c01b8507071e14fc0b78d0f0c0a160414c8c9704aa1bd469586c714260ce2283c38f0a7e05bc68786050c4e138c13c850685b70a5c14c86b1132a1b32094cc79190e0e3c29f816f1a1e18142c08037025219dc27181030aee09e429f816f197a0b6a094c2991a5619bc19c8277020203040944cbd871e14fc0b78d0f0c0a189c0908506990f00dc14c8c871cae19aa643c0370532321c72b868e990f321c2bd86071c0d321e01b82970532321c4ca82551cae0e9c34480e51b12011c1b38e6e990f229c0ba82990672030406d80f701c61a025a0cb370572)) (q (ReplayFast.packedGroup 6 0x341ea43bd82b22622164c17705910ea618a864686ff114423b429580460a521aac20d0c910d0e2a688c4863f009c2fc42fb87be352a17cc3e30ac10bde0bb8d9a811b003404642f1804e1eb216dc5470d350b66227847085af15046f942d1892a0ef2039c54700e50b26100828a858705cc128817a856b05dc3c34299853e176c2f682d90a36371a00cc0191b4d0a5e26180e30af6168c31780f7126613640608d9c851b0fcc0e38ce484bb0d1c6ae423788fa120c6df420f87c60f6c5b44205932633ea0f8c75b0e6105ee2a58cb88293361c6f1413f827e29c415d8c1e827f0ae415b8a78827b0aec5fc41298a9a2a9207fca69056e29ba077c2b9057a3022055c1c70819024624088d080f70b7c179407588a207c202acd2d19a900de15e8bae803303bc164400d801a03fa009c44f1b29003603d80370032004c00680550ce619bc094841305da0bac06f866b124a0e1c0298c5d1c99015617682eb0292004c006805301220a5c14c899500ea31f402a8037003224941e6813d0826037c05580c9027e1bcc3328387009228ca09fc2970802162c18a8b3c827b01ec02a86c5027a1962048c07b00aa00dc009800d05da0bac49280530122104c36086c50cb219bc09ec049063d02460a48013001a0bb402982eb124a0a5c14c899500f6015401b801901be02ac0488673025219ec1c3858a8157006400680df152902461e68297053228c40648b4080eb024403a86fd00aa0a5c14c814905d6265433f82ed0e021af41df866880eb05ec03d82050722097409e813f05d601d403d8055052e0a643798149089e265409480ab0d690816102813e827b015403a839d0a76138c1e983c7006e12f40bd84ab027e0e142818639041e31cc16886110986321409e8236827f05ec02a84ab0a76024403a839d07a60f1c01b84bd00f60a5c14c86c30b9634ac37883850a0631a431c86cd05a204fa12ec2991a56393c341423780aa0a64175892518de31d2107c29718d108160bd805509560f4c1e38037097a0a5c102413d852e0a644ca813c840b0bac4928692827b00dc1b24091874e03fa03ac17b00aa081403a84ab0dae024437e4075827a08140bd83d3078e00dc25e82e300ea249455d8c4e8123024402a86af05ca0b8c3348701080227c209ec20502f601ec02a82990dae1afc3688d2b07160ea436786070c0617c431785f5041e0b6c26082f7068604f4322420f898609342ef420582f60f4c1e38037097a01ec02a829905d60b8436989250dae1afc20084ab1a5631d4367417b80f6015401b8299041e1b043728d2b0a761b6c1cc84e302f61b2c04882e505c61aa432e86e1040a114420085e682f7015401b86e50a760a6403d86c11a561b6c271817b006e0a6403d86c11a561b6c1cc820f00aa0bac17686e10cba113c200820d0bcd05ee01b86df02f61a64343417b806e0a6403d86c11a561b6c1cc80550dca14ec36f83810752180c271820f0c2218142c085f507a60f1c25e8601006e0a6403d86c11a561b6c16183810c9a0154146829708aa0b4461d8c690952129c2c685770b7e32a20b3c4c302f504fe14c8c4318da0c6c63940c38986093426c407d8a52143203dc07b006e0a5c14c814905d62654176807d079a19ca03ec07b01860bb414b829902922654727805500fa139413a88d5027e05dc0b98652827f12ac29d8287198e16d41c2862f027e177a061c05500fa14ec06180370d0e311c13a866b04aa05cc6d785de80f701ec061805500fa1a3401b81050d0d01ee03e80371c9e059c36f86f1070a01ea0b3c0c3006e059c02a810500f905ee1278d28820b13940bd89ba80f701f402a84ab0a7613941e983c7006e08dc25e82970532172c3788399020a0ad41b9807b0df20b8c368825d05a215a461c425d8a761394308825c80f712ac29d807a856b14ec2fa825d8c7237ca03ec0c3046e015401b829705321b94348807d132a1bbc0a486fd0bde393c37b414985da0bc2080c17b0a8a0ad203ec055046e030c34881490d7a040437e8e4f0dee01f412e82eb05da1b24334407d873201f404882e70d5e1c0416b85430c2e15fc33f82e905f6093c6b98668820308dc06186910292015403e80370dca0e5c2a282f90dee0dfc1d486030c220d5436b809102010d562278701087a1a9a17cc2370186393c34842d788ae114436b82e70e01040608086ae82930a6427084e913361bda061c2370292030c37e80370dca32fc33f410188ae114436b82e30e01030e02a823702920b5c080854301850b5e14c84e109d239b2080c2370292040417086d6820308dc0a480c3046e052408082ed0cd104061ce8055046e052403e844f020205ac03c863d05f619fa0a4c11b00aa00dc14b829909ca14ec0a48e5907120e4417682eb0db6083c32e86e11aca0ddc170815502ae14a436589b91c8a0d6c1ce861505ae1b620a4c2f9006e19cc17c820f04ee015429d84e5020200dc0b488f902921aa41aa86cb07a20b9403b865c87a318ac17086de86ab0e744964149806e23e40b4805501221b2c12a896711920e7436f85b902920bb45c942f984ee015408d83d3078e00dc11b84bd0032003414c84ab01be2cc211bcc7d01fe0bb411b82f1806e004c00683650bd108de07f823709d20bc41758925020a0e6402a82970532265417c83cd088a0d521e6c055006e) (q (ReplayFast.packedGroup 6 0x313c1928b388d771af435d44df89be2a72361c3190cae3122360c85904aa1e3235fcd7f1be91af612887c08d7721ac12a878e8d7314ec66346af97fe301c15c8a6c84df1abc60341db83b609ba05dc0bb02c91ade0f48df504ca08aa254c4a913c90ea635b83a88d0b33941e58c4d13d600c434246b784f209cc42543a98f921f5a136c4550d6904660578118843f2a5c1d48a8283b7076c10f826c8ccb199411840eb80a20f3407580bd06b51ad603281e68d671f3413c885e8ad31ec432a8cf50afd10ce05e856887ab10cc2a783d507a22eda358c79f04aa22d2357c2b718291ab605180a102c9198e2a780230cc5132e26584ac8d531e7c3d28c970ee91a9e5bc8ddb18351a960df81b314851a861b383690d370cb44ca46998fd209e445e469384e62252348c12911691a3e094879e8d1b341445b468b81a2035c00d41c18a8e150445e41b9837207045be81b514f107060db81c1147906e65fa8b6d03722992344c25304a21e8a281c0230a0503a642d87ca80cf055403380e88d0f0fa425e468584b6088411540df815e037a341c38d07161f5a0ddc1bb14751a0607882f5078d19fe2a284bc8cfb00b45534337815e02f419b467b9796294c15e8bc48cf3139c3c046638336198a33bcacd158a0adc563467596d22d8c15b8b60893f127c116467384320f32331c42708660f44331467196221bb4585466f86720da2040c08113c919b61be82448cd7038c6e68d928ca31514328451780ca0792238c51708e116f62de838f07022052334c0d50035199e20e84468ccb371419c4161995e35720a8c15102c2029229bc5030a6d0136261804c879336f40a78df1079214da331c37d0959197632e8a23057a2892330c0490e71197e176855483530a04256837d07f606a22f8c3e30be1197656e8ae50576288232dc18304b6196611e81648caf0c8c2bf46558afe0c9c3d844cb976e132c1e3465386d22a2a079c3b306ba03ca328c4990671193e5598a1f057a2aba326c64d06460c94601464d97fe0c9c60b464986422c72323c647167a28d415c8b468c8f191c15e82b7145d191e51682bb16650df626684c9078d0446088837c8c8b2dbc5bb82b716e118f65218b9b057a2e122b1c421078d03ce0b283650ac603cc05e83388c7332bc1b3463584723422049c063012518ce460824b0f5518461b38e1906d1033e66280ce806f291c30880371491184615b82b9149904fe09f861118311196577846515c104b60ab814f094e04b2315c0230a0e090c30cc41d078d185e2a285070461184e1f28d7a815712040554611984e0af453945ed8866153c11b85090bd9181625b8232843f087c1e346018a1615122fcc2e3055908ee11d8ddc8beb28f415e8b7c8be30c8c48d45ef995635da2f6c503078d17ae10c801a8bd302cc00d45e780ce006a2efcdcb0315098613087af0bd5176e28d858e877b009c4d1437586ea0ef22e5c26703c916c62d88056898b13141be45b185de10422b9c0a9024600941808573019d033601280cd1345044e089810f0035007600e89d88b17381c65d83b48b0f0c141bb458183ba044c69d8c988083010401e81648aff15fc2c08b4f06422cda2c0c315062e2cfa2bfc6a116b115de25b84da8ae301940b2448583ee1cfa23fc4bd02a61244249847f090a12b20a9cd030979010e0a9804287eb054c1fa403582a600d211bc153046d10760a9841c8ad3054c70d456382a6351a2b0c1530f85155e0a98d8a8933054c24c454582a636fa29bc15315cd14ce0a9895284fb054c13e450782a6352205ec1530179140e0a98ce0815f054c05744ad82a614da0b2c15302c906ee1238907037627ba206c15300860ac21d1c1530a12142c2168ce1078d0e866e0898c873f0f2c1e2840c82a7054c2b14341802a0792180c5c90bc60c02152c2ef00ad054e152834102a60c4c6ed89d286c70e043e742d387c2338a152c39f07460d9c4c741638b2e2d2a0afc401080a1f520adc3db005a0a6a0a9cce905a6058c0af815302b60a94283825513610a961528503073e0e8425642d385a60e7c1d1822906c6274c4b7859f131d004600380108a0f0a9428187ba854b0a94169c2d30a8a14cc4f38557064a141a2abc977064627822a2c317062a2782299ca0d0642273a169c5030a660b4c22287df0a0614cc1698445074215141c1889e8a8b140c29982d3073e111445045338a060e7c1d08533136a2022299c39f07420e3c1c488f08a3717246e9450792ee0c844ae450382a6056c09944ed84063292187c30f092a13ac286407982e201e2274c53f1a61139e13c82750ef110a62148435078d13861f284468087010c48a412f8a92346a01ac035025d0a66170884c811f023c00d424d849a21ea08cc4c504ce046204dc54700e60934261863480f301e407280490532026a1fcc35d026e05346ba40ab87e602aa1fac3f507f100360068dfe89b7003471844c7801a384a217c00d085d131600684c687df00341f74111801a044225fc00d142112be0068d528953003449144a7801a26ca215c00d085511de00687bc88af003446d4455801a21fa229c00d1aa908d60068234887700346af4081801a020220ac00d13b50fae0068cce806b003401a43d5801a34021e9c00d19cd0f4600684ec81d3003407440eb801a03aa1e6c00d1925006e006801a878f) (ReplayFast.packedGroup 6 0x1594038806f00be1eba14acd5717d104660f48119052a07c406988d0852b0964069875911a106a620086d082330a542228555035211142aa81d50502110c21087bb05e611a46ae83fd1986132c08c84c70926196a0d4c1d303aa0a041b48195032e12140d4429583a60a0422287450f760bcc23483fd098e155414a849907421a6a3e8c35d1acd1d663ac854d0fa1155e284850b0aad02d605a833a8fa31d643ae87a90b4e1d4a3e5c123024e2cba341c68301d11f260fb843a8de31bc448747ab90e621ac1c787d48ccb199428887aa8f8f04cc66886b48f87060466c47b183ee1ec23e0cbd317b60c5c5eb4319863235aa040cc8b0102285a3dec8cb04e61fd23ddc61b05e5196e1188ba10cd106a63348617098d046614085550cfe075402283fd03ea32543d881a9161a060c08c865a8f631ec409a47b390da21cc2c5879486c70ea43e887d70a220d8a3d8c0d101ae10ea3d7c099152102ee01181f5032a075405d47818a12142c25a878081a7034c5de47ad9aba329c6ee44c5861a0c2c1e584c484171ff41d48d8f04161c9a367c64b147d128e1908b2281b310bc1e884a281a709646ee408181a60364040408d811a326234dc7ff0d9e1ff20d2cbbd0346069401e82de88d711ac256408f8116023a2facbbd0d362c32169c02107c206446dc82d28ac3376c2fa40b7816e15823d5c9d504611e3647a8be08f0f0b8451f47818a0610ba235c50308d51dfe299840a8ef30f44286473f90161ca415a88008e7b048457845fd85f20f841ee8c54834f17f40d347318e7a1cc439f406b8cba12742e5803700ba0f84035464f824a049c327476f94ee307415e8c328eb732c443843a1874231da39fcdc317151cf65cf8b95170d1b9e54c8a7d062e2a121d0c3a106421b9a1d0c3a1189d03a60748854861f33e41874733821a0de2201c4030da11cc61908315172d14c6294852f0a62132a373c31718891b7e129877e8b972a3c6168c3f05763152212c0650b950d0621282650682158227dc3910fa1128613c8cee881b371427d84a08087010c0b2840d0116006a2b8c04302ca018c00d413d80c615c207fc34d0dbd03be09e80ef01fd1b8e37386e28e43151c45f446388c61e92383c129116d1c0e39e82750e651bae13286ea8e0304a4419449f893e19e237fca7f01322b82326c72104f21cf2324c64d162e1924590411d8e121d3c08e874a8dfb04a43a5413d980204f4533406782ba019a37cc74f04aa1c2237bce010f391bd6196832b04651bce0b587188de30e244814363871e0d8a377ce3715151b9e12882530e3919e61168ded04650806100883c89cf139c33c82730f651b6e37386da8ddb101445c46e78dce1042375c42509f91ba61f882de8db7076c5358b6b0db51b9e17781db1bbe29aa1bac37502c91b9629983c68dc71c1c12a873a8dc3036c19d46df895a0fd4268466981ba19a236dcddf106e0bbc287841118211b6622889fc8daf02146f8428b98a60a2c2a3890a84cf0f3c13346d598a2376c5ce46cf88022eca361cd9110d509fe13f827904e6235a360c279100d1afe228844f0fd915fe2bf8ae3024a2aba2bfc12702422cea05dc01b016f02dc05d45698ad215fc19286c28d770fa420e8509088d0dd61ba84328c3f1b4470343a59c1e0e9430f4685802e344c6db402b805e00aa1d2ce0f074a0c8c64445e7895e179a33ecaed02422d420fdc1fb04121f1a0ebc1d70d7d17ae690825318b515de014867c8057009c0158aae88df00ec4fb43a1862a31ea152c78904ea1e52146c0bf1b8a076400d427f8ff209d44074267878a111a0afc15f1042101c3e942639bc2356a11fc7d310e221a43208846847b1f54435887304c621220fcc1271781016e11f805b03f207a46d981d30d0907e602d844504ce016c0f482a50aed016e11e8057054a09fc12486bb00b636dc6da803919ca0f2c1d1822d046602cc67f803107a5016e5608b5d004e266404a8039051a07e46728bc3079611bc1d083a30062016c11685eb09611aee1528d6319c909fe360823d113609fc01c83a30d751b061528d63047a015c01c8d1f11ba111c1f486bb99ae08ca0fdc7c703f61fba30fcc55064a314203ec52300f915de01c8cd7161a15541b383690aee2ef447b45fd999a140a237c135040a1f9c3f484030f89099e152841104cd11b608a84fc83f336d401c8db3010a07e2133c23d08da0924133446d847a099c02b82a50bfa37840ed89eb088a00c423681350752187c176846e8c3f0c4c353446f903e1aec3608dfd19e211bc6ca815f1032187a35fc19f078d17f67178bdc84cf3894602423d847a08fe1768056847b08fc15286cf088a155402b83e904b607a4210837d045209fc11e85fd0aee12b435f82670d5915de1f4827f0bfa15dc33f423f84b609fc15286cf047e1b4e25a83a2847f0fa412d827f0aaa111c11f841c8d9f096c586803113d515b60c3856d1ba516462c8807100be2e922dec3a70b790e8e21f83a28097082c025463582e61b3a1e4c1f50791161e17786348187151c0614457899e115a2c0c4f70b0d045608a8378811302242c0447982d211e2368c5431b2d1b3e2288dd48d9b083464046cb86563722364c20702511b1e41782070e8d15de58681f5033e15da362c21704551a26657819f0d2d076e3448cb6821f043c0ed46bd9896))))) (q (q (q (ReplayFast.packedGroup 6 0xda4189832d010d006e046803705e61e14123825906d20d9c06d80d501ba060c047801b11560b7c15582a9069e19a403280428037060c1b382f30036207c02086a88037388400d861a80830a2c3a24037811a1e14111803709fe01046b48ddf14ba298451c8a4f14aa0c841694041806e0104046878504b20ec4286843f07a2106c0cb80639c42234201bc041076602343c28267006e35a46ef8a5d14c228e45e78a54806f06b412c841b006e046c06d80d70c621d4c676819500d500de17c88d11af238840f58037027e197424e85cb0c3a387404c8401144d01061d883b30f0a10846c080410a1a13c428b81e5001e116c031865901e501063c28421011a358c13382e10081021e2878ddf0daa2a4c522821f14c501061d98d81008235a446882b11aba0d740084041876636041d8824704b2108c1e48a3f010e0d74020408786ca021c1ba822f0e4d023621c808c89330304123825906d20d9c20d80db065a0d6c40f80e111a204745a987970cd601246be8884811b0bac23e8785093219941b4836701aa037404685f504b51996123825906d2106c06d842489330bac1b4836701b6035406e849904b6187c0c1801a89330bac1b480dd01aa036c1b38785048e09640c1801b084b1a6409f401b80360d3c24c404189a212b421283b3008203ca117c65d0cca2342035c65d11a201ac1178665813219922d3c829106e1e0c2d388328ca7071404d45158d3e223c72e87b081370b9437582ef00de28fc17686a31916091c12c8da90ca6026c545807d0a291fd63ab84010d211fbe45184011149026e34c809a8d7f0814094881b0d7e05ea375c1c50dd519f63f78ab10cf91fbe5958ad9024630ba3f6ce3b11651bae3f682ed05ca0be412c81ad012a28fc375865d093a344432347ed85de01ba14bc2ef0e8a1a3c0b9828b8d22151c2d382970b6a0a2a3ebc883040622ea34cc6a90d321a3471e8d8d0fb51bae123809b85de36ac04d45078a0e1bac25647c985de3902361c2030fb209cc43b43f587ea0aca353c6a70d851a1617786848f87358465747bd995a1f9a1c8c391071a0e2c3f5446188c2228a00dc04500350e4645b83910fc91ec63ee82731119026e44288b5013622cc20088b48f5f14c41ad475f9bea086411546ed83b2088235dc21d055d143e4f4850f0dd91a9629485210d75137e3af86a509bd13de69581e509ee0dda26ec40109b91d6e3ad827902bd1a9e20384050d4d1b0e09486c286fb0df4203875b0f5e057a3aec8b10eb90e3e41c838f10651ebe1c4838f10c11bce0b486f2841f083c5b083dd17b11e360c98e208c2f2a7c1908a9a883f185c2688618820b1d0c3a58751020a1d3a043c7470e461d043a8874f010e1c2207fc41f01fe107233fc3e90cfd0a461478291186d11ae20e846a8d070e5c1cd839d11c913ee34184fb10d91e1621e806e8dff140c0d5410f802a043c0f346578dfe2f520fac1f517c514b6296867883eb2a6c04c8aec812707d40494655994608ca2f3c135191e03442f345ed884e17b22c6c5510a1911fe32b86548793055c1e44297849e0a5a226c3e708fd112e225844d0b191d7645b88ad07121f92378c05f0bbd178628884ef0bc212c2185c30b078a0c321bec6f1103a20941c0881680cf0df40334759848a049c0928aaa8bbf009c2ef4757825222ca3aacd6304ce00323a9c4af02651bc6378838f07062422122cb1517e6048c567406780ce091210ec421043a34e23a2c12911091c9e5f588a3112e113c3c64341868212b2373c74b041a22ca368c55119f11a9e094890a8a63148c298469b8f0a095441e467b984206ea332c6e7154513162e482c688ef0df423b4089844202240d541a5992a186c0d2430b86160434262465b94c2297418b8a588c5b06543e4461f865a237a2fec3b10aa9128e19284a28b4b309461982b71839002e0058e2a85f317f417c8b8b07b22e222bec27f0d4d0dd61a5834906e915c660e85c516f5139e5b385c517ad01be03784d98386016a24cc0650ae101be188806e80e30fc46fb406f80de2344717807080df01bc188c3e5062112162ca81270aca0ef4069441b8d9e3772069cc4318e20adc62b406f888a106c038806f04b612a40fd80d3177a04fc32e81210c8e08a417683670bea0da2069cbbd151501be222841b090a06b4038809501a604fc32e82ed093a0da40108313031616542b28ddb00de0ef40938c42890b111420d80d31515106e03886fb048e322c3e18485083638bc09f44859a4a074c69d441b8ffe1ff427387fb0802187a18cc3210b890c460e28c2085772a1c54982b714f50a1619980b5062103f61ae866480e301c420881c500e303f403881f101f72ef4468407181fa01c4123825901a604fc46887530eba1ea407184c31b262a2c2d285a10be615f4316854700b21364142890501f60aec15e8d9908361d5c192835d0ea903f603880fd02fe0c6452d8133174212ba18cc1950f6207a207ec07105c203f422281e903a60c6451f813e8633082c08cca3f11a103f6038824704b2111408c88d10cf61d9c6ae8a3f03e60b7412e835d1a460a5413f831901f9046617081e9147e074c09f87fd0ffe139c6b887bd041a1c9a07ec7fd0ffe09fc2738543080235c43de87270956012407e4071823204d408d8c7f04520da43b384650c7a00842fe81910b2a) (ReplayFast.packedGroup 6 0x2c4c0d881b3146e2d6c0e4c5b1039208ca188c2ef00c50c3e55e8b9c838f04d40e342f98c5632ba17bc2f70f0a2dd217bcddb0f0a2ffa009c81f10861ec444780130d3d0ba62de890c85ab0fb4374840885a709543ea427f84fe04fa164c24901dd0b061e183cf18fe12f215fc0230d590aee1f480a70aad0aae1f28d6308110aa632981ca816b02d41998697118d0a86361869e8227044c66942979ab21832145cab515a22b5c18c8ad4850b0fcc10c4265975238bc5d682b9056e292c0a78bb084af0fc46ec8972847700c449542058246007a0fec123004d064626583f48043358c6b4840b00b60bb4172809504ce28fc342856307ae36dc04289e5003e197424e8021032216542b283bd01a60aec0d8838e82b310846b7413380b62942084c8d31c0d041e724825a805f04d4222802e80cf28fc4ca402f9a8627141d98133020e00bc2a889c5065a258c187402f938a350c20983b302660424258843f085a056401782ed05c20bac2a880d701b6018c0fe8731044e081403380170d3a2d720fec8a3113e1d1c44b879d03fa01241aa82b70d2907f65c38b8106da2e0a013c0271bae15d2017c9c5076600bc0ac8132805f350c4e28551005e0cc44b1842d087e3244102852f03fa0d6c1b2402f91560bb417584131a8627141d98551085a00bc0994219835a016c0dd402f8236055c28b8c991c42086418984330f8200bc11d81ad169616542b2859115960c54564423b80b6377c32d4219843206b402d8ddf169908662e28ac50de22f42102c3310a12132c1b241fd896a318a0c1c03500c6060a0e3c205003d062634e80ee830700d41f283e9020200e40bdcd6d0465047633c822d043209941e9405383fa389430d403587ca014c08082ed087e014c01a83e907ca194c08e40898d3a3012029c05b009e014405080a3006a10d41f483c507860f0426c8a75038e08b46f783370112064c1098241048617dc21f84fd05ca0bb42aa846a806b00d401bc17d0266322c229805a806b018c1f2810100b60fa41e2803702fe342c29185210a4e0b8468e8cb3001632ac01a815506b20a1466d855d07421bda01bc04707d20f9421a82f30aba1be4358869d0dc215346d286070b9a00dc14e803b057e014c0c987ef01ae388450240378c3600da080c1cb0db5033e09a867d003d029e2a783e70a12109c23d86010dc9020e106809c80ab083426e82f6803f1dd40bd87e5003e1fac29f823b00aa1fa2039c0e309d101560bd87e505de1c8c024809d0306006404181930fb1007e0bd87e5003e1f1402a82ef05421c8a02ac7e70fd205ec3f28175003e1f1471382570805007e3f4828b02f61f942a68101062613fc1a181290c0e168c31780550fb6038c0398d85018624cc0c4801f07b2122c05380ce80ab01540c986630f7904060bd87e5052e1c8c1a1860f0b760a843e281010fce0b543f442a184a21b22080c7e9052e05ec3f287df0686183c2dd86070c5e1534391805504aa040416487e10fb20a040cb83d4852f05ec3f282ef0fce152411dc8270c1e16ec3f487e702f61f94200823b07690a2e12a87e882f705ec3f4423b8fce150c11d417b82f60bac3f38543080208ee3de82090f8a064c02c87da82f705ec11d809d0e4508ee17787e7089e08ea0bdc09d0e460bbc3f3840102f502760b880490a8e095468a809c80ab112400b828b0fce0bbc22e845f0e461f743ec8775009205c402a863a85171fa4200801708921dd40bdc17304aa05ea11dc2e90fb908be1178549058108be434854310d5087e015857683cb080c4e1837e838f08cc11680b30799054e55483e51bee0fbc279414f838e016a09bc69d05de0a5c3f68d2f0f9103fe1f3815281fb303c609850117e103a627d80e881e7015c36d4087862a2612035c30507f204dc29482a080c7008c03184810621018e6d0801a806f38845ee401b8f0a006c1f48229048e00dc031806b04b20da45f38367065612dc09a808705c628fc212408785e61554684844701fe053a035c063003600dc5f3801b0f0a00dc03183e900d608dc25e82e306ce096c51f88f680d7089448f83130656021a031c01b0da6006c3c2803707d21bbc17982af00d500de3c2801b045200dc03182590da60ec417583e9123e34246b1835d083d018e3c282eb043d00de3c2801b006e096436982eb07d20abc20d8a8a806f0bac3c280f28037006c3c2803700c6120c23e80fd051609641b38369048e08c40f2843918fe10920a7c61b05be055c0a7815d18ca14da0f2c23b0d9e0d341a040fd85d6018e01b8785003603f403182f281fb00dc3c2801b0516096417080fd147e08bc0f28bea8517006c52b422f826a2c3c10287f10e521dec390880c80c7184430d8062843f35a404641e58b96191c19383251c9500de3c2803683071dd43f287db0fd201246c240378dde00da08ec4df1045020e71f87c4806f006c19d876717d61af41d282bd0c2d006e3c2801b006e047406082471bbe137c54e8a9f10661e0c41b872f09a6020a08ec01b0dde096401b801b0f0a091c0c1811d0cae119431e8ddb0132185a0c1c6910d1e1d143ab83bf0df903ce6b48766811b377c2878a5e80d7192c7108766806f006c01b40418aa210fc3bc403785c228fc545401b8f0a023401b801b05e60104325866500fa126200dc01b011a00dc3c280418446)) (q (ReplayFast.packedGroup 6 0x25c02585c515e9014e593805f160e17642b38597003a28ac02981ad16962bd206ccb2716460b3c5968b0700de2c5457a805f07c606bc0138b4b0b8a163c1c384c4819b008c5918b2d160e02540078b01155a04d459380291bca157c2b385990b92171c0c38dd305f60dac72181b3092a0e8c10182e8817b2c8c57a81b30946171205dc38909c6040c0b685b90b0616bc5c8812b06e60dc405480cc8173074c1348157052d02d61ee857481672c8c5968b29062a1712052c0a5024a048c56d40a58e7a30ca049c80504ea1fda044cab316ae1f2c00f4085888a1782010c38b004101ae1ae806a810305bc379403d807a024a03ec2930521003e177800e80cb093c335403585de003c0f4402182ea34fa009c0630201003e176801300b6013c0288021006a0abc040842101463604032800f00fa07840c98197023a02d453a407d80b601f40a784550a6a13d41e383fd0111019626c8013806a02140328da9002502160408021055e021432984210dae0292009c021055e0204042865308421b5c0598013014b12c4083814b0149004e0408021055e0214329806505ca041c00940b3801e020401080b3010a194c2878c3081670204042865308210216010800f0db60abc21086d7014a053423b80851a72087410d83c707e637740c440858842008400786db0dae02940a6847702fa052c0cb856309ea0b94009869d17e100d6010800f0069008600784210886008435182e5010a28fc23b8c21151502160108785191636a417286a3088a003c040822d010a02cc0e9821b098e0a140c0824901f902ce11686791b8a0f2c1cf849b06ae0ccc1d082ad04fd02160108785010208b46458da908861114007842105520fcc263869709ea0ccc1d0857c8043110c222808100b60144172806f08461554010805b033618ac1164021807208cc1168137016618b4296400f85da003c222800f010a043c0408095003e10fc1728d7b147e04fc32e849d0b96121418f400f884202040078085004201bc05c402189c20aa401040b981c2043c04081d3017202ec33c83cb081608641d4824902a102ee04082330172021407081d503a6043c0ce819f0cd2102c10c83a901d21dba042c05b01c213640c981ad009e043c0408369010a007c34e815302a219a417281dd0025021605c805a801f0384042828101021084007811900b6014402780a303ee065c0758441087602ec0e480bd01b103ae087800f0232016c40f80e109fe0214040842105ca28fc21f81c902660d9c075834b0a2a2f1c5618bc50c522f32099c421032e28fc006836906ce0c1c3d741198c2602be1728118801f043c007806f103e020407081d3015e02e409983a9050a102c10c4133978a2d7c5e78bcc817303840ea8081046608b405983cd03960f940cb8408815f18dc5e48bc117ae2d9c3fd87fd12be0a3c0c284750c46163c22581b7090e0ea40c98678801f0b9451f842109c2038404282810102003c0ee88d100b6028c22a83cd02ca02e4057866e801f04cc12382670842138407080810962002400788d100b6064c08e41338842138446884d9177503ae05180850502077422a83cd01d61ab405c80af06c1038621080e10266358c0f1800f05ca0ac409e81590842138404081a2827b043c210813303c60204070823308b6003c6b182e505da04f20d1c2a91b6e234209ec2b10c3e06aa099c1d9082204f40ec806f021e02040994181908a1e544388635107d04ce72a824905da08640a88133051607ec1b4812706260bda0a8cbf317de2fdc18c8b6c827b03840ec842103ce003c02d86a302a204f40c085fd177a068c4d281a683b301bc040822d03b204dc111c6130395076621081e70d6a003c0ec86a303960f9423b852c83b308b415f82410a5904de0ec867281c3111407040ef9af6072a070c22301de10fc21081e31afe020469c821d09e2143429c82ed06ce0da4023845704360f1c1fe86f50f5e038409b422381de10840acc1e3038635fa0a9c759048a2b540908b1c81df020408784211be234e411e823f02b205340a984f1043a143429c80ef0446086415485a681df020408784211be208f411f8159029a054c1b3836903c6003c19c869d068e068c32980ee82a70d9c1b4881f07fe0f946fb841102a60b541f88653065a1a7435f87bd0eb21aba11fc18102b108f669c842103c6019472441c98a620d9a087c10f02fa10846c08085050205f44f281d500b60f340578d82821f05f421087c68103020402d8051009e07241f482af0386043c01184930ac6066c0cb823d07d2124c25e849306621adc11580150dd908f62958521084219fc249823d0cd20cbc0ec846c847b08f419a410f87d2072408785630cbe140a11ec28d0455043e01181c9021e0bb40fb85550a89043e24b83cb0102016c0e183e9039210841578051021e09b46d488c683930fa421081c9096a0f1a0e4c50b0a12140a040c61307d2020415785871b7a18041d14081888a02043c281cb19160bb46d4821901d21dbc1d484f50d0d02063c281cb039a020422282ed062608640e48511062608f43ad83130daa2ecc1b183310c9d08f62b8856106fa307a0e4c23f075208f42b08401183d05e60bc85ce83672cfc57f81b303922d6c15b8b49066e2d520e4c1c9146e06cc57f8b3f16aa0ae45a4833784ba11fc2e241b395fe) (q (ReplayFast.packedGroup 6 0x3d424a80930d0e000c07a849501260c340168011073a0e5c27783e90a161114216814b046a226207ac02d0126000c4d583770a4214ac0ac4093805a0044001851d07360e5c19783310a2226ac1bb83790e6614a40aa8d750d06204447f88d905ca0b8c13b87690d9a23f2016c011073a0e641cb88e9005a0b94171890100060e641cb876d12c60e6c47d8331194e233c3df83bf120500b600189630046024c4fc8a03044e00b2049c01106d100b64d38b8f0b3600b2008c2e10006004419880c1012601ac175816e8127000c0088331065e0e741cc839b0f6e238c653809304962332049c39d0732147409d82ed05d61d9416588ea80230bac17682e101820e741cc813b028a051c00887b711d61d9410680f480230bb41708003073a14443188011045235b40b187b10206111404941638156008c4de89a912fa24645c781b502c61762081c7b1088a1b02035c06b0a46040a0b7c39d027605140a3839b05c20bb44738763041a03d43da411987320e5c4fd896511e627d2080c99100a6261a055c023020227744ce800307ce27240d380ab1239040e29081028203008c4e48b8f0bb2165c2c440ad87d2142c216850902dd021e5c78ca11ba1008e0118940805b123c056830280472524016893100060fa404381010a12142c4a58315128e37a424a89730692250c0118119032104060438003005a24c41988101129a252c18a8947092a25cc15b8942810f021c0c6802d1262000c6f4834712860cc40808191856e25320c6c087005a24c40018de9068e250c198818d04760ae44884087800600b44988399128e06dc2df85e3127e089c49c402d80060e741cc808706262504016894512920cac4a382ff0bca156c2e985c3058a0edc14d40878006021c4a6812582ea0402043c08712860adc4a04087810e244415e8940810f25244a5839b072e2504191815b0b7e178c17f8947068e271c17088ee80c30e741cb8683060a2382029c05f073a0e6421b818a8007000c02981b312822e3c2ec8597063e2602001c1c90366014c1ce839907be000c02f81a3058e0c4c18d83210bb2165c0438a0700c227b44b9834707960acc185801080c30adc15c8a19125216c44c881ad1695000e0e481b300c20644029893100060c844a5400392960e741cc839b072e06dc2df85c30ab217242f185ff058e0b14244839300060eec4a384ff054e04944a141c98366014c4e883df174e068c4a441b7930a24d20d9c0610322014c4a289c912ca27ec1cc839705f60c842df85c30bc617fc244839513ea046c0d989e30572248411d81c8836706cc19082fb0b7e178c24489f509fe27e4092c973068e0f2c2fc826680c3014c1cc8397024a01844e4832703a101860298191024a01841ec81b703c201841ec8125036e07620c5c399072e2dfa092c399072e25041938ca91296170c2ff8395024a24f2030c1e303ba25044a2894d07ca1204654894b0b7e170c2e485ff00c2062c49b84ff055d07760f18399072e07744e481d1995227ec0e885c283c70c9c0f0c32513ad07760ec83df034507661cc8397171e10644eb41d182460b320dbc327034506ce1cc839705f60c842e041a780be2e3c650801c83472e3c2e8897a8323069c3c2819100a6068c4d689c9171e06dc2ec41a3834e1e140d181910366014a0e4c3df00520a6c2df85c9171e27e20d9c3df00520a6c2df85c9171e26bc01483df053616fc2e385c90b2e2e3c0d98986834f069c0dec4810c25069e0d189410f0a24ec4a68191037a171449a41a380a606440d1894113ae0c9418b89d112b6069c4e641b78b2e26040d9c3e1035e15d20d3c9c900be2e3c2ec8567003a247411d805b023606b42ef898083470c844a589fb171e17642cb831f13210646029897913422f3c4ce418d87320e5c0178d4311e1062e1cc83970725021e190832712e1014e4cb818b125e277c500894f171e17242df82bd143a120415c89f3143616dc04380531416095c50a418b93be062c4cb8a011436253c5c785c90b7e16dc043805314162eac50a418b93e6277c15b814f143906262fd839481eb012407e856b01e9017602e805f04c9061e1288128830b0da436d4181802e3264710408d80ae02320bec16d003d008e011861881bf008c06f417580460aea0b7c0230321029e01180a68037008c00d41658046141a0acc0230cfd055e011877e816f008c05b40438046010a0a8c0230ccd053601186a48297008c265413d8046194209bc0230bd904ce01182368257008c20e411f8046151208cc0230a65043e01184ac820f0cac07f41039aea0c141bd410180461132029c32300a503f60b88d3481d7008c1d140e1840e08243a882ef117503660b98d50819b1a4c00f40bd9266367406140b3896a12e41e340978c0a1952042c023068e0b42000c5ab0b5a16642c9818d03160edc00081d080a70c840d9404b80962c8c24082e3165e0adc51f8b2480972bd40428b0100a6012c5918b2d160e0bb409a8b271ad2388400f81ad03d617141c3856c810b008c5838053002e012c5918b2d001e10846b481ad15ea02cc2e2831309462cac0d983b107d21a9422384cb010a0c22029cb23165a2c1c0378443088a2c5457a81af0166171405e83131b91012e0668b23165a2c1c1798aad026a2c9c167805f01b2007c08f8053058e0e0c1c3874b1166) (ReplayFast.packedGroup 6 0x358c1338e210036005c0158031001a129c1f48c990f1a0654031811c80b30004018c17d1c42006c060810f0326041c0328d788013180c6608074800f1e1400383e50062002409d8d7a801303cc003c02b0062002400381cb037619a4345844511a20a543c380e8805700ac01a80dd000e0024334802b0062016409e80ff028e05140a04147806200ac00380090cd2037402c813d0d1603fc6fa8193033e102c0a3820b027d051e44d842e81ff380c72a81f10f0203fc0e541459aba1b3c07882f50886075a0a0c02b001237d209ec03101ba01641118c9508220b2209dc481039503763c2802a80b310f4015c0dd0056018c015801b006208a4329402b803600c40e5802b00b2032c063848100d204ec10188b88277031c12a87c880b3006c01881cb090238840c9802b0d3a032a015c36905da006c01881cb090238840c9810707fe35e42a38059021d00960158ab7004a2bda09cc8b91af2031c6fc412f85de049606387ec8233031c6bc80c70dce006c12c810f1c7a041e0838740821f36ec3d040c7802e031a084c2ed1c41041e1068886820b150464d85048207114c6d44101896a186c2858e2105c2142421f842d046a052c0ba84bb06be2f7207dc11f01d5038628480e081972efc5b9855d01f62ff45698c0b181e0f8c06540fb835a33cc13140cb804e049c5f8409f8a9a027a034ce39110100160128afd019601a4002408784f2135a029c053163e2c5c15e80871451014e0438a2915e6014c58240e18a16043a043c05b035a021a053c6970cd9021e58d8af315562c5c1f18153004d014e58b81b10b8a0ae458c83f11bf6192200dc053003610e46b4401b820235a40e080e10e5e20dc41c8177095603ec02d81db0f0613e44188087107212ac1d381670212029c41483ff0036105a07dc0e11c0a1e0a070c20701f60404070810709821d240e084ab020604640828063082d04661758d68820f081c384817304a635a41d580868207081c384817301f6094c08180e3098638d40df8058820720a410387408203040400f81db1ad2040c3a88c97010f0bac04341039ad2081c17588228203076c3638d691bbe040439788370f060704083808705ce040c416888b1061041e57d89ca8203377c0ed86c701f6038429d84071ad2081c3848173193a327c3a0874901b6040c0438dab0212129408041038aa604e2080c2750462084c3a140fb840e1d3a07cc89d04aa1e6a07bc19b05f103d621e869d01ea12041778247026a072c0cc8d6c801b129c00640f5887a120407a805b05de123407d40f5848e09240ed819d033e03d40ea868b0d8a10aa07ac45f1932057417a842a81e70fcc20740e58f4e18ca063c00f1a2502f60d78dac8157079443e40a7905631aa04dc13d06d1024e22b8364810b0834392406d840e0802009c6db048e137c380400180021114036803700b60214009806d005e2f9a042c5090a16029c0ab4001991e0214049852f193200dc0368135191e02141138445023608a406b80010332179a000c5090a1606b427f869d0136029c0c0825f17462ee45ae800104f5026e0e580390dfd024e03684b500da1424285810f02560fa41fb83c6810b01b409a822700da0fa4284850b088a0874042810f096a0faa042c3e90922065c2b140038006147a038c0030c2901b64558093006e02140368c8f05be01c40e5804502f5024e01b8439005e0bca038c43900e1021e3a58207106501b60368085806e018a036c02f0466036c222805b030901861b380f280bb1604298402d81ee030405e4029848e005c014802d00ba1d2c22c80e50e92133c65f8c970e861d4413e82591ad10176014825900a7003c342402d80521c2417787a10f9208240c987828053091c016802900a61c2417782090f41014e123802d0052014c3a582ef041222ca029c45901c61d041778209110d00b60168053071a091c22c80e30e820bbc443854902d2032467e86070af603e40238653094a0ca444482bd0211014e0648169110a019445a402d8f3e1e641c6870905de1e8409786070c5e1e8c06181c509b2129404d40298f0620cc65a882880470cac2eb401182c2106a001c011004602ac0018399072e00a44fd896513f2048c1918119072a17fc2e1815b13fe12040ba81068053008c055800307320e6c5c785d50b92156c2ff85bf005a00a40d1898507720bf4029848102ea041c4c540538156008c0d183db002228640c58974805300a41d980110156000c189805d12e20c544b4806112ea0af448982b700a62582030c1250005017618980ab00060c8c18e8a0700ba049450c405d80520ecc0558003057a24a415b89ed00a70d1c4e382dd010900b600880ab0046283c4b68323031500a6029802907320e5c008802d1026024c4aa4053815600a41cc8397073a23a4172876d0276051c28e851305c6240406385c5002225441cc8397005a00a440980230242048c4e0402980520e741cb82e3087a2262014c053073a0e5c01682e51006024c3dc8899012a004401180ab0052000c25285190282144c007844500ba23b403684790abe01842e48b8f0231014e055802d0022008c014851d0276051c289839700a6024c395881b010e031c4b289fb0646004405580230b8a04044a840538022008c4de804b12aa014c4e040938022008c090812712e100b609a80118006)))) (q (q (ReplayFast.packedGroup 6 0x1cc0c982ed12d616d42dc862f0c16073c44282db116901fe2008405003101b620886a71c51001e00385e8809f0bbc06387d6805b05cc071802c8077002401d8d6d04660fa4237803b015a1e1c02784bd02b204cc2aa404f9aba0fa4237803b015a1e1c25b804e80a300240bd404f801200ec6b68335147e0ff41a882e3078e15540954009806a0bbc0048065018e0b9443c804f080237e2027c2ef0012031c17687ed00ca0b64036400f85de01ca004c2ef00e60bbc0a782ed09b20284172800f00b6013c02880a30d3a1ac40c98a3f0a9201a422880af0f462274413807f001102be26a85250d4212fc40f40a18fea2f0a04ecc5309ba1a4203cc20300d1003e26c805b009e014405080a3001e01e411c850b0226038404e8243016d027605180790002016c02880a10976037c1154079806a053c02d800f07d2013c02881ad01420bbc04a87551a9e358c48f82ed1c5e04440d5810311ee0d9c3ae809c80c72ee40fc8ac080bb0c4402e806280df045427b405d80de017426c865280bb1e1403c80af00de0fa43c280b9001e01e40d68d6304ce111c12c82250162249c2aa80cd062605442b884d100ba1d7205cc06f00021e14081865307d20b0422340af97ce08a4067407985da018a037c06305de01bc03c409d99062e645048aec80f30bbc03c409980b6234203cc41100b6006c0574077977a32546ae8689194d00c651f8bdc80571b7c3b9402180e60084018807910ae00ac434838b0bd6259a015c02101321f4c05c8847005617ac01880c30e721e440b8807910ae33242d9862705ae0062015c03100f2215c1c2863110c5008604c87d30062030c13a8847013a00ac109883b03e22bac0e6841301861ce403b80310f2201e442b88690042180c66081ec8173026420987d2813b1e4442080e31c2a00c413a88470a8202643e9807901861ce46b988bf0af207c42d080b91a7a074c3f98da3081a0574367852906b6217204cc0310f2201e442b80e7003100c64388791018601e442b80010fa617ac00c8547019200c404c8870806300c431f4079813a0364438807910d217ac64b409d98fe1f4a03cc0c30e7201e43c88019013a0266222801a80f3030c03c887118fe1f4c1c480ed18fe1f4c3c88271003101e604c8c7f0fa6006c22280788133030c02d803114b901e643882790a82030c39c816b00f2218c2c280c30e720b84428809910ba0d7402d81f481330cf404c407981861ce403582e110ba214403c80999aba0a7c5ef809900b62a3203cc2e110a201ac42e80c30e7201e43c840d9888a20d2061c03510690216042872c817f02fc11840a981520db41808188818301a4141845109d901ce3d08073116622e4032858a80e7019445c809d0261019603988b3021201940c9801a80cb01cc45980c1005e007c0b688871172030c27887a101b2228c064806481b312ec2c640c380e622cc060802f0d3e221c45c876b0f41030603988b3018205fc3d088b9110e1dac66880fc8183221c3d088b90c3a1daa039c8b91a0e0e9c06080c3114601cc00f8383115e03ec06380d90fc61a7c70440fb818201cc00f8383115e38840368de703be03f2039c00111760e04457810d00e636a47104073800222ec00d80c70e9a064c44380730f4103666ae87ba81870e341c580fb003d03061d3833f1a1a259c00d860701fa15ec31780c301b2221c20b82131152064c710806d0d56030411540d98f4238f445c40c38036046412c8e210f42221c06c80470ca6129406188b881fb1a7c448800104ea22ea07dc001117503b607680fb01fa218c39b827905c20ad442740fd80d61cd442e86b3056a0a6207dc7cd00d61f3a076c86700d6217a074c24904b6032a04fc06d021d01d628580fa804b087c012406d818e1f22035c35d00d5005600a875e80b31f4419d404983d2071a00cc05900321dc402482ed10d5006603a8059003201b47068049082621aa036c05910de152c3c9817305120164437854b009221ac17682e10e7615bc4294059813e012602c87d50092212403a864110e5012602c83a700ea1eac43987d500920064177873b00da1282024c07510e601641d387ab0faa006413c82ef0e76012467740dd8a6a1334264842e80eb111441b4059906e016439d805b0951016606e800110e6016441e807501d233ba02cc05910de00044398ccb075a03a663f838b10b1037602c886f0ee2080c41e805b0df501d67068061825a34f202cc00110e6016463f83a710b20e2c0308074813f0bac435407585d62164435838b19dd018621c887310d609e43ea80f5067d016621e801a8093006c04a877108be351400c82eb00320bbc39d806d003621cc3ea827910d61eac4b38d410492212410980b8803321cc3ea801905da21bc13c80490e75006643787d510e621ac3c987ab04f205b400c84710c85006643788730faa09e40b9801910d61eac6778203027220f432089bf1092045c432401990e60064176873a803321bc13c801900930ad41708852803301d4117840110d6369430785bb00b205c402480950ee204a468b8019048e0004124869b1c1a084c08584170c42018203ac22f080221ac6d2860f0b76182407686070af601640b88049012a057c3b88d17013e03f4090814315d101663c884010f2500c633087908057042c1098620802f04dc0ac400d80b2) (ReplayFast.packedGroup 6 0x1400a825d004e00b433783e9055e0122013c05d0396009600a80070022001402e806d004a192c6ae84690eaa06942678caf004e097403785fd02c9009e0038182804b2ef400ac007000a005401280a30035009604c81ad11a2337c0168024802b0014036861b000e00440028d6300f1004600286130002001c002801100e6007c004813908020294044401180ba004400a803900a10056468805d002a00440e5804500ba0142008c43f000e001402e80eb00ea125c036846901561aec0084015800a001c00d842d087e01b402e8411034a02646ae83fd0d01001e0038005014e001c013800500ba110c22280ef005a00cc26383fb07ee065c119822b0d9600540f482211a5615540b2403380ba001422180ef005a111404b4007804e001c0cd805d098e085c31c4007804e001402e805b0c72085410b84c707ee06841fe806d00f6022c04780070065029e0d2806c80f301746f581a480ef02c46ee402b800a017433d40278886017403b8027000a032c1b78261010a1524077859d007201e401580e5032e02bc20d85630c0a08ac05684b50db901de0748027888606f403b802700b62a2a013c077037a064c5ee8027151501de02e80770326066c3d683530862029a03bc05d086201da058c05d01ee3572057c0050c3601b2043c005010d02b611680070465003622784668013002400640ab8012040203dc00900f502a600488f4811b002404640a380121e32040c0090101027e004864c813b0024381409b80121b8a04ac0091c4102460048148810f00240f8408580121d8203ec0090f5101e60048caa80db0024179406980121c4a033c0090e35017e004872e80af00243a3405380121c22027c0090e1d012e0048710807b002438f403b80121c2a01bc0090e3100d6004871480630024386402980121c72011c0090e09004e0048716801f1dcc20982a48017002402b81c30012245c01c8d6d0026003c0058057004e064c09a85a90076008a013c009007235b400281350cfa0212011c0271481004e0de800b05c200c2007c0cb00170ec4004800b07d2003c01183490d9604ac07083f70165003e004891707d225fc00283b100ae06b465582e1147e004c189835d00520534007850301d6054426881931c42139c012c025006900a61f4800500ba10c40f48423007a047c20a8029078d004e004897f00ba0fa41b289950026111432a401380ba1a74009402b801235b200ec01d00ba2fd200ecc31000a00740258c1f001230cc56d80a5026a0c8c01582f3185200140048037075e02142b9861b04ba30aa01bc72b103605dc106808680570024002801d0096029409a8c1f18660c8c56d8c29074e0b84054873f18560cac0158c34803b00b412381b916fa307c1f18a7915b615d42ca85651852017c00e8bca805b00244bf402b8096307c65485c70b2e2df405e8bca804f2d0c0918c60802f00ac12882d2800b10f40028e37090201746028a4101ea318400f812718450016016843d000a0bbc4bf848100ba016c71b843905d6005c0cb85ef006e2e1c0698ae3004e15fc2d24037835a00d401b8b3517f6013c56f4037806e2adc5688aaf157e03d405e875d0b1e0dac28d4037806e191457b804f81ea081201bc1ad004e046c091875d16062cf41b585db0169009e0d6801f004e03d45b240358ce219dc66f8bd1041e07f45b0400580b60bbc4bf8017032e001200bc48308fa0bac04d8428800b0bbc02d897f0bde005c00240258ce217c433a4017835a120471b805d08720bac012801f0722005c2e282b71572048c57c402581ea19142cf8052802f007c1c885c5061d0016012848100ba38dc03e81ad01a609bc07a801f002e0adc5788b57173a2ed42e283e3031e0bc406480c50b1e00142e482a30421005e71b848308fa2e345a285c503fe0c4c00b8c68805b10f402e813b003638dc04840298d6e140a009c13502a6007a007c4b304cd002601a802d122e003c01482ed0012006c5f38012805b017411980350052002436d801b05da0da419682ed06d20c4c1b3802905de0b94033824900d900a60078445006e0bb440f802905de01cc17686b1024a0272014c0290d3a064c051402985da0d0c3018cc100520d9c303862f0b4615ec1778073006e207c6d5809d013e031c10182a11102255c0168874805300dc00f82ef00e60bb440f800f0012025402780cb013a194c01480c709761182027c2ef00e6013c0e6869d032601a410181ef05ca03e2027c00f0472344c01b82ed103e0bbc039801f01561a74358806904d6389c228860f0b7601e4292804e80f302ac1778073001e08e46898078814700dc176881f014502ae01b82ed103e003c11c8d1305de01cc2a5809d013e1fb441386070c1e18bc2dd82030a96220414382db054209ac43a40a385de01cc2a582ed0146027404f87ed104e080c0d4888081471ac403480c10db1021e4e18472809f3464449400f806a0bbc039804f001e00dc00d82ed0d1a0b9444c844f1066101416187770ef9013e007801b009e20e40c387a4809f003c00d8037010e007a007c2ed001e04bc0278037003e073c30785bb05de027c4648138801f003c05187a50b1622f2051c037003e021c00740a18b7625aa007c00f05da0b9401b80a1103e002451f868d01560ffc09f40a183260bb405084630e0d028601b801f05de)) (q (ReplayFast.packedGroup 4 0xc00984e3005202a400684ab020a007c35c400d8006004c000802307060e2401b80090079000e0298027001a00f4001803b0002008c13c8982801b00040118009010200dc01380030076114401480330a49000e00184450079000e001801b006e0b8402580010046009c014800d01421892001c027003600dc170804b089e14f40148031006a009426084e5000601c42ee85f3068900c6014801b006e0004011806b00d200e4026802f832600c2012c117009d006e0008023022e19040274001800200f402e8c7f00d2006c003863100260e145e48bf3003f00cc01c81930109006e00382750826013a004c445085a10fc00d802f00ba007c34e81530012018a00dc011004a154423b80931185004600d80108043101c01040258976009406a80bf067100962a884450da2143401284eb00b2002428684f100ba127c0cd8010804301fc002c005004100460028010807f00142f54039800a0242019c00500f9009e0028066804b0104003401584f202ea008c411011900260028008800f00440038005055600540038011000a358c01282dd007d009600a80070022001401280270aaa00140f981830eaa01da013c027000e00140198065002a097414e801104ce358c023802d0072136c04a40398ad20ce4450805702f22292019c0070022) (q (ReplayFast.packedGroup 3 0xe01684d9000e002c119400180060064004800101e60084002805f00c2027400e40058032000c004802101e6027c00e40018002006412a8173000a021c26e8c528013006400080830009000e2228010800300243c78001000a00e43c1801900aa000c0064009800a000400482b505c21e2a004c0090f2a09e4007400d8b1633dc1d782470492094c00b827904e61ecc06e8788800704d412380db01a2035c124800306d20d940bf863101e21f0c02283fd095e010a001c0f300b600fc04d820d0ecd0006000803d0012001a000c029000202a40018013004609e4006801512d60934019802f00710036000802304f2) (ReplayFast.packedGroup 0 0x805d000900060de8001000601740e54005800606b40dd83e50055))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19422 : (runProg 6 (evenMask 217) (s19422,get4 s19422 0) p19422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h76 h82 h83 h88 h90 h94 h96 h100 h102 h104 h110 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s19422 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5165,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1190 32),(R Z6627 u101 101),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u36 Z2664 36),(R Z7649 u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3756⟩,⟨⟨(R u79 Z328 79),(R (R Z5325 u22 22) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6844 u98 98) u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u104 Z2897 104) 118),Z7841,(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩,Z4140⟩,⟨⟨(R u15 Z621 15),Z5863,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2108,(R Z7071 u94 94),Z2108,Z2108⟩,Z3196,Z4728⟩,⟨⟨(R u79 Z793 79),(R (R Z6195 u82 82) u98 98),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2351,(R (R (R Z7249 u82 82) u98 98) u101 101),Z2351,Z2351⟩,Z3452,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5190 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1287 u81 81),(R (R Z6721 u70 70) u98 98),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7696 u94 94) u98 98),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3830⟩,⟨⟨(R u104 Z386 104),(R Z5399 u22 22),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u36 Z1771 36),(R Z6878 u110 110),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u113 Z2958 113),(R Z4303 u22 22)⟩,⟨⟨Z688,(R Z5999 u101 101),Z688,Z688⟩,⟨Z2153,Z7117,Z2153,Z2153⟩,(R u127 Z3248 127),Z4751⟩,⟨⟨(R u83 Z963 83),(R (R Z6387 u88 88) u110 110),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7291 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3572,(R (R Z4949 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z5244,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u83 Z1381 83),(R Z6755 u82 82),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R u118 Z2797 118),(R (R (R Z7743 u44 44) u98 98) u101 101),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3880⟩,⟨⟨Z459,(R Z5441 u124 124),Z459,Z459⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z6947 u70 70) u88 88),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,(R u63 Z3024 63),Z4488⟩,⟨⟨(R u15 Z734 15),(R (R Z6063 u70 70) u98 98),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2204,Z7139,Z2204,Z2204⟩,(R u63 (R u32 Z3268 32) 63),(R Z4786 u22 22)⟩,⟨⟨Z990,(R (R Z6519 u94 94) u110 110),Z990,Z990⟩,⟨(R u113 Z2525 113),(R (R Z7508 u88 88) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3635,(R (R Z5052 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5303,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1466,(R Z6805 u88 88),Z1466,Z1466⟩,⟨(R u127 Z2846 127),(R (R Z7787 u44 44) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4032⟩,⟨⟨Z512,Z5819,Z512,Z512⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R (R Z6996 u44 44) u70 70) u98 98),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,Z3124,Z4664⟩,⟨⟨(R u79 Z754 79),Z6135,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R (R Z7205 u82 82) u88 88) u98 98),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3375,(R Z4836 u124 124)⟩,⟨⟨(R Z1071 u81 81),(R Z6568 u98 98),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u49 Z2550 49),(R Z7536 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3688,(R Z5082 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5174,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1200 32),(R Z6660 u110 110),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2694 u100 100) u124 124),Z7657,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3761⟩,⟨⟨(R u79 Z340 79),(R (R Z5350 u22 22) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6850,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2920 49),(R Z7850 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4168⟩,⟨⟨(R u79 Z646 79),(R Z5868 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2130,(R (R Z7085 u88 88) u98 98),Z2130,Z2130⟩,(R u118 Z3208 118),(R (R Z4735 u22 22) u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6204 u82 82) u101 101),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2358,(R (R Z7254 u82 82) u98 98),Z2358,Z2358⟩,Z3463,(R Z4925 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5195 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1330 90),Z6736,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u118 (R u102 Z2782 102) 118),(R (R Z7709 u94 94) u101 101),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3848⟩,⟨⟨(R u1 Z415 1),(R Z5405 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1808,(R (R Z6887 u70 70) u88 88),Z1808,Z1808⟩,Z2976,Z4344⟩,⟨⟨Z694,(R Z6015 u110 110),Z694,Z694⟩,⟨(R Z2162 u44 44),(R Z7122 u94 94),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u127 Z3253 127),Z4761⟩,⟨⟨(R u83 (R Z967 u81 81) 83),(R Z6451 u94 94),(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7445 u98 98) u101 101),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3596,(R Z4963 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5256 u124 124),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u32 Z1399 32),Z6784,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2806,(R Z7758 u98 98),Z2806,Z2806⟩,Z3885⟩,⟨⟨Z472,(R Z5506 u124 124),Z472,Z472⟩,⟨(R Z1894 u38 38),(R (R Z6953 u70 70) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3057 127),Z4512⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z6083 u44 44) u70 70),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2218,Z7144,Z2218,Z2218⟩,(R u63 Z3272 63),(R Z4793 u22 22)⟩,⟨⟨Z1016,(R (R Z6539 u98 98) u101 101),Z1016,Z1016⟩,⟨(R u113 Z2530 113),(R (R (R Z7518 u88 88) u94 94) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3642,Z5061⟩⟩,⟨⟨⟨Z249,Z5307,Z249,Z249⟩,⟨(R Z1494 u94 94),Z6820,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 Z2852 127),(R Z7793 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4048⟩,⟨⟨(R u79 Z550 79),Z5828,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 Z2065 104),(R Z7006 u70 70),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u63 Z3140 63),Z4680⟩,⟨⟨(R u15 Z759 15),Z6147,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z7212 u82 82) u88 88),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3392,Z4890⟩,⟨⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R Z6584 u44 44),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z7561 u88 88) u110 110),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3706,(R (R Z5086 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5179,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1260 u26 26),(R (R Z6676 u44 44) u110 110),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7679 u44 44),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3765⟩,⟨⟨(R u79 Z346 79),(R Z5360 u22 22),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6858 u44 44) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2940 113),Z4188⟩,⟨⟨(R u79 Z657 79),(R Z5955 u70 70),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2135,(R Z7092 u88 88),Z2135,Z2135⟩,(R u63 Z3234 63),(R Z4743 u76 76)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z6219 u82 82) u110 110),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2367,(R (R (R Z7267 u44 44) u82 82) u101 101),Z2367,Z2367⟩,Z3491,(R Z4934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5202 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z6742,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R (R Z7724 u44 44) u94 94),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3861⟩,⟨⟨(R u65 Z437 65),(R Z5411 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1814 u100 100),(R (R Z6896 u44 44) u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2991 u26 26),Z4440⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z6031 u70 70),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z2178,(R Z7127 u94 94),Z2178,Z2178⟩,(R u127 Z3259 127),Z4769⟩,⟨⟨Z982,(R Z6474 u44 44),Z982,Z982⟩,⟨(R u104 Z2497 104),(R Z7465 u101 101),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3614,(R (R Z4989 u76 76) u124 124)⟩⟩,⟨⟨⟨Z179,Z5289,Z179,Z179⟩,⟨(R u32 Z1411 32),(R Z6794 u88 88),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u63 Z2815 63),(R (R Z7763 u98 98) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3962⟩,⟨⟨(R u90 Z491 90),(R Z5648 u124 124),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1989,(R (R Z6972 u70 70) u98 98),Z1989,Z1989⟩,(R Z3068 u124 124),Z4636⟩,⟨⟨(R u79 Z745 79),(R Z6103 u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2229,(R (R Z7163 u44 44) u110 110),Z2229,Z2229⟩,(R u127 Z3293 127),(R Z4798 u22 22)⟩,⟨⟨(R Z1048 u22 22),(R (R Z6551 u44 44) u98 98),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u113 Z2535 113),(R (R (R Z7523 u88 88) u98 98) u101 101),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3661,Z5069⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z5311,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1499,(R (R Z6829 u94 94) u98 98),Z1499,Z1499⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z7812 u101 101) u110 110),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u79 Z557 79),Z5843,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 Z2076 104),(R (R Z7031 u70 70) u110 110),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u127 Z3154 127),Z4696⟩,⟨⟨(R u15 Z763 15),(R Z6155 u110 110),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2318,(R Z7229 u82 82),Z2318,Z2318⟩,Z3399,(R Z4901 u124 124)⟩,⟨⟨(R (R Z1154 u19 19) u31 31),Z6598,(R (R Z1154 u19 19) u31 31),(R (R Z1154 u19 19) u31 31)⟩,⟨(R u113 Z2623 113),(R (R Z7638 u44 44) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3719,Z5120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5186,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1267 90),(R Z6691 u110 110),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2719 49),(R (R Z7688 u94 94) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3823⟩,⟨⟨Z365,(R Z5393 u22 22),Z365,Z365⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6873,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2952 113),(R Z4288 u22 22)⟩,⟨⟨Z669,(R Z5987 u94 94),Z669,Z669⟩,⟨Z2143,Z7109,Z2143,Z2143⟩,(R u63 Z3239 63),(R Z4747 u76 76)⟩,⟨⟨(R u83 Z951 83),(R Z6354 u88 88),(R u83 Z951 83),(R u83 Z951 83)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7283 u44 44) u82 82) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3517,(R (R Z4939 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z5207 u22 22),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R Z1366 u19 19) u31 31),(R (R Z6750 u82 82) u88 88),(R (R Z1366 u19 19) u31 31),(R (R Z1366 u19 19) u31 31)⟩,⟨(R u118 (R u102 Z2793 102) 118),(R (R Z7736 u44 44) u98 98),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3873⟩,⟨⟨(R u65 Z447 65),(R (R Z5415 u22 22) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u36 Z1822 36),(R (R Z6908 u70 70) u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u90 Z3009 90),Z4460⟩,⟨⟨(R u15 Z727 15),(R Z6051 u70 70),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z7132 u44 44) u98 98),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,Z3264,Z4781⟩,⟨⟨Z986,(R (R Z6495 u94 94) u98 98),Z986,Z986⟩,⟨(R u49 Z2511 49),(R (R Z7501 u88 88) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3618,(R Z5032 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5296 u124 124),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u90 Z1422 90),(R Z6800 u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u127 Z2834 127),(R Z7773 u101 101),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4004⟩,⟨⟨Z503,Z5694,Z503,Z503⟩,⟨(R Z2002 u40 40),(R (R (R Z6987 u44 44) u70 70) u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z3094 u44 44),Z4652⟩,⟨⟨(R u79 Z749 79),(R Z6130 u98 98),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2240,(R Z7169 u110 110),Z2240,Z2240⟩,Z3318,Z4809⟩,⟨⟨Z1057,(R (R Z6556 u98 98) u110 110),Z1057,Z1057⟩,⟨(R u49 Z2543 49),(R (R Z7528 u88 88) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3670,(R Z5073 u22 22)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5319 u22 22),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1516 32),(R Z6836 u94 94),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z7834 u44 44),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,(R Z4108 u76 76)⟩,⟨⟨(R Z589 u44 44),Z5849,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z2095,(R Z7044 u82 82),Z2095,Z2095⟩,(R u127 Z3165 127),Z4712⟩,⟨⟨(R u15 Z767 15),(R (R Z6179 u82 82) u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2343 u101 101) u110 110),(R (R (R Z7243 u44 44) u82 82) u94 94),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,Z3432,(R Z4909 u76 76)⟩,⟨⟨(R Z1179 u88 88),(R (R Z6611 u44 44) u101 101),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2634 113),(R Z7643 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3739,Z5131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5168,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1191 32),(R Z6655 u44 44),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2665,(R Z7651 u98 98),Z2665,Z2665⟩,Z3758⟩,⟨⟨(R u79 Z331 79),(R Z5326 u22 22),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 Z1617 32),(R Z6845 u98 98),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u118 (R u104 Z2899 104) 118),(R (R Z7843 u44 44) u110 110),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z4144⟩,⟨⟨(R u15 Z622 15),(R Z5864 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2109,(R Z7072 u98 98),Z2109,Z2109⟩,(R Z3198 u54 54),(R Z4732 u124 124)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z6196 u82 82) u98 98),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2352,(R (R Z7251 u82 82) u98 98),Z2352,Z2352⟩,Z3456,(R (R Z4921 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5191,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1317 90),(R Z6722 u70 70),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2739 113),(R (R Z7700 u44 44) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3831⟩,⟨⟨(R u104 Z397 104),(R Z5400 u22 22),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u36 Z1772 36),(R Z6880 u110 110),(R u36 Z1772 36),(R u36 Z1772 36)⟩,Z2961,(R Z4304 u22 22)⟩,⟨⟨Z689,(R Z6000 u101 101),Z689,Z689⟩,⟨Z2154,(R (R Z7118 u94 94) u98 98),Z2154,Z2154⟩,(R u127 Z3249 127),(R Z4752 u22 22)⟩,⟨⟨(R u83 (R Z964 u81 81) 83),(R Z6390 u88 88),(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7399 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3575,(R (R (R Z4950 u22 22) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5245 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u83 Z1382 83),(R (R Z6759 u44 44) u82 82),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R (R Z7744 u98 98) u101 101) u110 110),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3881⟩,⟨⟨Z460,Z5491,Z460,Z460⟩,⟨Z1885,(R (R (R Z6948 u70 70) u88 88) u94 94),Z1885,Z1885⟩,(R u63 Z3025 63),Z4500⟩,⟨⟨(R u15 Z735 15),(R Z6067 u70 70),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2212 u44 44),(R Z7140 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3269 63),(R Z4787 u22 22)⟩,⟨⟨(R u83 Z1004 83),(R Z6522 u94 94),(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨(R u113 Z2526 113),(R Z7509 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3637,(R (R Z5054 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5304,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1471 u31 31),Z6815,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 Z2847 127),(R Z7788 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4036⟩,⟨⟨(R u15 Z518 15),Z5823,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R (R Z6997 u70 70) u98 98) u110 110),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u63 Z3127 63),(R Z4668 u124 124)⟩,⟨⟨(R u79 Z755 79),Z6136,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7206 u82 82) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3376,Z4877⟩,⟨⟨(R Z1072 u81 81),(R Z6571 u101 101),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u49 Z2551 49),(R (R (R Z7557 u44 44) u88 88) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3697,(R Z5083 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5175,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1201,Z6671,Z1201,Z1201⟩,⟨(R Z2695 u124 124),(R (R Z7662 u44 44) u101 101),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3762⟩,⟨⟨(R u79 Z341 79),(R Z5351 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6851 u44 44),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,(R u49 Z2921 49),Z4172⟩,⟨⟨(R u79 Z647 79),(R Z5869 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2131,(R Z7086 u88 88),Z2131,Z2131⟩,(R u118 Z3214 118),(R Z4736 u76 76)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z6211 u82 82),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2360,(R (R Z7256 u82 82) u98 98),Z2360,Z2360⟩,Z3465,(R Z4929 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5196 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z6737 u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u118 Z2783 118),(R Z7720 u94 94),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3854⟩,⟨⟨(R u1 Z423 1),(R (R Z5406 u22 22) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1809,(R Z6889 u70 70),Z1809,Z1809⟩,Z2977,Z4356⟩,⟨⟨Z695,Z6018,Z695,Z695⟩,⟨Z2165,(R (R Z7123 u44 44) u94 94),Z2165,Z2165⟩,(R u127 Z3254 127),Z4764⟩,⟨⟨(R u83 (R Z969 u81 81) 83),(R Z6454 u98 98),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R Z2477 u44 44),(R Z7450 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3598,(R (R Z4964 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5257,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u32 Z1400 32),(R Z6785 u101 101),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 Z2808 63),(R (R (R Z7759 u44 44) u98 98) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3886⟩,⟨⟨(R Z480 u26 26),Z5597,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1896 u38 38),(R (R (R Z6955 u70 70) u88 88) u110 110),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3061 127),Z4624⟩,⟨⟨(R u79 Z742 79),(R (R Z6087 u70 70) u110 110),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2219,(R Z7158 u44 44),Z2219,Z2219⟩,(R u63 (R u32 Z3273 32) 63),(R Z4795 u22 22)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R Z6540 u98 98) u101 101),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u113 Z2531 113),(R (R Z7519 u88 88) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3652,Z5066⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5308 u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1495 u94 94),(R Z6824 u44 44),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2855,Z7795,Z2855,Z2855⟩,(R Z4052 u76 76)⟩,⟨⟨(R u79 Z551 79),Z5829,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z7022 u44 44) u70 70),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u127 Z3151 127),Z4684⟩,⟨⟨(R u15 Z760 15),Z6148,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2295,(R (R Z7214 u82 82) u88 88),Z2295,Z2295⟩,Z3394,Z4891⟩,⟨⟨Z1129,(R Z6586 u110 110),Z1129,Z1129⟩,⟨(R u49 Z2597 49),(R (R Z7563 u88 88) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3708,(R Z5087 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5183,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1262 90),(R Z6680 u44 44),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7681 u44 44),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3771⟩,⟨⟨Z349,(R (R Z5361 u22 22) u124 124),Z349,Z349⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6860 u101 101),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2943 113),(R Z4256 u22 22)⟩,⟨⟨(R u79 Z658 79),Z5959,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2136,(R Z7094 u88 88),Z2136,Z2136⟩,(R u63 Z3235 63),(R Z4744 u76 76)⟩,⟨⟨(R u83 Z948 83),(R (R Z6220 u82 82) u110 110),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R Z2369 u38 38),(R (R Z7278 u44 44) u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3493,(R (R Z4935 u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),(R Z5204 u22 22),(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z6744 u110 110),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u118 Z2790 118),(R (R Z7727 u94 94) u110 110),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3863⟩,⟨⟨(R u65 Z440 65),(R Z5412 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1815 u100 100),(R Z6898 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2997,Z4444⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R Z6032 u70 70),(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z7128 u98 98),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,(R u127 Z3260 127),Z4772⟩,⟨⟨Z983,(R Z6476 u44 44),Z983,Z983⟩,⟨(R u104 Z2498 104),(R (R Z7479 u44 44) u110 110),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3615,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5290 u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u32 Z1412 32),(R (R Z6795 u88 88) u94 94),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u63 Z2820 63),(R (R Z7765 u98 98) u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,(R Z3976 u76 76)⟩,⟨⟨Z492,(R Z5650 u124 124),Z492,Z492⟩,⟨Z1990,(R (R Z6977 u44 44) u70 70),Z1990,Z1990⟩,Z3082,Z4640⟩,⟨⟨(R u79 Z746 79),(R Z6104 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2230,(R Z7164 u44 44),Z2230,Z2230⟩,(R u127 Z3298 127),Z4800⟩,⟨⟨Z1051,(R (R Z6552 u44 44) u98 98),Z1051,Z1051⟩,⟨(R u113 Z2537 113),(R (R Z7525 u88 88) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3665,Z5070⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R Z5312 u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u32 Z1503 32),(R Z6830 u94 94),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2882 u40 40) u54 54),(R (R Z7814 u101 101) u110 110),(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,(R Z4096 u76 76)⟩,⟨⟨(R Z562 u76 76),(R Z5845 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z7041 u82 82),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u127 Z3162 127),Z4700⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z6156 u110 110),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2319,(R (R Z7233 u44 44) u82 82),Z2319,Z2319⟩,Z3412,(R Z4904 u76 76)⟩,⟨⟨(R (R Z1155 u19 19) u31 31),Z6599,(R (R Z1155 u19 19) u31 31),(R (R Z1155 u19 19) u31 31)⟩,⟨(R u113 (R u83 Z2624 83) 113),(R (R Z7639 u94 94) u110 110),(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,Z3722,(R Z5125 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5187,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u90 Z1268 90),(R Z6699 u110 110),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2724 u54 54),(R (R (R Z7692 u44 44) u94 94) u98 98),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3826⟩,⟨⟨(R Z375 u40 40),(R Z5394 u22 22),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1737 u38 38),(R (R Z6874 u44 44) u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2953 113),(R Z4292 u22 22)⟩,⟨⟨Z671,(R Z5990 u98 98),Z671,Z671⟩,⟨Z2144,(R Z7110 u101 101),Z2144,Z2144⟩,(R u63 Z3241 63),(R Z4748 u76 76)⟩,⟨⟨(R u83 Z952 83),(R (R Z6362 u88 88) u98 98),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7284 u44 44) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3524,(R (R Z4944 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5219,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u83 Z1369 83),(R Z6752 u82 82),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R u118 Z2794 118),(R (R Z7737 u98 98) u110 110),(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3874⟩,⟨⟨(R u65 Z449 65),(R Z5416 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u36 Z1828 36),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u90 Z3010 90),(R Z4464 u124 124)⟩,⟨⟨(R u15 Z730 15),(R Z6055 u70 70),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R Z7133 u98 98) u110 110),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,(R u63 Z3265 63),(R Z4782 u124 124)⟩,⟨⟨Z987,(R (R Z6496 u94 94) u98 98),Z987,Z987⟩,⟨(R u49 Z2514 49),(R (R Z7502 u88 88) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3619,(R Z5037 u76 76)⟩⟩,⟨⟨⟨Z194,Z5297,Z194,Z194⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z6801 u44 44) u88 88),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u127 Z2837 127),(R Z7782 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4020⟩,⟨⟨(R u90 Z504 90),Z5704,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u104 Z2009 104),(R (R Z6989 u70 70) u94 94),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z3095 u44 44),Z4656⟩,⟨⟨(R u79 Z750 79),(R Z6131 u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2241,Z7171,Z2241,Z2241⟩,Z3324,Z4810⟩,⟨⟨Z1058,(R Z6558 u98 98),Z1058,Z1058⟩,⟨(R u49 Z2544 49),(R (R Z7530 u88 88) u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3680,(R Z5075 u22 22)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z5320 u22 22),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z6840 u98 98) u101 101),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u118 Z2886 118),(R Z7836 u44 44),(R u118 Z2886 118),(R u118 Z2886 118)⟩,(R Z4112 u76 76)⟩,⟨⟨(R Z590 u44 44),Z5853,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z2096,(R (R Z7049 u82 82) u110 110),Z2096,Z2096⟩,(R u127 Z3166 127),(R Z4716 u124 124)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z6184 u82 82),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z2344 u110 110),(R (R (R Z7244 u82 82) u94 94) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3434,(R Z4914 u76 76)⟩,⟨⟨(R u32 Z1187 32),(R (R Z6615 u101 101) u110 110),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u113 (R u83 Z2635 83) 113),(R (R Z7644 u98 98) u101 101),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,Z3742,Z5134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5171,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1192,(R Z6656 u44 44),Z1192,Z1192⟩,⟨(R u36 Z2666 36),(R Z7655 u44 44),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3759⟩,⟨⟨(R u79 Z334 79),(R Z5348 u22 22),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1620 32),(R Z6847 u98 98),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u104 Z2902 104),(R (R Z7845 u44 44) u110 110),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z4160⟩,⟨⟨(R u15 Z634 15),Z5865,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2110,(R Z7083 u88 88),Z2110,Z2110⟩,Z3200,(R Z4733 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6198 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2354,(R (R (R Z7252 u44 44) u82 82) u98 98),Z2354,Z2354⟩,Z3458,(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5192 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1318 90),(R (R Z6726 u44 44) u70 70),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2744 113),(R (R Z7701 u94 94) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3832⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5401 u22 22) u124 124),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1783,Z6882,Z1783,Z1783⟩,Z2965,(R (R Z4308 u22 22) u124 124)⟩,⟨⟨Z690,(R Z6012 u44 44),Z690,Z690⟩,⟨Z2155,(R Z7119 u94 94),Z2155,Z2155⟩,(R u127 Z3250 127),Z4753⟩,⟨⟨(R u83 (R Z965 u81 81) 83),(R Z6420 u101 101),(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7403 u88 88) u101 101),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3578,(R (R Z4951 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z5246,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1390,(R Z6761 u82 82),Z1390,Z1390⟩,⟨(R u118 (R u102 Z2799 102) 118),(R (R Z7754 u44 44) u98 98),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3883⟩,⟨⟨Z466,Z5496,Z466,Z466⟩,⟨(R Z1892 u38 38),(R (R (R Z6949 u70 70) u88 88) u98 98),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3037 63),Z4504⟩,⟨⟨(R u15 Z737 15),(R (R Z6071 u70 70) u101 101),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2214 u44 44),(R Z7141 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3270 63),(R Z4791 u22 22)⟩,⟨⟨(R u83 Z1005 83),(R Z6534 u98 98),(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨(R u113 Z2527 113),(R (R (R Z7512 u88 88) u94 94) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3639,(R Z5057 u22 22)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5305 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1491,(R Z6818 u94 94),Z1491,Z1491⟩,⟨(R u127 Z2849 127),(R Z7790 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4040⟩,⟨⟨(R u15 Z519 15),Z5824,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z6998 u70 70) u98 98),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u63 Z3128 63),Z4672⟩,⟨⟨(R u79 Z757 79),(R Z6139 u101 101),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z7210 u44 44) u82 82) u88 88),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3378,Z4878⟩,⟨⟨(R Z1074 u81 81),(R Z6572 u101 101),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z7558 u44 44) u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3701,(R Z5084 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5176 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1202 32),Z6672,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2696 u100 100),(R Z7673 u44 44),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3763⟩,⟨⟨(R u79 Z343 79),(R Z5355 u22 22),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1659,(R Z6852 u110 110),Z1659,Z1659⟩,(R u49 Z2930 49),Z4176⟩,⟨⟨(R u79 Z648 79),Z5870,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2133,(R (R Z7090 u44 44) u88 88),Z2133,Z2133⟩,(R (R Z3226 u94 94) u110 110),(R Z4738 u76 76)⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z6212 u82 82),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2361,(R (R Z7261 u82 82) u110 110),Z2361,Z2361⟩,Z3467,(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5200 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z6738 u98 98),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z7722 u94 94),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3858⟩,⟨⟨(R u1 Z426 1),(R Z5408 u22 22),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1812 u100 100),(R (R Z6890 u70 70) u94 94),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2989 u26 26),(R Z4364 u124 124)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z6026,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2166,(R (R Z7124 u94 94) u110 110),Z2166,Z2166⟩,(R u127 Z3256 127),Z4765⟩,⟨⟨Z970,(R Z6455 u98 98),Z970,Z970⟩,⟨(R Z2478 u40 40),(R Z7453 u101 101),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3602,(R Z4987 u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5286,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u32 Z1401 32),Z6790,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 Z2811 63),(R (R Z7760 u44 44) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3946⟩,⟨⟨(R Z483 u26 26),Z5627,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1897,(R (R Z6956 u70 70) u88 88),Z1897,Z1897⟩,(R u127 Z3062 127),Z4628⟩,⟨⟨(R u79 Z743 79),(R Z6091 u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2223,(R Z7159 u110 110),Z2223,Z2223⟩,(R u63 (R u32 Z3274 32) 63),(R Z4796 u22 22)⟩,⟨⟨Z1023,(R Z6547 u98 98),Z1023,Z1023⟩,⟨(R u113 Z2532 113),(R (R Z7521 u88 88) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3654,Z5067⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z5309,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1496 u94 94),(R Z6825 u110 110),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2859,(R (R Z7804 u101 101) u110 110),Z2859,Z2859⟩,(R Z4072 u76 76)⟩,⟨⟨(R u79 Z555 79),Z5834,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R (R Z7027 u44 44) u70 70) u110 110),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u127 Z3152 127),(R Z4688 u124 124)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6151 u44 44),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2300,(R (R Z7227 u82 82) u94 94),Z2300,Z2300⟩,Z3395,Z4894⟩,⟨⟨(R (R Z1150 u19 19) u31 31),(R Z6587 u110 110),(R (R Z1150 u19 19) u31 31),(R (R Z1150 u19 19) u31 31)⟩,⟨(R u113 Z2621 113),(R (R Z7592 u44 44) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3716,Z5094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5184,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1264 90),(R Z6687 u44 44),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2712 49),(R Z7682 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3774⟩,⟨⟨Z353,(R Z5362 u22 22),Z353,Z353⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6870 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2946 113),(R Z4264 u22 22)⟩,⟨⟨(R u79 Z659 79),Z5960,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2141,(R Z7107 u94 94),Z2141,Z2141⟩,(R u63 Z3237 63),(R Z4745 u76 76)⟩,⟨⟨(R u83 Z949 83),(R Z6222 u82 82),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨(R Z2370 u38 38),(R (R Z7279 u82 82) u110 110),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3495,(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5205 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1362 u19 19) u31 31),Z6745,(R (R Z1362 u19 19) u31 31),(R (R Z1362 u19 19) u31 31)⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z7731 u94 94),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3864⟩,⟨⟨(R u65 Z441 65),(R (R Z5413 u22 22) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1817,(R (R Z6905 u70 70) u82 82),Z1817,Z1817⟩,(R u90 Z2998 90),Z4452⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R (R Z6035 u70 70) u82 82),(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨(R (R Z2184 u98 98) u110 110),(R (R Z7129 u98 98) u101 101),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,(R u127 Z3261 127),Z4778⟩,⟨⟨Z984,Z6482,Z984,Z984⟩,⟨(R Z2503 u110 110),(R Z7483 u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3616,(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5294,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u32 Z1413 32),(R (R Z6796 u88 88) u98 98),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u63 Z2823 63),(R Z7767 u98 98),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3980⟩,⟨⟨(R u90 Z495 90),Z5686,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1996,(R (R Z6978 u70 70) u110 110),Z1996,Z1996⟩,Z3086,(R Z4644 u124 124)⟩,⟨⟨(R u79 Z747 79),(R Z6127 u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2237,(R Z7166 u44 44),Z2237,Z2237⟩,(R (R Z3316 u96 96) u124 124),Z4806⟩,⟨⟨Z1052,(R (R Z6554 u98 98) u110 110),Z1052,Z1052⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z7526 u44 44) u88 88) u98 98),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3666,(R Z5071 u124 124)⟩⟩,⟨⟨⟨Z300,(R Z5314 u22 22),Z300,Z300⟩,⟨(R u32 Z1504 32),(R (R Z6834 u44 44) u94 94),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2883 u40 40) u54 54),(R Z7816 u101 101),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,(R Z4100 u76 76)⟩,⟨⟨(R Z587 u44 44),Z5846,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z2083,(R (R Z7042 u82 82) u94 94),Z2083,Z2083⟩,(R u127 Z3163 127),(R Z4704 u124 124)⟩,⟨⟨(R u15 Z765 15),Z6159,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2340,(R (R Z7234 u82 82) u110 110),Z2340,Z2340⟩,Z3417,(R (R Z4905 u22 22) u76 76)⟩,⟨⟨(R u83 Z1167 83),(R Z6607 u101 101),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨(R u113 Z2632 113),(R Z7640 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3733,Z5126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5188 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1274,Z6707,Z1274,Z1274⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R (R Z7693 u94 94) u98 98) u110 110),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3828⟩,⟨⟨(R Z378 u40 40),(R (R Z5395 u22 22) u124 124),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1765,(R Z6875 u44 44),Z1765,Z1765⟩,(R u113 Z2955 113),(R Z4300 u22 22)⟩,⟨⟨Z677,(R Z5991 u98 98),Z677,Z677⟩,⟨Z2145,(R Z7114 u110 110),Z2145,Z2145⟩,(R u63 Z3244 63),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u83 Z960 83),(R (R Z6363 u88 88) u98 98),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7287 u82 82) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3536,(R (R Z4945 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R Z5220 u124 124),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u83 Z1375 83),(R (R Z6753 u82 82) u94 94),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R u118 (R u102 Z2795 102) 118),(R Z7738 u98 98),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,Z3875⟩,⟨⟨(R u65 Z450 65),(R (R Z5417 u22 22) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u36 Z1834 36),(R (R Z6914 u70 70) u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z3012 u124 124),Z4468⟩,⟨⟨(R u15 Z731 15),(R (R Z6059 u70 70) u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2189,(R Z7134 u98 98),Z2189,Z2189⟩,(R u63 Z3266 63),Z4783⟩,⟨⟨Z988,(R (R Z6503 u94 94) u101 101),Z988,Z988⟩,⟨(R u49 Z2518 49),(R Z7503 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3620,(R Z5038 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5300,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,(R (R Z6802 u88 88) u110 110),Z1447,Z1447⟩,⟨(R u127 Z2840 127),(R Z7783 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4024⟩,⟨⟨(R u90 Z505 90),Z5706,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u104 Z2010 104),(R (R Z6992 u70 70) u98 98),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R Z3096 u44 44),Z4657⟩,⟨⟨(R u79 Z751 79),(R Z6132 u98 98),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2269,(R (R Z7203 u82 82) u88 88),Z2269,Z2269⟩,Z3326,(R Z4811 u124 124)⟩,⟨⟨Z1063,(R Z6559 u98 98),Z1063,Z1063⟩,⟨(R u49 Z2545 49),(R (R Z7534 u44 44) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3684,(R Z5080 u22 22)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z5323 u22 22),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6842 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u104 Z2888 104) 118),(R Z7837 u110 110),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R Z591 u44 44),Z5857,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z2104,(R Z7050 u82 82),Z2104,Z2104⟩,Z3175,Z4720⟩,⟨⟨(R u79 Z786 79),(R (R Z6191 u82 82) u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2345 u101 101) u110 110),(R (R Z7245 u82 82) u94 94),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,Z3437,(R Z4917 u76 76)⟩,⟨⟨Z1188,(R (R Z6616 u101 101) u110 110),Z1188,Z1188⟩,⟨(R u113 (R u83 Z2636 83) 113),(R (R Z7647 u44 44) u98 98),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,Z3745,Z5135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5173,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1199 32),(R Z6659 u110 110),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u36 Z2667 36),(R Z7656 u110 110),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3760⟩,⟨⟨(R u79 Z335 79),(R Z5349 u22 22),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6848 u101 101),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2912,(R Z7847 u44 44),Z2912,Z2912⟩,Z4164⟩,⟨⟨(R u79 Z645 79),Z5867,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2112,(R (R Z7084 u88 88) u94 94),Z2112,Z2112⟩,(R Z3201 u54 54),(R Z4734 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6203 u82 82) u101 101),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2355,(R (R (R Z7253 u82 82) u98 98) u110 110),Z2355,Z2355⟩,Z3460,(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5193 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1324 90),(R Z6728 u70 70),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u118 Z2781 118),(R Z7702 u94 94),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3847⟩,⟨⟨(R u1 Z414 1),(R Z5404 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1791,(R (R Z6884 u70 70) u82 82),Z1791,Z1791⟩,Z2966,(R Z4312 u22 22)⟩,⟨⟨Z691,(R Z6014 u110 110),Z691,Z691⟩,⟨Z2156,(R (R Z7120 u94 94) u101 101),Z2156,Z2156⟩,(R u127 Z3252 127),Z4756⟩,⟨⟨(R u83 (R Z966 u81 81) 83),(R Z6431 u44 44),(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨Z2454,(R Z7444 u98 98),Z2454,Z2454⟩,Z3579,(R Z4953 u76 76)⟩⟩,⟨⟨⟨Z141,Z5255,Z141,Z141⟩,⟨Z1394,(R Z6783 u98 98),Z1394,Z1394⟩,⟨(R u118 Z2801 118),(R (R Z7755 u98 98) u110 110),(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3884⟩,⟨⟨Z470,Z5503,Z470,Z470⟩,⟨(R Z1893 u38 38),(R (R Z6950 u70 70) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3056 127),(R Z4508 u124 124)⟩,⟨⟨(R u15 Z739 15),(R Z6079 u70 70),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2217,Z7142,Z2217,Z2217⟩,(R u63 (R u32 Z3271 32) 63),(R Z4792 u22 22)⟩,⟨⟨(R u83 Z1006 83),(R (R Z6538 u98 98) u101 101),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨(R u113 Z2528 113),(R (R Z7516 u88 88) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3641,Z5058⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),Z5306,(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1493,(R Z6819 u98 98),Z1493,Z1493⟩,⟨(R u127 Z2850 127),(R Z7791 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4044 u124 124)⟩,⟨⟨(R u15 Z531 15),Z5825,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 Z2064 104),(R (R Z7004 u44 44) u70 70),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u63 Z3138 63),Z4676⟩,⟨⟨Z758,(R Z6140 u101 101),Z758,Z758⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z7211 u82 82) u88 88) u110 110),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3380,Z4886⟩,⟨⟨(R Z1075 u81 81),Z6578,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u113 Z2569 113),(R (R Z7560 u44 44) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3703,(R Z5085 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5177,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,(R (R Z6675 u44 44) u110 110),Z1235,Z1235⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z7678 u44 44) u110 110),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3764⟩,⟨⟨(R u79 Z344 79),(R Z5359 u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6855,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2932 49),(R Z4184 u124 124)⟩,⟨⟨(R u79 Z656 79),(R Z5871 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2134,(R (R Z7091 u88 88) u110 110),Z2134,Z2134⟩,(R u63 Z3233 63),(R Z4739 u76 76)⟩,⟨⟨(R Z887 u22 22),(R (R Z6216 u44 44) u82 82),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2364,(R Z7262 u82 82),Z2364,Z2364⟩,Z3488,(R Z4933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5201 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u90 Z1337 90) u94 94),Z6739,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u118 Z2788 118),(R (R (R Z7723 u44 44) u94 94) u110 110),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3860⟩,⟨⟨(R u65 Z434 65),(R Z5409 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1813 u100 100),(R (R Z6891 u70 70) u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2990 u26 26),Z4368⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z6027,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z2172,(R Z7125 u94 94),Z2172,Z2172⟩,(R u127 Z3257 127),(R Z4768 u22 22)⟩,⟨⟨Z981,(R Z6463 u101 101),Z981,Z981⟩,⟨(R (R Z2479 u40 40) u44 44),Z7458,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3613,(R Z4988 u76 76)⟩⟩,⟨⟨⟨Z173,Z5287,Z173,Z173⟩,⟨Z1404,(R Z6793 u88 88),Z1404,Z1404⟩,⟨(R u63 Z2814 63),(R (R Z7762 u44 44) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3958⟩,⟨⟨(R Z484 u26 26),Z5643,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1977,(R (R Z6971 u70 70) u94 94),Z1977,Z1977⟩,(R u127 Z3063 127),Z4632⟩,⟨⟨(R u79 Z744 79),(R Z6099 u70 70),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2224,Z7162,Z2224,Z2224⟩,(R u127 Z3292 127),(R (R Z4797 u22 22) u124 124)⟩,⟨⟨(R Z1046 u22 22),(R Z6548 u98 98),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u113 Z2534 113),(R (R Z7522 u88 88) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3656,Z5068⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z5310 u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1497 u94 94),Z6826,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2866,(R (R (R Z7808 u44 44) u101 101) u110 110),Z2866,Z2866⟩,(R Z4076 u76 76)⟩,⟨⟨(R u79 Z556 79),Z5839,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z7028 u44 44) u70 70),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u127 Z3153 127),Z4692⟩,⟨⟨(R u15 Z762 15),(R Z6152 u44 44),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2301,(R (R Z7228 u82 82) u98 98),Z2301,Z2301⟩,Z3397,Z4898⟩,⟨⟨(R Z1153 u31 31),Z6590,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u113 Z2622 113),(R (R Z7633 u94 94) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3718,Z5099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5185 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1265 90),(R Z6688 u44 44),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2717 49),(R Z7684 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3808⟩,⟨⟨Z356,(R Z5390 u22 22),Z356,Z356⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6871,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2947 113),(R Z4284 u22 22)⟩,⟨⟨(R u79 Z660 79),(R Z5962 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2142,(R Z7108 u98 98),Z2142,Z2142⟩,(R u63 Z3238 63),(R Z4746 u76 76)⟩,⟨⟨(R u83 Z950 83),(R Z6231 u82 82),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7282 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3496,(R (R Z4937 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5206 u22 22) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1364 u31 31),Z6747,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u118 Z2792 118),(R (R Z7733 u98 98) u101 101),(R u118 Z2792 118),(R u118 Z2792 118)⟩,Z3866⟩,⟨⟨(R u65 Z446 65),(R Z5414 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u36 Z1821 36),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u90 Z3001 90),Z4456⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R Z6043 u70 70),(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R Z2186 u98 98),(R Z7131 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u127 Z3263 127),Z4779⟩,⟨⟨Z985,(R (R Z6494 u94 94) u98 98),Z985,Z985⟩,⟨(R u49 Z2510 49),(R Z7489 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3617,(R Z5031 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5295,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1414,(R Z6797 u88 88),Z1414,Z1414⟩,⟨(R u63 Z2826 63),(R (R Z7772 u101 101) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z3988 u22 22)⟩,⟨⟨(R u90 Z502 90),Z5692,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z2001 u40 40),(R Z6981 u70 70),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3092 u44 44),Z4648⟩,⟨⟨(R u79 Z748 79),(R Z6128 u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2238,(R Z7167 u110 110),Z2238,Z2238⟩,Z3317,Z4807⟩,⟨⟨Z1053,(R (R Z6555 u98 98) u110 110),Z1053,Z1053⟩,⟨Z2541,(R (R (R Z7527 u88 88) u98 98) u110 110),Z2541,Z2541⟩,Z3668,Z5072⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5315 u22 22),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1510,(R (R Z6835 u94 94) u110 110),Z1510,Z1510⟩,⟨(R Z2884 u40 40),(R (R Z7833 u44 44) u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩,(R Z4104 u76 76)⟩,⟨⟨(R Z588 u44 44),(R Z5848 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z2084,(R (R Z7043 u82 82) u98 98),Z2084,Z2084⟩,(R u127 Z3164 127),Z4708⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6168,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z7235 u82 82),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,Z3418,(R Z4908 u76 76)⟩,⟨⟨(R u83 Z1168 83),(R Z6608 u101 101),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨(R u113 (R u83 Z2633 83) 113),(R Z7642 u94 94),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,Z3735,Z5130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5189,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1280,(R Z6713 u70 70),Z1280,Z1280⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7694 u94 94) u98 98),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3829⟩,⟨⟨(R Z379 u40 40),(R Z5398 u22 22),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u36 Z1770 36),(R Z6877 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u113 Z2956 113),(R Z4301 u22 22)⟩,⟨⟨Z686,Z5994,Z686,Z686⟩,⟨Z2146,Z7115,Z2146,Z2146⟩,(R u63 (R Z3247 u31 31) 63),(R Z4750 u76 76)⟩,⟨⟨(R u83 Z961 83),(R (R Z6364 u88 88) u98 98),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7289 u82 82) u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3561,(R (R Z4948 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5221,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u83 Z1376 83),(R (R Z6754 u82 82) u98 98),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z7740 u98 98),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3879⟩,⟨⟨(R u65 Z452 65),Z5440,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R Z6936 u70 70) u98 98),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,Z3018,Z4484⟩,⟨⟨(R u15 Z732 15),(R (R Z6062 u70 70) u98 98),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2203,(R Z7136 u98 98),Z2203,Z2203⟩,(R u63 Z3267 63),(R Z4784 u22 22)⟩,⟨⟨Z989,(R Z6512 u94 94),Z989,Z989⟩,⟨(R u49 Z2524 49),(R (R Z7507 u44 44) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3632,(R Z5047 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5302,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,(R Z6803 u88 88),Z1452,Z1452⟩,⟨(R u127 Z2841 127),Z7784,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4028⟩,⟨⟨(R Z507 u76 76),(R Z5707 u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z2029 u101 101),(R (R (R Z6993 u70 70) u98 98) u101 101),(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R Z3097 u44 44),Z4660⟩,⟨⟨(R u79 Z753 79),Z6134,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R Z7204 u82 82) u88 88) u94 94),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3372,Z4835⟩,⟨⟨(R Z1070 u81 81),(R Z6567 u98 98),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u49 Z2549 49),(R (R Z7535 u88 88) u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3686,(R Z5081 u22 22)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5324 u22 22),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6843 u44 44) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u104 Z2891 104),(R Z7839 u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩,(R Z4120 u76 76)⟩,⟨⟨Z618,Z5859,Z618,Z618⟩,⟨Z2105,(R Z7052 u82 82),Z2105,Z2105⟩,Z3177,(R Z4724 u124 124)⟩,⟨⟨(R u79 Z788 79),(R (R Z6194 u82 82) u98 98),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2349,(R (R Z7248 u82 82) u98 98),Z2349,Z2349⟩,Z3439,(R (R Z4919 u76 76) u124 124)⟩,⟨⟨Z1189,(R Z6619 u101 101),Z1189,Z1189⟩,⟨Z2647,(R (R Z7648 u98 98) u110 110),Z2647,Z2647⟩,Z3746,(R Z5136 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19422 ok19422)
