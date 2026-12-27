import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s37354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 8707628891700623392780) (lf 57349)) (node (lf 1826971) (lf 702640708586242064) (lf 111063023288394) (lf 1826971)) (node (lf 127008023109831) (lf 1135009369001033786) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 1004411580500721714) (lf 7584210991) (lf 7584210991))) (node (node (lf 1677860873) (lf 3178869) (lf 882806691967041556) (lf 1677860873)) (node (lf 8633913991695816810658) (lf 98962489376792) (lf 1062964968028962898) (lf 8633913991695816810658)) (node (lf 16107815112) (lf 105012487553032) (lf 16107815112) (lf 16107815112)) (node (lf 139104933028069) (lf 1099000917779185732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 878304192388087836) (lf 14765457444) (lf 9346855575561)) (node (lf 8929061901273753084066) (lf 900805693824106524) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 120410684874907) (lf 120955675074572) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 6124985639985762959368) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 102265520750650) (lf 8707773021182350671910) (lf 14429905047)) (node (lf 4094124085) (lf 6863008546213539004462) (lf 4094124085) (lf 4094124085)) (node (lf 1892455) (lf 14764728356) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 1062924286098374664) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597575) (lf 3359055) (lf 1062926485121630220) (lf 1597575)) (node (lf 6509830161) (lf 774698306382430224) (lf 1062957271447273532) (lf 6509830161)) (node (lf 1646791) (lf 981897974504865868) (lf 1646791) (lf 1646791)) (node (lf 13577380161132323242088) (lf 14966784060) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 3506557) (lf 9002902902068126203924) (lf 5033517067)) (node (lf 11068532865973856010252) (lf 138546787221528) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 102157552558725185994768402) (lf 891787499385962504) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 122610312101962) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319057) (lf 878304193461829676) (lf 1062957271447273508) (lf 1319057)) (node (lf 134702591025331) (lf 1080949679992864796) (lf 134702591025331) (lf 134702591025331)) (node (lf 794719) (lf 860285395295158292) (lf 794719) (lf 794719)) (node (lf 909407) (lf 882780298319003656) (lf 909407) (lf 909407))) (node (node (lf 14698127515) (lf 109964249792584) (lf 7453367404769078444074) (lf 14698127515)) (node (lf 68723570810909) (lf 837768493180338228) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642313) (lf 105014501015590) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 990907375869902856) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 1062970467734618124) (lf 4630683653)) (node (lf 30239724199943) (lf 9298059812248247402512) (lf 8707755023276515573828) (lf 30239724199943)) (node (lf 99740291179273090748661770) (lf 138546787385420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679219) (lf 107758515421244) (lf 7852679219) (lf 7852679219))) (node (node (lf 42334217805837) (lf 107212048007184) (lf 101166210138148) (lf 42334217805837)) (node (lf 16040452263) (lf 6641602571436743295004) (lf 16040452263) (lf 16040452263)) (node (lf 1531287650685190164) (lf 1098983321566609416) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712130745) (lf 1062964968028889170) (lf 16712130745) (lf 16712130745))) (node (node (lf 7748434236364146507923) (lf 1135014320024813612) (lf 129757136912420) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 819749696624312364) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 105013293416468) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 747672311913824264) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 963883583041880142) (lf 97863514685490) (lf 86322065875085)) (node (lf 680003) (lf 981883680853753908) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 1062954526560845862) (lf 16846250155) (lf 16846250155)) (node (lf 3440943) (lf 666609717644263436) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 1098959680723779604) (lf 4765048839)) (node (lf 162734700544036) (lf 85767007469592) (lf 120959567462470) (lf 162734700544036)) (node (lf 1495254455082893324) (lf 1135043453861691476) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2007157) (lf 134155384815676) (lf 2007157) (lf 2007157))) (node (node (lf 774704907479523460) (lf 109964249595928) (lf 1098971775351734308) (lf 774704907479523460)) (node (lf 32439284441139) (lf 810733699934355484) (lf 32439284441139) (lf 32439284441139)) (node (lf 16644751560) (lf 101164465774604) (lf 16644751560) (lf 16644751560)) (node (lf 16846315707) (lf 1099008066416705644) (lf 16846315707) (lf 16846315707))) (node (node (lf 810733704834072708) (lf 107214464090164) (lf 882806693175001126) (lf 810733704834072708)) (node (lf 16644513972) (lf 1135001672419475500) (lf 16644513972) (lf 16644513972)) (node (lf 8929278100447367282850) (lf 14966784036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 9002812823478508863496) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 117660831187030) (lf 108863999754300) (lf 778273)) (node (lf 1026930679425286276) (lf 1080963973644025910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091627) (lf 945860936517435434) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277117) (lf 6272640659568023879692) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 90119) (lf 3260743) (lf 882806691430170636) (lf 90119)) (node (lf 1564815) (lf 79171279847440) (lf 1062964973129269330) (lf 1564815)) (node (lf 8486466157489772093634) (lf 109957605851208) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194343) (lf 945860937054306354) (lf 16175194343) (lf 16175194343))) (node (node (lf 79174032212100) (lf 3342709) (lf 1098979474081218580) (lf 79174032212100)) (node (lf 1417261) (lf 100062001020952) (lf 134155183489128) (lf 1417261)) (node (lf 131955221397648) (lf 1004393985495842824) (lf 131955221397648) (lf 131955221397648)) (node (lf 1135043461982863588) (lf 1004418178912763974) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784716) (lf 981874339434151964) (lf 108856349261860) (lf 1224996691971784716)) (node (lf 1482805) (lf 981870486714155036) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 122604942589964) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975724) (lf 666607515668217864) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330320810210796666888) (lf 102265520914490) (lf 120957419978790) (lf 10330320810210796666888)) (node (lf 33539064504365) (lf 900815589428756526) (lf 33539064504365) (lf 33539064504365)) (node (lf 6912794663) (lf 14966128676) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 990899679288393736) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3539279) (lf 882782499758440460) (lf 1335443)) (node (lf 303139) (lf 6862999522521609830416) (lf 111057654333500) (lf 303139)) (node (lf 13490495625) (lf 6443139148) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200723048) (lf 108863999959110) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624254603) (lf 3408255) (lf 8707773011286746021908) (lf 13624254603)) (node (lf 15906218125) (lf 1135020364117164056) (lf 15906218125) (lf 15906218125)) (node (lf 133605361377491) (lf 1004413776705437704) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 1062960575552520266) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 107213927055404) (lf 1062958370958917668) (lf 3422724115)) (node (lf 134152768102578) (lf 9298275991627431346204) (lf 134152768102578) (lf 134152768102578)) (node (lf 1827035) (lf 882810540257738772) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 120955406155784) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 5637767203) (lf 8707755008982864412714) (lf 14698111115)) (node (lf 1564855) (lf 8043681235024925491252) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820872) (lf 1004410480183771174) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227941) (lf 120955406712840) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 747678904554389524) (lf 13221568645)) (node (lf 127005338427527) (lf 1080943082922934288) (lf 909834883848290372) (lf 127005338427527)) (node (lf 120410416439435) (lf 113256140800078) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332403) (lf 111057050353724) (lf 8255332403) (lf 8255332403))) (node (node (lf 81000834017453136196747268) (lf 89619862126608) (lf 909818389160312868) (lf 81000834017453136196747268)) (node (lf 8781505959233624260750) (lf 774704903452196892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134471) (lf 666609717040283660) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 14967079016) (lf 17249018041) (lf 17249018041))) (node (node (lf 29139004497941) (lf 107214061273134) (lf 1099008059235991588) (lf 29139004497941)) (node (lf 135801968418967) (lf 837764095133827116) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990885) (lf 1062930883168428052) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 765686707470549000) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 1080977173353726030) (lf 7748515314347014651954) (lf 121506840682645)) (node (lf 1728707) (lf 1080962874132398132) (lf 1728707) (lf 1728707)) (node (lf 68726792478797) (lf 1099000915765919782) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227955) (lf 765688905285795852) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 990883187419037716) (lf 13355786375)) (node (lf 90067113590792198824411146) (lf 1080949679992307736) (lf 945866979402203210) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 1117012562409160794) (lf 13893198023) (lf 13893198023)) (node (lf 66528305913909) (lf 1004413780731969604) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301985295) (lf 13086916632) (lf 891810587452260388) (lf 5301985295)) (node (lf 63225878437907) (lf 9297969746852769595420) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626072694859) (lf 122604942229516) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 6272523563778688778248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 810733704834072708) (lf 900827140072210486) (lf 882796790993616934) (lf 810733704834072708)) (node (lf 32439015923739) (lf 981879282807242796) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 107758515421220) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 909828288926007304) (lf 3260675) (lf 3260675))) (node (node (lf 188431) (lf 119859854442586) (lf 129754720993340) (lf 188431)) (node (lf 56630687899719) (lf 102261024456762) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057823917) (lf 1062954526829281322) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375425) (lf 7231871351402665394188) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 101164465848332) (lf 1106053)) (node (lf 2214830105) (lf 7379400270195359711248) (lf 134155184046196) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 8043744296414825070664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 105015306682418) (lf 16040943791) (lf 16040943791))) (node (node (lf 109960827576454) (lf 3449251) (lf 1062930883168141332) (lf 109960827576454)) (node (lf 33538124898317) (lf 109956263641112) (lf 33538124898317) (lf 33538124898317)) (node (lf 63227757764691) (lf 101164197339144) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135041812513980596) (lf 108858631249990) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187983) (lf 1080971123422527516) (lf 6979813412) (lf 1187983)) (node (lf 29140480991253) (lf 1134992876326453276) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103053766813) (lf 1099000914021089292) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204256988) (lf 7748299118475156291592) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1261025489527668744) (lf 1135009371618508858) (lf 7231925411090868355114) (lf 1261025489527668744)) (node (lf 68723570860061) (lf 95663954755630) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 134153237332004) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 891787499989942280) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3277139) (lf 7748542315054057996300) (lf 872488965)) (node (lf 1368227) (lf 810727104206766096) (lf 14764802108) (lf 1368227)) (node (lf 50033081294923) (lf 117654187327564) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974511) (lf 122609640865874) (lf 1974511) (lf 1974511))) (node (node (lf 13624369291) (lf 109964249595939) (lf 120956212019220) (lf 13624369291)) (node (lf 61026049810471) (lf 138546787287064) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 120959097962504) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 1099000918181838922) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094675) (lf 963877534184423468) (lf 111057654333476) (lf 10403094675)) (node (lf 30239992635415) (lf 7379508371979579588652) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585337444088922144) (lf 1004411578487455764) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056431) (lf 6272640657369000624136) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 119852807847971) (lf 1062942977796407338) (lf 15944730714125)) (node (lf 21475885116) (lf 981883680853688372) (lf 21475885116) (lf 21475885116)) (node (lf 7181262891) (lf 1004413778718703654) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 1098953083654569992) (lf 3424553) (lf 3424553)))) (node (node (node (lf 882786900221427845) (lf 3473761) (lf 81367887282196) (lf 882786900221427845)) (node (lf 1035923583015338118) (lf 963849491537641488) (lf 945863680867319876) (lf 1035923583015338118)) (node (lf 1053955576127045770) (lf 1117005965339394126) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 14764728380) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720901) (lf 1134996725959720976) (lf 101166478606372) (lf 86321394720901)) (node (lf 16174653585) (lf 6641611578635998052380) (lf 16174653585) (lf 16174653585)) (node (lf 14430036119) (lf 122604942032908) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 134155385667700) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801187861) (lf 95668451147822) (lf 990885387650285606) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 900814489917128748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 105014500835364) (lf 1990887) (lf 1990887)) (node (lf 1056889) (lf 990885385637019656) (lf 1056889) (lf 1056889))) (node (node (lf 8117288054694580748428) (lf 119859854393428) (lf 990902980641898546) (lf 8117288054694580748428)) (node (lf 46734412128261) (lf 837769591349788726) (lf 46734412128261) (lf 46734412128261)) (node (lf 68727060930605) (lf 122606955495466) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 882782497342259212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 828760197903564820) (lf 13355901063)) (node (lf 102816082665643) (lf 94563100622872) (lf 1062970471895367754) (lf 102816082665643)) (node (lf 13893165199) (lf 9298276037806919712880) (lf 13893165199) (lf 13893165199)) (node (lf 112434676557187077582389300) (lf 120959433171012) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892722831) (lf 131954482479128) (lf 97863514603556) (lf 13892722831)) (node (lf 102816619602099) (lf 7600896313666168111132) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825607806998102042) (lf 891789698409218060) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020102025499227619436) (lf 7305541231908302716936) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1677910023) (lf 963877534855512118) (lf 7305793449980110340134) (lf 1677910023)) (node (lf 138001260109995) (lf 981879283209945132) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693605) (lf 122608834625572) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 1062950676256882696) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 1135026965952036954) (lf 945863686236028996) (lf 1319067)) (node (lf 98530627489893313900199942) (lf 927843784262795322) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368016167084) (lf 1099000916034355242) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3506497) (lf 8707610877302113878028) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 909804095509331980) (lf 1597573)) (node (lf 2214797329) (lf 6641602564839673528336) (lf 891820483057057852) (lf 2214797329)) (node (lf 57729259986953) (lf 1117002666804510792) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855513644349823500462) (lf 1062972119552196658) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033271307) (lf 3375485) (lf 990899680093700116) (lf 5033271307)) (node (lf 59927477723173) (lf 5637767192) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026216531) (lf 882810539452432392) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 1099000917913403462) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 878300894926897196) (lf 909834881834975268) (lf 10805715085)) (node (lf 64325524299813) (lf 1116978477548601372) (lf 64325524299813) (lf 64325524299813)) (node (lf 138553297944732) (lf 860278798225293332) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 765686706262540296) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 927851487487967304) (lf 120957688053802) (lf 6107389979)) (node (lf 4094009373) (lf 6863008549512073887796) (lf 4094009373) (lf 4094009373)) (node (lf 7584161895) (lf 860285396503117862) (lf 7584161895) (lf 7584161895)) (node (lf 3391773) (lf 990902977823326216) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 9002920912068589207564) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 837748701971038224) (lf 134148204068924) (lf 88255274414894044026257412)) (node (lf 50032947060747) (lf 1080983764853276748) (lf 50032947060747) (lf 50032947060747)) (node (lf 2105585) (lf 129755191378028) (lf 2105585) (lf 2105585))) (node (node (lf 42333143932939) (lf 878301992559493136) (lf 1098959680724336660) (lf 42333143932939)) (node (lf 11745452199) (lf 1135026961187029016) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 74773770788872) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693423836756623464) (lf 115461539561554) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 14161207443) (lf 1080971124496269356) (lf 115455700910116) (lf 14161207443)) (node (lf 101717107957927) (lf 8855247897879028072492) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 945837291984273428) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 7305658325498614562824) (lf 2023647) (lf 2023647))) (node (node (lf 33537050976269) (lf 131954482479180) (lf 101167015985202) (lf 33537050976269)) (node (lf 1597507) (lf 927840484922605620) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 122610311807014) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 828743704692031500) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 945837291111481364) (lf 4764803079)) (node (lf 7046750245) (lf 1134986279256850448) (lf 1062957271447568452) (lf 7046750245)) (node (lf 42336231399437) (lf 131948912312404) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315731) (lf 14966128700) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 107214061027352) (lf 945849385739436068) (lf 702640716170477700)) (node (lf 131953073684624) (lf 783712103512260636) (lf 131953073684624) (lf 131953073684624)) (node (lf 16711868617) (lf 765688908842614796) (lf 16711868617) (lf 16711868617)) (node (lf 16980599019) (lf 134153237332072) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840616371454885892) (lf 837768497676632116) (lf 7453286337776762372134) (lf 83418980840616371454885892)) (node (lf 136351858475188) (lf 981879282807177260) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925315) (lf 105015306240036) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 7231925392399170682888) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489035404) (lf 136352529055828) (lf 120958225285170) (lf 990879889489035404)) (node (lf 97926681115943859833552900) (lf 963870381587398710) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016382146554406048989228) (lf 891817740988891178) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391803) (lf 120955674591244) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1140924423) (lf 3457393) (lf 7453286327881157722132) (lf 1140924423)) (node (lf 129205167038635) (lf 837768490630152216) (lf 9003074068540780544074) (lf 129205167038635)) (node (lf 16174932169) (lf 630578720997998600) (lf 16174932169) (lf 16174932169)) (node (lf 112434676557187076642734132) (lf 122608700686404) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13892706439) (lf 810737553593761820) (lf 107764488110116) (lf 13892706439)) (node (lf 133603213615283) (lf 9150422815860589019164) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139083) (lf 945860934504169484) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 630578721601978376) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 107214598307894) (lf 9002893904764476096550) (lf 12282159251)) (node (lf 1126004372998078634) (lf 6862999539014284247086) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443613413) (lf 115461539381284) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 909801896486076424) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 138549404860512) (lf 1098986073566904388) (lf 1826977)) (node (lf 118211393167559) (lf 963872581281824826) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399366828) (lf 882810542271004722) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3195205) (lf 7231889365801174908940) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 828760197366693900) (lf 90117)) (node (lf 1237135) (lf 774698303697911824) (lf 1062960575082758218) (lf 1237135)) (node (lf 118211393151111) (lf 9298239979323086733370) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960495) (lf 909832140035276850) (lf 7449960495) (lf 7449960495))) (node (node (lf 40133852274697) (lf 3228021) (lf 945857086750343188) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 1080962874132037656) (lf 1098993765584797778) (lf 8633859947400709554314)) (node (lf 13826064528) (lf 74773166325768) (lf 13826064528) (lf 13826064528)) (node (lf 139104933028021) (lf 909835982755938374) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 18143082815497) (lf 900827138327379996) (lf 12348882980) (lf 18143082815497)) (node (lf 8929043885775664726162) (lf 9298059818845317169180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407855771) (lf 122610311593996) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224653533) (lf 6272559592575707807752) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 927848738104918074) (lf 9002920926362240368678) (lf 963870385950048390)) (node (lf 4094124077) (lf 837765193840148526) (lf 4094124077) (lf 4094124077)) (node (lf 7986815079) (lf 14967078948) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 1098953083654209544) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3408207) (lf 7305793435686459179020) (lf 1204363)) (node (lf 794657) (lf 774698307187736592) (lf 108858631045180) (lf 794657)) (node (lf 13490512009) (lf 113256140750924) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323242088) (lf 107764958822468) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9597722763) (lf 3539325) (lf 7748542319452104507412) (lf 9597722763)) (node (lf 11611234445) (lf 113255335444504) (lf 11611234445) (lf 11611234445)) (node (lf 102158438002440724053245970) (lf 1004411577682149384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 111063493050442) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 900814494413422636) (lf 1098986069003108388) (lf 1204243)) (node (lf 134702322573461) (lf 1116978477548699676) (lf 134702322573461) (lf 134702322573461)) (node (lf 778331) (lf 1004400583371014164) (lf 778331) (lf 778331)) (node (lf 14093889000144529899614) (lf 891787497707962376) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 12550627475) (lf 1080973874818842696) (lf 990899681570095146) (lf 12550627475)) (node (lf 68723570745373) (lf 8855274923874838855732) (lf 68723570745373) (lf 68723570745373)) (node (lf 8121098345) (lf 122606687060006) (lf 8121098345) (lf 8121098345)) (node (lf 3490079) (lf 945830695518486536) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 1062926485121990668) (lf 4630814725)) (node (lf 56628540203047) (lf 79170474967056) (lf 9002902928456405270596) (lf 56628540203047)) (node (lf 99740291233316286277107722) (lf 1117024657037197388) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986896979) (lf 122608700391484) (lf 7986896979) (lf 7986896979))) (node (node (lf 80999653353768227677749252) (lf 107212048072720) (lf 91263491948580) (lf 80999653353768227677749252)) (node (lf 16040452239) (lf 6862963500321660567580) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 1098953083654496264) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 1062972121699680338) (lf 17249018101) (lf 17249018101))) (node (node (lf 1220629) (lf 878301994572759086) (lf 134155183489060) (lf 1220629)) (node (lf 135802102669463) (lf 837764093791649836) (lf 135802102669463) (lf 135802102669463)) (node (lf 106994141370981130044981282) (lf 81370840555540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 8707610875103090622472) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 113256140750883) (lf 1098976173398392882) (lf 121506572230805)) (node (lf 1614019) (lf 98962489638964) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 1062940778773078054) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 8707529812508821061644) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 7231871355800711905300) (lf 9597689991)) (node (lf 162734700544008) (lf 927827290380009496) (lf 1062958370959196230) (lf 162734700544008)) (node (lf 1695823) (lf 981902372954128470) (lf 1695823) (lf 1695823)) (node (lf 64329148440629) (lf 1004411581708681284) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1171471) (lf 10939367448) (lf 101167015542820) (lf 1171471)) (node (lf 63225610018867) (lf 810733700471226396) (lf 63225610018867) (lf 63225610018867)) (node (lf 16644751560) (lf 122607895674892) (lf 16644751560) (lf 16644751560)) (node (lf 16846250203) (lf 5460866824533992112136) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 1080971125033140276) (lf 120958628446246) (lf 85771907383428)) (node (lf 1531963) (lf 927836086876094508) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 12818284580) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 101164197052424) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 1080981571400237142) (lf 115461069619260) (lf 221207)) (node (lf 1026930679425286276) (lf 900822185693216826) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507057873069) (lf 120959098241066) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309885) (lf 6567788564747913576460) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 909828289194442764) (lf 155659)) (node (lf 1826959) (lf 6641530507245635469328) (lf 1098993770148298834) (lf 1826959)) (node (lf 7896134315035445444742) (lf 1080973869248512072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 120959098306610) (lf 16175194319) (lf 16175194319))) (node (node (lf 900799099506311300) (lf 3252619) (lf 909808493555843092) (lf 900799099506311300)) (node (lf 33538124898341) (lf 102259682131992) (lf 1099008066215379052) (lf 33538124898341)) (node (lf 16107765904) (lf 860280996443275272) (lf 16107765904) (lf 16107765904)) (node (lf 9298276040563618513076) (lf 120959567388742) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784712) (lf 89620667432988) (lf 111055640952868) (lf 1224996691971784712)) (node (lf 33538661834789) (lf 85768350040092) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675162) (lf 1062954524816015372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 7231790284410349322248) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1261025489527685140) (lf 107214866743354) (lf 1098999266498478118) (lf 1261025489527685140)) (node (lf 68723570860085) (lf 95663954690094) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 129755190755364) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 882780300735184904) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3162451) (lf 9002893890470824935436) (lf 1597587)) (node (lf 319523) (lf 7379508356586416799760) (lf 1062960569982206012) (lf 319523)) (node (lf 13490495625) (lf 136347495596108) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200706664) (lf 122608835559494) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476787339) (lf 3441023) (lf 9002920916466635718676) (lf 11476787339)) (node (lf 129753983303820) (lf 119852807913496) (lf 129753983303820) (lf 129753983303820)) (node (lf 120410953375891) (lf 945860934235734024) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 1062960569982378058) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 927836092177694764) (lf 1098987168514752548) (lf 5570207763)) (node (lf 134152566751380) (lf 6862972516317008347180) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827031) (lf 882786897200971796) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 74773770305544) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 13086916684) (lf 9002920928561263624234) (lf 14698373275)) (node (lf 1564847) (lf 900818887963639860) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 891817740720455718) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 1062970467466182664) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 765693303332306964) (lf 10000375941)) (node (lf 127005875298439) (lf 927820694518611984) (lf 8707773037675025088580) (lf 127005875298439)) (node (lf 129206509461643) (lf 963883576398102606) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 122609103093820) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000834017453136398098436) (lf 107212048171024) (lf 120957419438116) (lf 81000834017453136398098436)) (node (lf 11745468561) (lf 774704904257503260) (lf 11745468561) (lf 11745468561)) (node (lf 16577650899) (lf 1004384090159480844) (lf 16577650899) (lf 16577650899)) (node (lf 1153058410315284664) (lf 129757136912479) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190542357) (lf 107214061338670) (lf 765703200144965670) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 8855274919476792344620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 1062972117538930708) (lf 1876163) (lf 1876163)) (node (lf 1056893) (lf 7231889363602151653384) (lf 1056893) (lf 1056893))) (node (node (lf 121506840682637) (lf 1117005970372755534) (lf 990899682106966066) (lf 121506840682637)) (node (lf 1613893) (lf 1116991671688233012) (lf 1613893) (lf 1613893)) (node (lf 68726792478765) (lf 860285396771553322) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277107) (lf 801717702841630732) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 747678908983590932) (lf 11208351879)) (node (lf 90068884532267570048622626) (lf 1134992876326060056) (lf 8707809069770579001418) (lf 90068884532267570048622626)) (node (lf 16040714443) (lf 1117024657037197408) (lf 16040714443) (lf 16040714443)) (node (lf 68727329169461) (lf 945863680263340100) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956875) (lf 119859854393368) (lf 909824986230177828) (lf 9731956875)) (node (lf 92484965266054652776169490) (lf 6863008536317934354460) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 50033349713947) (lf 882810539720867852) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 828739306377019400) (lf 2072701) (lf 2072701))) (node (node (lf 98966516703364) (lf 107214598144054) (lf 120957419618342) (lf 98966516703364)) (node (lf 11585104750433446281242) (lf 94564443127852) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7047258149) (lf 122608700391460) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 945857085945036808) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 1080983770423492698) (lf 134152767569980) (lf 778263)) (node (lf 47833655336967) (lf 1080966172667117626) (lf 47833655336967) (lf 47833655336967)) (node (lf 139104396091565) (lf 1062942977796333610) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408193) (lf 7453232280287582666764) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1062950676525318156) (lf 1138821)) (node (lf 2214830097) (lf 702640712344371216) (lf 129754720993384) (lf 2214830097)) (node (lf 1646665) (lf 963880277863219272) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 122607492726834) (lf 16040911055) (lf 16040911055))) (node (node (lf 109960827576452) (lf 3506553) (lf 1098959680723976212) (lf 109960827576452)) (node (lf 59927477723179) (lf 109956800512024) (lf 59927477723179) (lf 59927477723179)) (node (lf 47834460741651) (lf 122607895642120) (lf 47834460741651) (lf 47834460741651)) (node (lf 1135043461982748852) (lf 1062958376529264710) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9731940489) (lf 1116999920441557020) (lf 129749620326436) (lf 9731940489)) (node (lf 64324987412517) (lf 927827291588378652) (lf 64324987412517) (lf 64324987412517)) (node (lf 16913244378) (lf 105013292859412) (lf 16913244378) (lf 16913244378)) (node (lf 1056887) (lf 666607518621007880) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 1135014320964337722) (lf 101166478753834) (lf 1269787)) (node (lf 4094074925) (lf 1080959575597514798) (lf 4094074925) (lf 4094074925)) (node (lf 15503777959) (lf 134148203995172) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 8707754990291166740488) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3293523) (lf 990902978091761676) (lf 1409359877)) (node (lf 1400995) (lf 8855247882485865283600) (lf 129757136912444) (lf 1400995)) (node (lf 58829174317131) (lf 1080981565829988428) (lf 58829174317131) (lf 58829174317131)) (node (lf 17248952557) (lf 12819300456) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624500363) (lf 107212047581200) (lf 1062970468271489044) (lf 13624500363)) (node (lf 1360112928808026126) (lf 981902372551442456) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1089990970752647314) (lf 120955406639112) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515496) (lf 120960373481554) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013707411) (lf 981891932693938220) (lf 1062960569982205988) (lf 12013707411)) (node (lf 65424633258023) (lf 810742496027377708) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585337444088922144) (lf 909832138022010900) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056415) (lf 828753600028393480) (lf 2056415) (lf 2056415))) (node (node (lf 18143888187405) (lf 119859854393420) (lf 1098971775352242218) (lf 18143888187405)) (node (lf 175930450870304) (lf 98962489573428) (lf 175930450870304) (lf 175930450870304)) (node (lf 16040960235) (lf 945860936248999974) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 9003074032256896827400) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3490145) (lf 882786895388770324) (lf 1105927)) (node (lf 1035927981061849222) (lf 981863890047156240) (lf 120959433244740) (lf 1035927981061849222)) (node (lf 1053962173196812426) (lf 1135020364117311566) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 14967078972) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293082253) (lf 107212852920344) (lf 93462515236900) (lf 95118293082253)) (node (lf 11678351504) (lf 6862972507520915324956) (lf 11678351504) (lf 11678351504)) (node (lf 16577650839) (lf 860278797688422412) (lf 16577650839) (lf 16577650839)) (node (lf 8255332411) (lf 129755190755432) (lf 8255332411) (lf 8255332411))) (node (node (lf 83417800140907063963435012) (lf 107214061436974) (lf 765703203097755686) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 927836086473424940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 122606686879780) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 765686710423339016) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084564) (lf 10939531348) (lf 909824988243640370) (lf 990879889489084564)) (node (lf 97926090784102505085681668) (lf 837769591886659638) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129722466349) (lf 882810541734133802) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424567) (lf 891789696731217932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 801722101559345172) (lf 13356032135)) (node (lf 96218878664843) (lf 94563637493784) (lf 1098999268914397258) (lf 96218878664843)) (node (lf 16040714383) (lf 105014501302310) (lf 16040714383) (lf 16040714383)) (node (lf 112434676557187077582258228) (lf 122610312052804) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 11745222795) (lf 136352529055768) (lf 1062947375842476068) (lf 11745222795)) (node (lf 100617462112403) (lf 837755298235498524) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510733439179) (lf 1004411577950584844) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619388) (lf 7453115184498247565320) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3691192343) (lf 981884785264377910) (lf 7748515307749944885286) (lf 3691192343)) (node (lf 138001260109979) (lf 1080958476085887020) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564549) (lf 111063492804644) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 1098979473275912200) (lf 3482023) (lf 3482023))) (node (node (lf 1319063) (lf 131952334995552) (lf 120959433900100) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 9298086856935755857978) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080994218402152620) (lf 105015709941810) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3522881) (lf 9002758782482003574796) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 945832893065166860) (lf 1138823)) (node (lf 270361) (lf 6862963493724590800912) (lf 909834881834975292) (lf 270361)) (node (lf 57729259970569) (lf 1135017065582428232) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 1098983324385181746) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 3391869) (lf 882786897804951572) (lf 2885804043)) (node (lf 59926403915789) (lf 117653516156952) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618214931) (lf 882780300131205128) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 945866978798223434) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187981) (lf 819749701120606252) (lf 945863679390810148) (lf 1187981)) (node (lf 64325524299797) (lf 1134992876326518812) (lf 64325524299797) (lf 64325524299797)) (node (lf 138553297944732) (lf 1004393986301149204) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007711) (lf 801715503818375176) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 109956800512035) (lf 93465468174378) (lf 10537361555)) (node (lf 8389107757) (lf 7379535397975390371892) (lf 8389107757) (lf 8389107757)) (node (lf 66527500755017) (lf 1004400584578973734) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490077) (lf 909801898499457032) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 990907376138338316) (lf 2483134469)) (node (lf 1368103) (lf 9297996761853464100880) (lf 1099008059235991612) (lf 1368103)) (node (lf 58829979639883) (lf 1135026961187029068) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 129757338861676) (lf 1990771) (lf 1990771))) (node (node (lf 24740957921293) (lf 837759150552727568) (lf 9003074038853966594068) (lf 24740957921293)) (node (lf 11745452175) (lf 131948912312344) (lf 11745452175) (lf 11745452175)) (node (lf 64327135158293) (lf 1062954524547579912) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693423836756607080) (lf 115455701016658) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12013756563) (lf 1116987276527599660) (lf 1062964968028782628) (lf 12013756563)) (node (lf 101717107957911) (lf 9297969755648862617644) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 1004418175557320724) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 7453232278088559411208) (lf 2023615) (lf 2023615))) (node (node (lf 10477894764999764770828) (lf 136352529055820) (lf 1098979476094484530) (lf 10477894764999764770828)) (node (lf 565315) (lf 8043708256622689763380) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 105014501376038) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 666609714691473420) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 120956211462164) (lf 2617368583)) (node (lf 7046750217) (lf 774704900767711256) (lf 1098986069003403332) (lf 7046750217)) (node (lf 59928551710733) (lf 136347495694420) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 129755190755388) (lf 16846315699) (lf 16846315699))) (node (node (lf 774698310208405636) (lf 107214463729688) (lf 120957687906340) (lf 774698310208405636)) (node (lf 16107552912) (lf 6715425576528734748700) (lf 16107552912) (lf 16107552912)) (node (lf 16644751560) (lf 860285394758287372) (lf 16644751560) (lf 16644751560)) (node (lf 16980599003) (lf 134148204068959) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840616371656237060) (lf 878304193998700596) (lf 990889785696862246) (lf 83418980840616371656237060)) (node (lf 136351858475188) (lf 94564443062316) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925283) (lf 122607492284452) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 7453286321284087955464) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 981902377450422358) (lf 1098999267303784498) (lf 270363)) (node (lf 125907571875973) (lf 100062001201206) (lf 125907571875973) (lf 125907571875973)) (node (lf 110016824881924623630434348) (lf 1004411579963850794) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3522875) (lf 76972793561100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1677795335) (lf 3482023) (lf 801722104512135188) (lf 1677795335)) (node (lf 129205167055019) (lf 900818886352863256) (lf 120960372768850) (lf 129205167055019)) (node (lf 13893181585) (lf 1004379691844468744) (lf 13893181585) (lf 13893181585)) (node (lf 139104933028083) (lf 1062957277017636932) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 819744752848519196) (lf 108863999754276) (lf 13892968591)) (node (lf 102816619585683) (lf 9297996768450533867548) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733373595) (lf 945832893937762316) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 8707493781512778776584) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 1080971125167358006) (lf 891803992664358950) (lf 14429642899)) (node (lf 1126004372998078618) (lf 7379508373079091216430) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676933) (lf 115455096930340) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 945830694041911304) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 138551552344160) (lf 108864000032838) (lf 1269911)) (node (lf 127007486189767) (lf 981886979791339578) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 882803389875388466) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 7305676342096147333132) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 7453286323483111211020) (lf 155653)) (node (lf 1564823) (lf 810727101253746704) (lf 120960373424210) (lf 1564823)) (node (lf 127007486173319) (lf 9298276008120105762874) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449731119) (lf 909824987639660594) (lf 7449731119) (lf 7449731119))) (node (node (lf 4899086345) (lf 3277173) (lf 120958628298772) (lf 4899086345)) (node (lf 8633913990596238000266) (lf 1135006070465789976) (lf 9003074072938827055186) (lf 8633913990596238000266)) (node (lf 131955221397648) (lf 122604673597448) (lf 131955221397648) (lf 131955221397648)) (node (lf 136905641205941) (lf 1004413780866187334) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10035172900632860393480) (lf 927848736091652124) (lf 129754720993316) (lf 10035172900632860393480)) (node (lf 8929061900174174208146) (lf 85767544733724) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407790235) (lf 105012756545548) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104664527069) (lf 6567707497755597504520) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13745439023113) (lf 963877535123947578) (lf 945847188192903206) (lf 13745439023113)) (node (lf 4094124061) (lf 9150422825756193669166) (lf 4094124061) (lf 4094124061)) (node (lf 7047274567) (lf 12818645028) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 7453367386077380771848) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3457359) (lf 7453367388276404027404) (lf 1335435)) (node (lf 10805813393) (lf 9297933711458680799248) (lf 945866977925742652) (lf 10805813393)) (node (lf 13490512009) (lf 117653516222540) (lf 13490512009) (lf 13490512009)) (node (lf 1657386792662171752) (lf 107764488331332) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403029131) (lf 3359103) (lf 990902978628632596) (lf 10403029131)) (node (lf 15906218155) (lf 963883575726948376) (lf 15906218155) (lf 15906218155)) (node (lf 102158438020455122562727954) (lf 909832137216704520) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 111057654505546) (lf 16577880279) (lf 16577880279))) (node (node (lf 1543675923) (lf 900827139401121836) (lf 120959567183908) (lf 1543675923)) (node (lf 134702591025301) (lf 1134992876326617116) (lf 134702591025301) (lf 134702591025301)) (node (lf 778327) (lf 122607895740436) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 909801896485879816) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 1117002671837872200) (lf 882798992432857130) (lf 14698111123)) (node (lf 95509714816837451367415836) (lf 9297996781644673400884) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7584161865) (lf 882810541465698342) (lf 7584161865) (lf 7584161865)) (node (lf 3522847) (lf 8707809033486695284744) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 1098955282677825548) (lf 9463472261)) (node (lf 100617059360903) (lf 963849490866470928) (lf 7748542345840383574084) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 1135039055815114828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 108858027065404) (lf 7986896947) (lf 7986896947))) (node (node (lf 81000834017446539126980612) (lf 963877532305375248) (lf 882796790993436708) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 7379472334386467536924) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672278) (lf 1099000913752653832) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283577) (lf 1099000918718709842) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46730922074131) (lf 878304193596047406) (lf 129749620686884) (lf 46730922074131)) (node (lf 100617327796375) (lf 7600896322462261133356) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892581) (lf 122605479460884) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 9002758780282980319240) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 113260637192270) (lf 7305793456577180106802) (lf 121506572230797)) (node (lf 1630403) (lf 1080962874132299828) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 1062972118746890278) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522863) (lf 9002677717688710758412) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 7453232284685629177876) (lf 10134560903)) (node (lf 1400875) (lf 981870486713761816) (lf 1098987168515031110) (lf 1400875)) (node (lf 12322920488879339945998) (lf 1080981565830070358) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867093) (lf 909834889686761540) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 13086851096) (lf 97860561813540) (lf 3154255887)) (node (lf 63225878454323) (lf 810733701276532764) (lf 63225878454323) (lf 63225878454323)) (node (lf 2031816) (lf 105012756185100) (lf 2031816) (lf 2031816)) (node (lf 16846250171) (lf 630578717038575624) (lf 16846250171) (lf 16846250171))) (node (node (lf 98966516703378) (lf 1135006070465912884) (lf 101166210678822) (lf 98966516703378)) (node (lf 33539064487979) (lf 927836087681400876) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 14965768228) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 882806691161735176) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 1135024766928781398) (lf 14765457468) (lf 221199)) (node (lf 125357547602052) (lf 900822186498523194) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104127639725) (lf 122610311839786) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326269) (lf 828753600296828940) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 945857086213472268) (lf 286739)) (node (lf 8191210140627507527822) (lf 6715317483540607893520) (lf 14765457512) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 1117002666804346952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194287) (lf 120958225211442) (lf 16175194287) (lf 16175194287))) (node (node (lf 900799099506311300) (lf 3375481) (lf 945837291111677972) (lf 900799099506311300)) (node (lf 24741897609229) (lf 102261024309272) (lf 1099008059235991656) (lf 24741897609229)) (node (lf 1728595) (lf 860285394489851912) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 122610312069190) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971768328) (lf 107212853477404) (lf 115454224334884) (lf 1224996691971768328)) (node (lf 33538661834773) (lf 1080949679992700956) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029609626) (lf 1062926485121916940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 7305577260705321746440) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1261021641035644936) (lf 1080971125435793466) (lf 1062940778773151782) (lf 1261021641035644936)) (node (lf 33539064438813) (lf 1080959575597350958) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911015) (lf 129749620613156) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 8707745983091911983112) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 891789699013197836) (lf 7158066364012550996100)) (node (lf 352291) (lf 810727102864588816) (lf 120960372588604) (lf 352291)) (node (lf 1646729) (lf 138546787287116) (lf 1646729) (lf 1646729)) (node (lf 16175194349) (lf 111063493705802) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624270987) (lf 3473791) (lf 990907376675209236) (lf 13624270987)) (node (lf 1433647) (lf 6443139096) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 945830694914506760) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 1062972121162809418) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 927848737165393964) (lf 945866977925742628) (lf 5570453523)) (node (lf 134152768102548) (lf 783720899605282860) (lf 134152768102548) (lf 134152768102548)) (node (lf 1827023) (lf 1004410478975811604) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 1062924286098178056) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 117653516156963) (lf 945849387216158762) (lf 8043618171440365453450)) (node (lf 8657543201) (lf 9298059832039456702516) (lf 8657543201) (lf 8657543201)) (node (lf 7315742795) (lf 1004411579695415334) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 1098999264485212168) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 801722100888141844) (lf 13221601413)) (node (lf 819750800901554310) (lf 79171280338960) (lf 9002920942854914785348) (lf 819750800901554310)) (node (lf 1053962173398212802) (lf 981897974907617358) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 115455096930364) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720907) (lf 1080971122617221136) (lf 1062940778772611108) (lf 86321394720907)) (node (lf 16174669997) (lf 8855211860285916020764) (lf 16174669997) (lf 16174669997)) (node (lf 14430134423) (lf 105012755988492) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 129757339156588) (lf 2056315) (lf 2056315))) (node (node (lf 46730922074117) (lf 963877534318641198) (lf 7231889380094826070054) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 9297996777246626889772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 1098983322371915796) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 7305676339897124077576) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 1135020368882270286) (lf 882803390479368242) (lf 121506572181645)) (node (lf 46734412161093) (lf 1135006070466150452) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722662989) (lf 1004400584847409194) (lf 62129722662989) (lf 62129722662989)) (node (lf 3309875) (lf 101164465291276) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 8707610881700160389140) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 810742494416699416) (lf 9002956974950468698186) (lf 90068884478223274941366282)) (node (lf 13893197967) (lf 1135039055815114848) (lf 13893197967) (lf 13893197967)) (node (lf 64328208916533) (lf 1004418178778546244) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 9731956871) (lf 10939531288) (lf 945853783786012708) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 819740899725983772) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12765696389844703002650) (lf 882782499154460684) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 68727732084845) (lf 630578718649188360) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 927848737836482614) (lf 91266444918822) (lf 1237015)) (node (lf 11585104750433446215706) (lf 1080958476085788716) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7852630117) (lf 108864469516324) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 120958628200456) (lf 3293443) (lf 3293443))) (node (node (lf 778255) (lf 1117012567442522202) (lf 891820490707484740) (lf 778255)) (node (lf 47834057990151) (lf 1116994970222952506) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104127590573) (lf 1062972119015325738) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440961) (lf 990883186882166796) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1098979473544347660) (lf 1204357)) (node (lf 270365) (lf 702640713149677584) (lf 134152767570024) (lf 270365)) (node (lf 57729259987013) (lf 981894676372734024) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 1062954527366152242) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 3539321) (lf 7305793440084505690132) (lf 1138699)) (node (lf 59926403964941) (lf 109957605818392) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026200147) (lf 105012487749640) (lf 63228026200147) (lf 63228026200147)) (node (lf 2023543) (lf 1062958370959122502) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 1134996726765027356) (lf 134148203708452) (lf 9731940489)) (node (lf 64324987412501) (lf 85768350105628) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832844956) (lf 81370236092436) (lf 14832844956) (lf 14832844956)) (node (lf 1056879) (lf 8707529810309797806088) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 109956263641123) (lf 101166479114282) (lf 3959660571)) (node (lf 4094074909) (lf 1116988373153349678) (lf 4094074909) (lf 4094074909)) (node (lf 1108016365720617126) (lf 134155384815652) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473689) (lf 9002902895471056437256) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483101701) (lf 3342675) (lf 909804097522712588) (lf 2483101701)) (node (lf 1466531) (lf 9297969740255699828752) (lf 134155183489084) (lf 1466531)) (node (lf 43435877294091) (lf 1135024762163740748) (lf 43435877294091) (lf 43435877294091)) (node (lf 17248952557) (lf 12348883039) (lf 17248952557) (lf 17248952557))) (node (node (lf 7453250302387237781643) (lf 878287698908119056) (lf 1098999265290518548) (lf 7453250302387237781643)) (node (lf 1360147563759878158) (lf 117654187327512) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 8929206034056095482002) (lf 122610311561224) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756623476) (lf 120960372695122) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14161191059) (lf 94568939520044) (lf 1098989367538040868) (lf 14161191059)) (node (lf 1396180759362289686) (lf 810742496564248620) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1585337444088922144) (lf 909808494965243924) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 747672308961034248) (lf 2056383) (lf 2056383))) (node (node (lf 33537319477269) (lf 10939531340) (lf 101167015624754) (lf 33537319477269)) (node (lf 175930450870304) (lf 1080962874132234292) (lf 175930450870304) (lf 175930450870304)) (node (lf 16846266603) (lf 1004418176765280294) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 666609713080860684) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 891794094777729044) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1080943082923098128) (lf 1062970471492714564) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 117654187327572) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 12818645052) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049477) (lf 94568939094040) (lf 882798990016725028) (lf 95118293049477)) (node (lf 16107552940) (lf 7600842270470639566876) (lf 16107552940) (lf 16107552940)) (node (lf 118211661586583) (lf 1004393985764278284) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 129749620686943) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371656237074) (lf 1080971124630487086) (lf 8707628905994274553894) (lf 83418980840616371656237074)) (node (lf 136901614297269) (lf 94563637755948) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892515) (lf 105014769303588) (lf 1892515) (lf 1892515)) (node (lf 1056881) (lf 8707628889501600137224) (lf 1056881) (lf 1056881))) (node (node (lf 990879889489084556) (lf 13087014996) (lf 8707773027779420438578) (lf 990879889489084556)) (node (lf 97926681079912863791333380) (lf 837769592691966006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792233005) (lf 882798991828877354) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506487) (lf 909804095509135372) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7231925398996240449556) (lf 7305658333200028598407)) (node (lf 129204361732267) (lf 94564442800152) (lf 1062960569982451786) (lf 129204361732267)) (node (lf 113813078204559) (lf 107764958093380) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434528969722038816768052) (lf 107764958167108) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892706443) (lf 774708756574732316) (lf 1098976173398310948) (lf 13892706443)) (node (lf 133602945179827) (lf 837755299040804892) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139091) (lf 909832137485139980) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227553852) (lf 7748263089678137262088) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5838675991) (lf 981891933365026870) (lf 882796793409601574) (lf 5838675991)) (node (lf 138001260044443) (lf 1116987273641721900) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564517) (lf 111057050353700) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 882780298319200264) (lf 3383707) (lf 3383707))) (node (node (lf 1319055) (lf 131954482479200) (lf 107764488405060) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 102261024522298) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135039063399415980) (lf 122607895986226) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3547567) (lf 828755799320117260) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 120955674787852) (lf 1204359)) (node (lf 6509830169) (lf 7379472327789397770256) (lf 120959432949820) (lf 6509830169)) (node (lf 13490512069) (lf 113255335444556) (lf 13490512069) (lf 13490512069)) (node (lf 62129856946281) (lf 1099000916571226162) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033287691) (lf 3416479) (lf 8707745989688981749780) (lf 5033287691)) (node (lf 59927477723149) (lf 119852807847960) (lf 59927477723149) (lf 59927477723149)) (node (lf 63227757748243) (lf 1004410478170505224) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 1004418179181199434) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805715081) (lf 837764099630121004) (lf 120959432949796) (lf 10805715081)) (node (lf 64324987297813) (lf 963856088607408156) (lf 64324987297813) (lf 64324987297813)) (node (lf 16913244316) (lf 860280997248581652) (lf 16913244316) (lf 16913244316)) (node (lf 974959) (lf 101164196855816) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 963880284506996808) (lf 1062942977796046890) (lf 10537361547)) (node (lf 8389107741) (lf 837768491838160948) (lf 8389107741) (lf 8389107741)) (node (lf 8121032807) (lf 105015709843494) (lf 8121032807) (lf 8121032807)) (node (lf 3522845) (lf 8707773004689676255240) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 945832894541742092) (lf 4630618117)) (node (lf 3691372583) (lf 900799095412162576) (lf 7453376426261984362564) (lf 3691372583)) (node (lf 99740291233317385855918146) (lf 131948912312396) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255348851) (lf 134153237889140) (lf 8255348851) (lf 8255348851))) (node (node (lf 42333143965709) (lf 878304191582781456) (lf 765703198936973348) (lf 42333143965709)) (node (lf 16040452267) (lf 136347495694360) (lf 16040452267) (lf 16040452267)) (node (lf 64327135043605) (lf 1062924286098661384) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130805) (lf 122609640210514) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161240211) (lf 1116999921515298860) (lf 1098993765584617508) (lf 14161240211)) (node (lf 135802102669491) (lf 6863008545114027376684) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 120956211945492) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 7748380183268449107976) (lf 1958111) (lf 1958111))) (node (node (lf 10478020867438799962132) (lf 138549404860492) (lf 882803388063383602) (lf 10478020867438799962132)) (node (lf 581699) (lf 927840485727911988) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 91266445205542) (lf 16040943787) (lf 16040943787)) (node (lf 3391789) (lf 7231790286609372577804) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3228003) (lf 81370840072212) (lf 4764852231)) (node (lf 7046733833) (lf 837755296490422296) (lf 9003074065242245660740) (lf 7046733833)) (node (lf 59928551661581) (lf 138546787385428) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 129749620613180) (lf 16309182643) (lf 16309182643))) (node (node (lf 774704907479523466) (lf 107214597963800) (lf 93465468026916) (lf 774704907479523466)) (node (lf 16107536528) (lf 6862999529118679597084) (lf 16107536528) (lf 16107536528)) (node (lf 1753288) (lf 801717705861644300) (lf 1753288) (lf 1753288)) (node (lf 16980598971) (lf 134155384815720) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626131) (lf 900827139937992756) (lf 801732000116785190) (lf 99516339626131)) (node (lf 136351858475188) (lf 1080958476085723180) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990851) (lf 12819300388) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 7748434226463977652232) (lf 17249018097) (lf 17249018097))) (node (node (lf 270359) (lf 981902379597906006) (lf 1098976173398753330) (lf 270359)) (node (lf 125357748953282) (lf 100062001266742) (lf 125357748953282) (lf 125357748953282)) (node (lf 110016824868412175078228012) (lf 909832139498405930) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3178813) (lf 1062926485121433612) (lf 3178813) (lf 3178813)))) (node (node (node (lf 40133852209159) (lf 3506545) (lf 9002812830075578630164) (lf 40133852209159)) (node (lf 129204361715851) (lf 98961147199512) (lf 1062970472432238674) (lf 129204361715851)) (node (lf 16174932113) (lf 666607518017028104) (lf 16174932113) (lf 16174932113)) (node (lf 136905641320629) (lf 1062957271447494724) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7600842263877932630150) (lf 878301993364799516) (lf 111063023042596) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 900805692481929244) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139035) (lf 1004418175020449804) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067180253) (lf 9002641686692668473352) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159239) (lf 1135007172595253302) (lf 7748542329347709157414) (lf 12282159239)) (node (lf 1126004372998013082) (lf 810743596881182766) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547845) (lf 122609640030244) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 120955406352392) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 1117024662070427760) (lf 1062958376059502662) (lf 1269903)) (node (lf 127008023060679) (lf 1080966172667281466) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211047) (lf 1004410480989077554) (lf 7584211047) (lf 7584211047)) (node (lf 3260741) (lf 990885385905455116) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 101164465487884) (lf 286725)) (node (lf 1826967) (lf 79169937670160) (lf 115461069799506) (lf 1826967)) (node (lf 127008023044231) (lf 109956800544840) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175194347) (lf 1004413779524010034) (lf 16175194347) (lf 16175194347))) (node (node (lf 4899151881) (lf 3309941) (lf 101165002719252) (lf 4899151881)) (node (lf 8633913991695749628042) (lf 837769590141796376) (lf 129757136912488) (lf 8633913991695749628042)) (node (lf 16107815056) (lf 860278797419986952) (lf 16107815056) (lf 16107815056)) (node (lf 139104664461493) (lf 945864779774967878) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224988445433233416) (lf 963877533110681628) (lf 134152767569956) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 963856087936237596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 76972794044428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 828743704423596040) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330320810210796666888) (lf 981891933633462330) (lf 9002956955159259398182) (lf 10330320810210796666888)) (node (lf 8389107771) (lf 900815588086579246) (lf 8389107771) (lf 8389107771)) (node (lf 7047274535) (lf 6980100132) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 7748515291257270468616) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3490127) (lf 990899679556829196) (lf 1597579)) (node (lf 10805805200) (lf 783705506442493968) (lf 120959835652156) (lf 10805805200)) (node (lf 1646789) (lf 119852807913548) (lf 1646789) (lf 1646789)) (node (lf 1657395039200723052) (lf 122608701341764) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476770955) (lf 3383707) (lf 909808495569223700) (lf 11476770955)) (node (lf 130303739125901) (lf 113256140750872) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020456222074355730) (lf 909801897895477256) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 122609103339594) (lf 16577880247) (lf 16577880247))) (node (node (lf 1812111379) (lf 94568939356204) (lf 108858631045156) (lf 1812111379)) (node (lf 101167217918100) (lf 9298239962830412316700) (lf 101167217918100) (lf 101167217918100)) (node (lf 778319) (lf 122605479100436) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 945830694041714696) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 113262784528460) (lf 891806191687614506) (lf 12550627467)) (node (lf 1564859) (lf 900818887158333492) (lf 1564859) (lf 1564859)) (node (lf 8121032777) (lf 882796792805621798) (lf 8121032777) (lf 8121032777)) (node (lf 3178789) (lf 9002956938666584981512) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 9003074034455920082956) (lf 10000343173)) (node (lf 127005875364007) (lf 79171280273424) (lf 990902981849858116) (lf 127005875364007)) (node (lf 129207314800843) (lf 1135043453861691468) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332435) (lf 122608834625596) (lf 8255332435) (lf 8255332435))) (node (node (lf 81000834017453136398098442) (lf 981891930814890000) (lf 891803990382395428) (lf 81000834017453136398098442)) (node (lf 131403384938639) (lf 7600833263271384809500) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 860268902083624972) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114361) (lf 14764802143) (lf 16712114361) (lf 16712114361))) (node (node (lf 15944596496389) (lf 900827139535339566) (lf 134148204068900) (lf 15944596496389)) (node (lf 135801968418983) (lf 837764094328520748) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 1062954525352886292) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 828755799051681800) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 113262784675918) (lf 7453367409167124955186) (lf 88521223348365)) (node (lf 1663171) (lf 1135006070466052148) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 1098983323579875366) (lf 1941613) (lf 1941613)) (node (lf 3162419) (lf 747674506507878412) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 7748380189865518874644) (lf 11208302727)) (node (lf 32438747504683) (lf 85768349646872) (lf 990907380299087946) (lf 32438747504683)) (node (lf 12322920488879339913230) (lf 1080983764853325914) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867061) (lf 909834883244310596) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301739535) (lf 113262784528408) (lf 882803388063301668) (lf 5301739535)) (node (lf 63225610002451) (lf 8855247889082935050268) (lf 63225610002451) (lf 63225610002451)) (node (lf 1794139) (lf 76972189777932) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 6124949611188743929864) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966046916740) (lf 878304194132918326) (lf 1062950678270148646) (lf 98966046916740)) (node (lf 67624059232299) (lf 9298086849239174463532) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852597349) (lf 107764957872164) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 891813890416492552) (lf 3219847) (lf 3219847))) (node (node (lf 778267) (lf 119857706958938) (lf 12348883004) (lf 778267)) (node (lf 47834058006599) (lf 9298059835337991585850) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091621) (lf 105014769811498) (lf 139104396091621) (lf 139104396091621)) (node (lf 3350935) (lf 747674507984289804) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 120958628233228) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 6862891436130552741904) (lf 129757137535084) (lf 1318945)) (node (lf 8486466154191170060422) (lf 109957605916744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 122610311905330) (lf 16040943823) (lf 16040943823))) (node (node (lf 109960357789828) (lf 3424633) (lf 81370840268820) (lf 109960357789828)) (node (lf 59926403964965) (lf 1135009369000722456) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618231379) (lf 105015709597704) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498612) (lf 108864469794886) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956877) (lf 1080953531236483100) (lf 14764441636) (lf 9731956877)) (node (lf 64325524299827) (lf 1116978477548535836) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956382669815962) (lf 1098983321835044876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703836) (lf 7453151213295266594824) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1261025489527685128) (lf 1116999922454822970) (lf 1098969576328986662) (lf 1261025489527685128)) (node (lf 68723570860077) (lf 927837187193028654) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 129757338239012) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 9002893888271801679880) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3227987) (lf 8707754992490189996044) (lf 1089541)) (node (lf 417827) (lf 810727103401459728) (lf 115455700910140) (lf 417827)) (node (lf 1663051) (lf 981902372551442508) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 122609103994954) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476885643) (lf 3506559) (lf 945837292588253204) (lf 11476885643)) (node (lf 25841409253391) (lf 131948912214040) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 1004418174752014344) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 1098989372571549770) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 963864889196724268) (lf 120959835652132) (lf 10134659219)) (node (lf 1499191) (lf 6862999537914772619308) (lf 1499191) (lf 1499191)) (node (lf 193522637217886) (lf 891794096455729172) (lf 193522637217886) (lf 193522637217886)) (node (lf 2056439) (lf 1098953083654012936) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 117660831105100) (lf 1062970469747884074) (lf 1286173)) (node (lf 21475328032) (lf 98961684267060) (lf 21475328032) (lf 21475328032)) (node (lf 7315742763) (lf 909832139229970470) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 1062924286098735112) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 101165002162196) (lf 13221666949)) (node (lf 1035927981531652258) (lf 1134986279256752144) (lf 990907379896434756) (lf 1035927981531652258)) (node (lf 981897982089117834) (lf 1080977167783559246) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 122609640030268) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049483) (lf 1116999919636250640) (lf 1098969576328445988) (lf 95118293049483)) (node (lf 16174669969) (lf 9297933718055750565916) (lf 16174669969) (lf 16174669969)) (node (lf 16577650887) (lf 76972189581324) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 134155184103540) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801155093) (lf 981891932828155950) (lf 7453250308979743342630) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 900814488574951468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 1099000914557960212) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 7453250292487068925960) (lf 8658034785) (lf 8658034785))) (node (node (lf 720662262378037388) (lf 117660831105108) (lf 9002902918560800620594) (lf 720662262378037388)) (node (lf 55531042086981) (lf 9298239976024551850036) (lf 55531042086981) (lf 55531042086981)) (node (lf 68727060930637) (lf 105015709876266) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326259) (lf 76969840771084) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 9002758786880050085908) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 900814488306286616) (lf 120959835897930) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 1135043453861691488) (lf 16040714439) (lf 16040714439)) (node (lf 112434676557187077582389332) (lf 120959433957444) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745239183) (lf 13087014936) (lf 120958224842788) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 7379535384781250838556) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12765696389844702937114) (lf 1004410478438940684) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 68727329366077) (lf 7231754255613330292744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910035) (lf 107214598209590) (lf 1062940778772791334) (lf 1677910035)) (node (lf 102816351084699) (lf 963864884700430380) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 108858027065380) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 101164197412872) (lf 3318163) (lf 3318163))) (node (node (lf 10551960966120767406094) (lf 1135026963804553306) (lf 909834889216999492) (lf 10551960966120767406094)) (node (lf 98531217821735768226848834) (lf 1135009369000869946) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135039063399416036) (lf 1098983323848310826) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473729) (lf 747674510937079820) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 882782497342455820) (lf 1335429)) (node (lf 6509830173) (lf 9297861653864642740240) (lf 1099008063799459948) (lf 6509830173)) (node (lf 40136939708425) (lf 1080973869248675912) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040714415) (lf 1062947375842844722) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885787659) (lf 3187075) (lf 7453367392674450538516) (lf 2885787659)) (node (lf 33538124849165) (lf 1135017065582231576) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033483997203) (lf 122604673794056) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121147479) (lf 1062972120894373958) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 810742501865848876) (lf 891820483057057828) (lf 10805715085)) (node (lf 33538661720085) (lf 1080949679992766492) (lf 33538661720085) (lf 33538661720085)) (node (lf 138553297944732) (lf 122605478903828) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056863) (lf 9002677715489687502856) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 109964249628744) (lf 1062950678538584106) (lf 6107144219)) (node (lf 8389107765) (lf 1135002771931267118) (lf 8389107765) (lf 8389107765)) (node (lf 62129454243913) (lf 860280998456541222) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490073) (lf 7748542312855034740744) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 8707773006888699510796) (lf 4630585349)) (node (lf 3557138469) (lf 819734303461523472) (lf 129749620686908) (lf 3557138469)) (node (lf 58829979623499) (lf 119853210615884) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974509) (lf 14966784104) (lf 1974509) (lf 1974509))) (node (node (lf 1155085) (lf 878297594512916496) (lf 1062930883168501780) (lf 1155085)) (node (lf 1360147563759845390) (lf 119853210615832) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 64327135158341) (lf 105012488110088) (lf 64327135158341) (lf 64327135158341)) (node (lf 1693419988264583272) (lf 122610312167506) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013723795) (lf 107213927219244) (lf 120960372588580) (lf 12013723795)) (node (lf 1396180759362191382) (lf 810742497369554988) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 843877) (lf 1004413777510744084) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 7231871349203642138632) (lf 2023663) (lf 2023663))) (node (node (lf 33537319477261) (lf 13087014988) (lf 882806693980307506) (lf 33537319477261)) (node (lf 21475885088) (lf 1135006070465986612) (lf 21475885088) (lf 21475885088)) (node (lf 15906726091) (lf 120959098208294) (lf 15906726091) (lf 15906726091)) (node (lf 3260715) (lf 6124985642184786214924) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 909808493555646484) (lf 2617319431)) (node (lf 2617548809) (lf 1116971880478933008) (lf 1098999268511744068) (lf 2617548809)) (node (lf 59928551710789) (lf 119853210615892) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880243) (lf 6980100156) (lf 16577880243) (lf 16577880243))) (node (node (lf 6346382602072256233604) (lf 107213926793240) (lf 891806189405683748) (lf 6346382602072256233604)) (node (lf 131953073684624) (lf 783712102706954268) (lf 131953073684624) (lf 131953073684624)) (node (lf 9076798001593970114710) (lf 860280996711710732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 129757338239080) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980840614172431630340) (lf 1116999921649516590) (lf 7231925408891845099558) (lf 83418980840614172431630340)) (node (lf 12416630964) (lf 963864884029259820) (lf 12416630964) (lf 12416630964)) (node (lf 1990891) (lf 122606955348004) (lf 1990891) (lf 1990891)) (node (lf 1056865) (lf 801715504489578504) (lf 1056865) (lf 1056865))) (node (node (lf 990878240020267148) (lf 131954482479188) (lf 945853785262669874) (lf 990878240020267148)) (node (lf 97926681115941660810297348) (lf 900819987475267638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110016824881924623630630956) (lf 1004410480452206634) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359035) (lf 945832893064970252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3408241) (lf 7305712375291212873748) (lf 1122313)) (node (lf 102815948431499) (lf 95663954444312) (lf 1098989367538286666) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 12818645087) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676543674628493180980) (lf 107759119622212) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11745222791) (lf 878297595318222876) (lf 12348522532) (lf 11745222791)) (node (lf 102816485367955) (lf 8855274910680699322396) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733439131) (lf 909804096918732812) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824900668) (lf 990868892962357256) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 5838921751) (lf 100066497658934) (lf 8707745999584586399782) (lf 5838921751)) (node (lf 855786745484361882) (lf 1135001672419639340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778560549) (lf 122609103093796) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 891787497708158984) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 136352529055840) (lf 1062957276547874884) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 1135009369000935482) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598572) (lf 122607492366386) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178821) (lf 765688906493804556) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 76972793757708) (lf 1335431)) (node (lf 270353) (lf 774698305845559312) (lf 107759119401020) (lf 270353)) (node (lf 13490512069) (lf 963883575726948428) (lf 13490512069) (lf 13490512069)) (node (lf 70926084186217) (lf 12819300412) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885902347) (lf 3441021) (lf 891794097059708948) (lf 2885902347)) (node (lf 11068532865973856059404) (lf 6443073560) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020456222141603906) (lf 891817738707189768) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 120959835824202) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 837764093187670060) (lf 107759119400996) (lf 1187977)) (node (lf 101716973740181) (lf 981870487116922908) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826911) (lf 1004396185324437524) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 74770817515528) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 981894683016511560) (lf 7305793452179133595690) (lf 12550643867)) (node (lf 68723570810925) (lf 837768492375031860) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274569) (lf 122607895887910) (lf 7047274569) (lf 7047274569)) (node (lf 3359007) (lf 9002920909869565952008) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 120955675148300) (lf 2483200005)) (node (lf 6912663591) (lf 900799096754339856) (lf 891820485338775620) (lf 6912663591)) (node (lf 99739700883462732043010058) (lf 136347495694412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852679251) (lf 134155385372788) (lf 7852679251) (lf 7852679251))) (node (node (lf 42334217707533) (lf 900827137522073616) (lf 801731996492808228) (lf 42334217707533)) (node (lf 11745419407) (lf 138546787385368) (lf 11745419407) (lf 11745419407)) (node (lf 1531270608053633044) (lf 1062972116733624328) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905775554745) (lf 1062964973599031378) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 1135001675037114412) (lf 14764802084) (lf 14161436819)) (node (lf 101717107859607) (lf 7896026213243641315372) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 122610311659540) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 990883186613731336) (lf 1958079) (lf 1958079))) (node (node (lf 10478020867438799962124) (lf 113262784577614) (lf 120958224924722) (lf 10478020867438799962124)) (node (lf 614467) (lf 963869282075836468) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 122606687420454) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 7453151215494289850380) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 1062930883167944724) (lf 4764917767)) (node (lf 162730271342600) (lf 900805692213133336) (lf 909835983359918150) (lf 162730271342600)) (node (lf 1495237412451287052) (lf 1135039055815114836) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224480056519836713138) (lf 129757338239036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907278172292) (lf 107214866432024) (lf 1062942977795899428) (lf 774704907278172292)) (node (lf 1466419) (lf 7379508363183486566428) (lf 1466419) (lf 1466419)) (node (lf 2031830) (lf 105015709630476) (lf 2031830) (lf 2031830)) (node (lf 16846315739) (lf 1099008064269221996) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626117) (lf 963877534721294388) (lf 8707664934791293583398) (lf 99516339626117)) (node (lf 16644513974) (lf 1116987273641558060) (lf 16644513974) (lf 16644513974)) (node (lf 1990819) (lf 12348809252) (lf 1990819) (lf 1990819)) (node (lf 141304157634800) (lf 990889783683596296) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 270351) (lf 117658683703382) (lf 107764488110140) (lf 270351)) (node (lf 109964384813188) (lf 981884780768084022) (lf 109964384813188) (lf 109964384813188)) (node (lf 110016824881924623227781164) (lf 909820589593149482) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3244349) (lf 1098955282677268492) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1677795333) (lf 3539313) (lf 101165002358804) (lf 1677795333)) (node (lf 6862972516324592599178) (lf 98961684070424) (lf 1098999269451268178) (lf 6862972516324592599178)) (node (lf 16174882961) (lf 1004384089891045384) (lf 16174882961) (lf 16174882961)) (node (lf 139104664576181) (lf 1098986074036666436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1187857) (lf 837759151358033948) (lf 115461069619236) (lf 1187857)) (node (lf 6863008549520194945170) (lf 900805693018800156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003407855819) (lf 120959097995276) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 666607514057605128) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 900827140340645946) (lf 909818391173873702) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 9297969756748374245422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134156258156740) (lf 14765514788) (lf 134156258156740) (lf 134156258156740)) (node (lf 3375377) (lf 74773770502152) (lf 3375377) (lf 3375377))) (node (node (lf 1564827) (lf 1135043458626453624) (lf 120959836553290) (lf 1564827)) (node (lf 127007083520135) (lf 1116994970223116346) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584211023) (lf 891817741525762098) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 765688909446594572) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p37354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c29853e3870a4f5a9f0c6db0a221c2a258c3c90961419e9f09067097a45ca9f0c4bb096e418a9efc4bb249d4f7625e84bb24a14f6e0d480eb04194f663a7852527aa123c41e883f114e2274425883b0a620774262479d8fea1e729ebc22327754f560cc86d5091e13b29e9c6dd06f12fb65f6911c8a6b148429a43e380920f8a9e8c52b09b54f3e30486070ac14f36427888f9122223a9e5c521042e14c29e4c0d303ad4f1e03393c5808e022293fc2b9050140e622b845d2071495e85a9257097249fa258c65d09614f0e0ce80cf039d4f063ad85eb0e1141be8379187097245e2762cd4f1d8a12e474044b1827e12c29dfc8f30102233a9ded01b1f7612e480b53bb8a421d5c298933f07694ee61c2898ea76f0f1c2e1856094af2af40408a5686f70e9c1bd53b58b5e025c2a1826d10c61eee3f387baa76704d425953b18032008404453af808e058c9d6c01d01114eae29584dea753069c1be53a780ce094a9d2c5290a5612b29d1c5910b1a1d02176c22f05d94e861e4813509614e7e36e837a97db416c25c9136961f2c3c1c28beca66f1d6c99b539d879212c296cc047011d1efe96c87bea737039415b437d874e0df29ccc3a70dba0df29cbc19f03a94e562e180b305094e4e116809704d14e4630a86110ac10f4e1dd83d2a71f08b404b826e95fb28f457e80bb169d4e36819902708ae41029c5c41b0ad20f5a9c4d2d70eed4b161df85b1258a4e0a9c3c45924a94e161d3864f0ca60de29c1c22d014209ba9c0c56f07b11ffe42487fe8f1b21243c6537f90021e3e3f3878e9f5b3e847d684b71f114df67d084bb1f594dee2a785510dd14de62a385490dd11dd62c98774a6ef1cd4398872f048e0d4c10182c8a6eb180407282b4a6e7226c44e8876a6e31d2c1d945338a421d4c299471181a6033c388806b00594cb62b6803526594dbe2b686ef0bb94db62b885af045a025c98e826d25ae1e9a9b5c0e10eb21d029b4c3c50a5a14ac2085367859202b407d8450a6cb028413647c7912e1f1a9b1d3630ba2174c620536396b6173c5bb5361a6c215d42b8925ca6c344842b69122a6bf158433d85eea6bb04fc25a535b806e0f529acc0a9089d4d5e0d0819d089d4d5645387be8377148429981bb26a721343ccc89d0f314d4696c882081c31b6436b856081bb037400980e084a308c4128534f815211423bac2310ee907960f28108a69b1b6c288870ca697065c27753498c0218a29a3c601047a0ada9a2c0a908a54d0e288870ea6831484111933d0a664cfe3f8885390aa214a99ec223076d4cee36a819906d54ce61d386e5266f181c3a053358a520e9c373874087c3013c1f053338cba04fc18141d98c9a158434f868e83af075c0f881d8a6630c5425e812902b14cbe2c4806107e94cb6114932b86320a6411c53298236036a993c1af09ce1bac28d53258dba1d02991c86b0f514c860d78160a63f1d8c3fb531d845200ec14d8238a63716b42ec5311808a4c4298cc22906320a2c11c53178dde176a98ac11f01114c4e08a8088a623045406d530f87aa1774986c7fb10d7222c435530b86324c0e37786768f674c0c3d952fb808a4bea3b5c76b110a19da984c6ad03020d3a983c11f01194c162d285d8901f203c981c8970fed4c0600d801301194bfe40788970f4d4bf600d801325f7045404552f9839a058a97bc573008212f41ec52f58cb61b9c18252f3897604ac0ac52f18aea0c7411c52ef842e4bb60f785310f3e229c42552eb82b21eac3c5c8730f154ba640788970eed4b9e02683e0a5cb05d434b818f0d7205ae3cb88551125059636d850a812705ac00a81648123024c00880908bbf0f1c97245db8bbe14e42ed52e58b8602cc22852e38dca0de2970c5610c32193c3a052df814e0ae414152dd826204bc10652db8a5a185c23b52958526436a388c1c1038e033c106812f25291c3e38787250e214a5611880d9005a07040e39294a55f08d419192ae9017212440543df87860f7a96cc8a710e9200e44b880e8ec71d8c40152cd8266059a003c007000a0c3c966481b90f6206a96bc8970f6505a6011816887cb15ec1f252d5900a20421efc42707bd4b4e00380030b5e09b2418c76b1061219e2c283f28ecf1d9c43352d1826a058a967c02302c54b361b2864105dd1f2e3b587ca900b1d9c40252cb87860f7a964c3c307c54b1e1e183e4a58b11043b787b8a5871774407889710d14b062ee85d9257f1d1c31452bd878615f41f24817826605a23b7c76f102d4aee3e487b591161ed295cc10d256f21443c1c87b0f0517e60bd817f005917d62fc85470be94ad60be817900594ace36d81a10a154ac6072810a8eeb01cc129477383ca1b441b686f50fae229c44c46938c021d4c29180e5044214cc42588510eea1dcc41e878310f213bc084845b0c4d1a3634985490d194abe099865306054ab60f981fb03a94aae8f9845923fd4aa60ce81a108a54a9e953920308ba47ba953c45b08b247da952c45d24354a8e396872b0386072410652a183ea07f40ea529fa4220c64880529da466117480e42fd8462154417e8254a5374a6c94e830f0632438a94ed107061646ea94dd0f7236a0c4c8f552998e5a1cac94bc06b252b01bc1065293809a0f92948c04b02d14a3e9479291006200d47da5291a51e3bfc01d8ee2a51f00cc01c803f1dc9) (ReplayFast.packedGroup 6 0x522636e870ca88b1d2c1c39444a90f04d40b346a58d4a1d02a42c4312907181423254818dc20deca3fc6570e8151f630282b4a8f74aa423b5479807a0322a3bc5c1050d51d6372837ca8e706541c281bea8e30e749b8546f81ca0422a36c24506a21cdc164534990a221e43c1884b26aa039430093492736096c085546b873a4eeaa34c1950da20db2a33c5b9050151963a59463876a1bd444287eaa8c3087c05f9444a8bf020c085545d8efa1e92a0cd4190c4d516e1108083280b14d4a02818ea8b3013496554438eaa510aa2bc7930f0151563d78800a573020c95c5453a56e14d2a28c6d5086213baa27c2750b895136a0f818ea8974ad41a853bb842a4eeaa24c6e70a1d511e02580d8a88b0ed4a158108a88750bc451c87f0c4d1e763ce88a2a883066436a836ca87f0664277543d80ce0942a1dc57b07b950e60d0850ca86f17fc23254358b26103aa19c0e70bfe042c12e8628a86315c414d931d2646177244cc6d10dea1dcc44c9355056918ae0d586e70a19189631587150c4950be10a942d8eaa0ed2a15c7850fe150a63ab83b4a84f1e0c085542590f218a2a11c1bf26a614d2a10c6db0a1921fe3f9887e854303042e982a0a83f1e5c3f8541da7aa0232a0dc5ff0c51506629a941790a621f2a0ac11f0121504e30282b6a703042c9c08628a82320c43fe53fd910a21329edc8530a694f663dd87a4a5734ae429a53d580c6019410653b58eda1e8a9c5c1e9021507960f281bea70f07bc43153818f0e21fa9b6c01b01114d9e2b993f891171b3c445536581ce042a9afc7490a694d6e77f84bb1e5d4d2e09f865d06094cde379856d0de91c460258710858f0eac1635331845a4ed298cc57926bd4bbe29092eea61f0eec987530b8d2e4f620ddc21703754bc61e393668a631d3c29852df8aea4c2a962c3a727f94ac629493daa4ff148c9ea48af88b64e1a456c037271522ae36c93369153028496248a7846249fa44ec3bb2701226e14d936c912f0eec9ad48918b624d92445c5232695219e1de886690f700fc97848558aea4c62424c0412661211611992de85d708bc175426b845a09aa137c22d04dd09b6116826c888b0efc22247f5843e4ac21f7c3bd07dd0fd61de83f488830efc2204269845a09a211cc22904710bbe11782ee87ab0eec1ea43d987760f62251c3c109450fc61de83f087e70ef41f943f7877a0fda24fc3c1093d129e1e084a689430f0425044ef8a4613ba232c52708c91e7e3fa879e8fe71fd43f947db8fea1f6a3e2c7f50f891e1e3fa878683df21540f7479b90aa1e6a40ec8551039209e42a88268fcf2154422478590aa1e123cbc8550f2d003e3f3800e8fcb1f9c3f247af8fce1eba3bec7e70ef91f3e3f387ce8edb21243b6477b90921dea419c849106521e643d8878904b21ec4124837912220da442c89d113520fe44e883e8fb322743ec47bd913a1ef242fc8a710bd1dc64538770907b229c41e4839914e20e2410c8a710411f5e45387d68fa3229c3e8487390e622123f0c8730fc1204e44588128fbf222c3ef477991161de242cc89710b11d8644b87609057225c4154723915a1c8a452c8a90e45218e457872290c322ac391485f914a1c8a2a1c85f0a85217642e854290b7216c2a1485990b2150a3d2c8630a851e8e430854283df1e8c0f747a18f4207ba3cfc7a503dd1dc63cf81ee801f1dc4007476d8eda003a3b4c769001d1d963b2800e8ec31d84007532b845215b4995540f809e4b1a278c52309e113b629184ec898b149426244c78a4a131a233c52708cd10fe1df843e88870efc221443d877e10f2252c3c1094914be290852ea7eb08cc9fa43e587860f929f6c52927d9503611193e4a7a70e9c9e943e387860f8a0b2c52902c94e9e11893a6a5270f0c94953b784664eda9cfc3a7273d4ece1e493b2a8170884299533d8eae4cf29c1c5b127054d5e1e39356a6b30f1c9ac535d8cba4d729a2c3c726894bde1dd92f6a63b15c498e52f5846a4bd29a7c3c7269d4cbe1de932e87c30f0c1f052e787864b9a971c3a725c54ace28892b2a813013c1ef42c987560b2223bc52d08ed09fe119827e850708cc141428184660a02283c5290a0d0f761e183dc88ab0f1c22a444f878e113a226c3c708990d361d4834c86a30ea41a8435387520d4a256c3c909590dfe1d3837e86f30e9c1bc4377874e0dda129c23104a5093e118824e84ab08c412a428584660a1217fc23505fd0c0e11a8302896b0f2425a44af879212ba126c2310499103e1e2840e89af14ac26b434b87520d2a1a7c3a9069d0c1e11a8306860308d41804305846a0c12143c233050d10461e28410881b0f142064409878a1022205c3c5081511461e3845088a70f1c22944b3879212ca287c5290a1d142e294850a8a1314a4284450d8a521432954c3c725514fae1e293eaa74b0f249d2539584664e52999c23526654c261d49308a57b013c95e540783165016427879391221e4aa01c4f70419500602083d6a7ff05649bf83d68f6322443d847d391221f4a9fec27106ed4fee0cf81cea7f319d49fbc3d720df1ffc4435067a0ce41ba9fac2bb01560a0a9f9c78d110d4fc62c886caa7df17842f38560a7db06a40b242c78e820b1c10653eb80e6164c20853e9846a1b7436b830681ef03dc079802c87af0eec1eb53e78aa6008412853e58a42)) (q (ReplayFast.packedGroup 6 0x2cc1434db790c20ea41d58db70a8a093aaabc5af10b154ee3c68158a7b7153c22847d5a7b61f526dbcdb710c154ae41888089b8f149c07481ee8ecb20143b24dc188c603fc30d84849b77192c42c4db787520eac9638011049936ce1d483ab0b2601cc12a4daf8a9e006c12a4dab8b6e4d126d2c08b1b3b006c06c4d5185120b4a430c8611b6d0b661d586370552046c16c4d198552037a430c8611b75334e35784e4990f1eb43bd80c890c3555c4308d191aa254ac184856b19a636cc1e094091b4a010c11c87ad0ffe321c25b8dc7064a36726ccc68309c9321e6a880430ad6218468c88ad07ae321c2098415008e36ac034930699a7555c6a8952b061215ac4308d1919a6503c6d2804304721eb43ff87a70ec604d46e083d51b3236bc27993b3095e155c26184c9089a36ac23183ef8b0a0fba6e0c8611a32105420d8dab190e54dc2a88dc09b3321846cc8d1899a7218468c8d510ad6555ca9583090e7e08242a493a1276613cc6d794091b4a010c11c87a70f5a1d8c3ff95672a6e54ec6d58477190e105424183d5022a11646695567aaae3544a958309008608e43d687ff10c234642a493b309e636bc09a841307aa366622c8cd300964be2430c8611b32371c25e84bb1b4a36ccab787a70ec636ecab38549084e4b2ca7b8015190e54ec9ce557189e64d12ab3c8611b32371c25e8da52a9b109c1ee4dc1882610546d584c900d2103a6d0c099019136666ce8d9787521b1c1af4c7389921372430cda12aee559cab787a70f8e1eac439952b0612354401f87ad0f1a05640ab95712a9a371caba8dc11b2e1ea4435955718e60e9c1d58385073a175c3aa8d9d0642366417586490c8a05cc19b87d3170618044305577aace55bc3d387c70f5621cca9583091aa200fc3d6878d02b255c4aa68dc71b420e141778d9906423672aa6d52b0612553433b839d1b4155d66a8803f2ace54ac1848db72ade1eb43c68159074e1c146d09573870a0e745fb5571aae23542ab7cd51007e55bcab8c56b1b7555be6a8952b0612555c11c556d8afa4a4aab5c7ab10e619c2aabd5571b4155a63288688aa9b1904aa68d98aacf04ac0948db31b3255961d383a92ac704fc32e8306aac316dc2f7554d874e0ea431d863f060e04fc6d94d978b5e55346cb555f90d6175aaaec7790189556e001800504de4aec17755579aa20a2414c828b2aad556608982d2aa7b0e9c1d5953caaaf37046cb9555874e0eaca3355538ca60c02aa8c3851749553e04b80c8aa9b0e9c1d585ab0b5a0a1c0598daeaa971bac348554986ca16bc9c747798ef21ea2aa3c3a92a8b1b1c1ad5543839a4a42aa0c6510e0a1a42a9fcadd070e2ba2a9ec0a704fd54ee26184c91b5654e620c858500b20fd2a9bc4c9274154d62be83e388560f8aa99c2390cea21cc3d5552b875254aaa96d52d06b154c632893b2aa5f0ea41ab552d8e5a0ea439d83570d9554ae1ab8d9caa530ea41d580670499549e1cb9370aa4b1b4442f5523872e0e1c5cd547f8cb651faa90c6d10de9547e05e8213037d54762be92e6a90703a4a4154d38442039ca698534aa3708740c58793109e14d2a8cc1ab0dce142a9fec74927f9545e07580ed00595456a1583b6aa270654368836aaa231d5ca8854a9844252a2a88c2210a69543e34d8177066d54360ba869709891f663ec88a4aa171ebc3d255098aee0f5a310c84f10a2223c43c86b90e3a1882a83d2b5005a0bcc1a755038bfe189a9b1d50326c62dcaa82c1730d320cdaa81d36318da175461e541b8b46506aa80c18109ad53fe10e818ea9fb1a5c35a4b3f82e605d459f54fb82e653d29c6c19b039d22be9c688af248e11749384139827a04e410654f983aa4e5c0ce8284a9ef10a4a5d4bd982e605d45ec54f58e9e501610e9404a8c71d2c3679462a9e70e9c0cf820ca9e3067c1be549f8106528217ec2fd293d53be837866ea9db0c24a67929aa853013c0b3436d8446099c1c186d5033250a41b687d90fd553ae05385b9050553a61119428a9cf1b54a1f54e5833e4e7aa71c6530d1d526e42f949a83cb084c3c2879b03c9538695b810882e3067c0b854df84e20df23d0c7a1021153761109453a8a6042a976c52102ea4bb2a6dc083031d536636786f4a9af1cbc35386ad2742142aa6ac0470115534e232882510a153460ba81eea6770b8499d54cf82660bfa9fec53527fa1bca44cc26711314b063358151216920a63cf88288bfb069410645838eee1dec42c886f0bfa4b042c1885ea99b0314a65c77d10011fe63b687b88ecf1d9c3fc54c98e6a1c32a63c74b289a0edaa62c04d07c952061d39480a987011c9ea802ca983011ca5fd3d5011152f6074826528f952ee02492caa9731e4c3f683b6a96f06ac1bd54b58a8e155c347476984ee1da2a59c535256e51baa58c83f109952be3f384eea95b50ac99e54ab876a06fc3cd87f0a953039c08454a7a8aa0f5a9a3c839109614d23b4c2fb005905c6138939882df05c40b782ed0f961da23dfc601268e1efc31354a58336528e0ce802ca94305cc0c7549f868a0c0aa4ec20d068a0b223d0c7830f41208e41f8822a93721d431353818b4a02149c05499831e515c0855497833e4e625e5cbcb292b1d5c9a054938afa1a3aa48c75326811a4e0cc86d50d25523e393872f0e1952362ee948b8efa21c29a4d3492815) (q (ReplayFast.packedGroup 6 0x1bac38486770552221c06f878d1aa306bc9794c77897a01041d3831b0dde36dc5d28887070a54ea444c09d1ace15a46c2409d85be02742bb85751c45027673a88892b423acc021956505c608ac1d58d4118ee3ae4ad1831d013a3542ad1ced91cfe38ca6a8cd5110f556062d785d8aab3006c06d4da5808a3692981c01500460362972c3d9261a1762759d5a105d2341273fc3a70752194c190830085d30b8c12b82e89ceb568473a409d8c7e12ec09583c105c608ac3d387ad0f5620ac3c688730946129497981570cea19dc34b81750d9e065c10887450d724b9444980570fce07bc3b0809d09dd388eac08e7f0642388a6dbc4bb0c7e4c0a444d5a1074e0ea4a67831f1c460ea41d394cf063e0c241d580431b6e22243d782392b460a24aac8cde9b6f0ea41d394cf063e337c1d483a7299e0c7cac38133255e559416f8eb31b6e387c31d83090cee1bac96f8ed32afb15242ab95a49d9f0e9c1d5957c9d67012c767804b096e4be475955a5855217da767d2f91d9d568e1718257191d568612c82e2ab3f01a4045559d854654f2acdc61b2b330454216848aab2f0054011959582360362ac9c3a7075616e4abe55918c36046cac7c3ab05b5562e99185d8aab716bc2d68de72ade3a8aa96c3652ab554a666b956f19e93a3e1d4835e9c7b1abca964dbb8ca24e726dbc3a91c7a4abc6f94db38aae0a1a6d7c12902563564ab28d78996f073406c47b38f660f5264cc54f0bed2f461d383a9075621861408daf04fd0b8e6db82e305cf0b9c2b585691acd0b9e73a85771b090b8e6db886105c632646dd82e72a5236cc7478e75196e105c02c804307520eac126824f2afe006c2a785811c222f44abdc63705a92f461d383ab050e379c14482391caa1e9c1b292d70ec64e0c1f98ea308c61142173c8611b6e36ecac582e717a1322e2a785ee97a30974a948c8e85cf21846db82e72a5209743638cc085cf54a41738043077608a41d383a907560974126824f2a5255fcabd801b0a9e323414386411916563c3d3876310b216c45e8558f874e0eac1438c8b10aa3252ac6c32d2b0e0ca2ac5c8611b6e36ec1d4825d2a520d7c64755898af21a242ab85eeab0f0e9c1d4957982660c1a0b5c16b031536ee6b38dbb2a5955d62bc87050d1154b61d4835f1ab936ee6d98d6d1b0a0ea41d58d5d2a523204126824f2afe004400d801d0a9e15446dd8d589bb321cc33a4dbb874e0eac1438d55045e016420a8585077637643fb876307e60fd423184c308a24e746b98d790b6236ea6ecc3bb115a225c6ec86c71b21376625b84bd1afe35e468984b302c613cc0e68d7308b23332658c1af0a39327e27984ac8d17155c3454c99861232646ae82e519320c24aa38d5c99330c2464c8c9f06163764658530580223a4e00e81669bb3551c70f4cb185ca38f264fd5871c220974a948c8c99330c24ac38661062637cc172c3a92a590b8e17182e50612561c64c8d850626384264cc3090cc20ea464c952d1ab93266184958707520eac189958885cb0b9473a8d672a520b9e12e8c9885cb0b8c6d9958b0c8255e41738d6d04ba36cc74982e5193e32c42d7956f1bb10b9eabc82e71b16097498242e7aaf210542c28641045e0eec1d383a907565634a948c8100b200dc126824f0036153c1438d550b5e0b9c3d18d73101655d4228558d8c820e9c1d483ab04ba09341279529193e006c2a785af050e322aabccdb31d1e36147699529196e105cabc8d0508ba4c74a2a8896ab17562cabf8e10ab17562cabfc3a707520eacac7824c85c70e9c1d483ab05c655fcac5958d2b1f00741838551049d56361d483ab0499562e1d483ab1ab25626126806704ba3232ac3c3a707520eacac2c30105fe1544ac1c01d04a956061d383a91cfe554c6fc557f874e0ea476c8e110ca60c041908e3285d3045465b42e39b660e9c1d483ab045e0ba473a8e8f1b0a3b4c1dd9529196e105cabc8d0508ba225c3fb88010f5e4c74171824d049e006c2a78581050e21642d78de6aaf336cc747841700b2010c1d483ab2af23a8c12783a70756153c2c082e71bce55f60538286aaf336cc747841700b2010cab78de7051e36cc74783a90756093cabc880d0f5e08e41858e54aaf3153c2c0934f2aeb118c1f94cab812e0312174c2e92aea32aca948c98995732ac982d529197532ae1728cb12ade32ac2d7957899570b946588c9f0c9632aa658d529194932ae1d483ab049a093ca94801b0a9e32ac22984f31961327e17283bb2af608bc42d880517a336cc1d483ab049a093ca9480530036153c64f8ca508a21054231886685cb010c1dd957b045e10bc22b85ad17a20b9417187a310ba1ffc435930507a955ee6d983a9075616042c2825500ce327a5e8c735074e1cfc1d483ab051255ec2a785c504aa006c13f42e588ae010c6d982390f5a1ffc1ea84152a52327a171c3a707520b941718bd0aaf70e9c1d58289051e0a04abcd529191555d6174952919010ba61178db3074e0ea41d5825d049a093c6b38d6d1b16014c00d854f0aa216041dd803708360a1c6aa85af05ce35cc228846310ce1d8c40287f710b6225c32595751af10b9e2d783bb045e0e9c1d4845701420f543fb88590ec20ba41738bd0aaef046c16d557587520eac22e8d7f199a13cc05484b308a600742a78254aadf0e9c1d595678b86) (ReplayFast.packedGroup 6 0xcac17487a70f5a1ea43b187ff10d609a469082d90fc622a425c8e091c16194436388830d121bac3828e150b5e17742eb83cd08ae186c701959909e632349ac805708c611a470888671bfd220e2a385792ae2384470a8e030b5e115c1ea85d90836220a454c3d707b21b1c4548e150af231dc70548a98d8e0eec2d784571c0602a44548b790d121bacac885d696f3151c2288e1108d210546ff48a985c608ac31d855710b211442c484691bfd0b66144828b2a7a372a134c0430aee0c2417487a70f8e4b5c454826905120a2ca9e8d1c84d309a4ace8d1c84d30d9416c826b04d21504575c00b05dd0b661b282d91a8e16bc5c1826f00160baa569c2a90af216dc2fb48a9808615dc18482e90f4e1f1c96b82e302521f8c145836505d60bbc2a08895847a09aa3f1d59d05c609646f342e985c60eac11c825905120ba416947c9874e1f2444a8d2106162e7c1b287e2912b15dc02183a7062e2e7c1c1838504722cd457187ad01a61e343ff8a2f1786056c1eb821f0eae4ae23e4c3a90f92348425e8e1b2a8a37ca441d59b19191f2618587c90fc612e425e8ad30aee010c1d388a9112a0a642d6845704721ea443588830bba0e1c5974ad3ab2637bc6f08de30af2550244acedf1c723afc6f486510d8e225476748838b5a115c44148a9915255bc7678eaf1c5a151c2ab86c70d1d22a66f78de11b9e378c6ee86512ae21b1c44ac5470d1d220e2ee86eb054637bc6e7886d8d8e1a323f1c57700863474ab7953d2b263b3c69982891a8e16ac2a3855708ae08e43d4886b26de1774aa58d4c8f930c2c17183a707520eac19947b58fe62252199c36516f208f45cc409b813a359c666809b1ac635746ac8333061e551c6c84333874e358c04e8d591ace333404d959d1aaa0d941d48b9905c6090e1d5823d16f1026e6b18d5d1ab20c2404d8d13064a36442b986410666090c6aa956f2a7a564c7678d730512362c2d584570dde4dbc33b887310d9090e6ae83251b220ccc2b9804b0612358c39a83a70e5a0d9412181230f6a058c0e6870b17ed1ed61d38d7f039a0e74579424386ca190417787cd0f921f1c41987b51102090a199c04b096e35e46bf813525f1090e33b86eb0dde362c6bf81cd11064e0c6b98dab09ce13cc2528d7881370c246b18d5d1ab207dc0ff81430656026c0d781d30d8e090c144953d1aaa0a4c6c587050fc5090e12186eb1c7a1f8c6c5856f008204a41dd82e304560d942d783330d1215142a38d850b0e2b4c3258d792ae235cc22b80a1270622a43dc84630ffe1db41ea805300c2104c2068d6c95a70bbc3e787a48667010409483328fc7010409495930af235543448365066718ec32882ef1af21f3425c953a848704a41218d8b2b2615e43828d550d120d9431d83a505de1f1c3ee42438666090c2d585af1b5d0cce17184571ae655bc26f84e51aaa130c209842106ca35b41d2932f10161f8a121c56f00822b4a04dc6610082358c6ae809b097235e46bf86510d8e090c14483331aaa55bcac98ecf1ae6362c2d5854708ae15bc34486eb15a74c3c543c41309c90cce17183a707520eac1b2833315a608f4575433386ca0b8c1d383a90756052c0da8a8717022e141998eb38ea239fe35a8d19912a2f4e3f983b6950f0e9c1d48a87170708f41714b478ea20eda121c2e3074e0ea41d5953d1aaa0d941218b3d047a2caa121c29311061c146c5409b9ac60e9c04d953d1aaa0d94121839915e5220e1d3839907362bea121c3a7168d026e09483090136150429d863b0c9635e468c8d630512220c22b8d7f1ae6046c27993030965026e6b1830902520a2473f8d5506ca0eec171822b074e0ea41d582ef0f921f3c3da809b270635e46b98d7f09e636ac9a28bd31706362c2d582430ade1e9273fd56f2b263b3c6b98d8b0b56115c2b7888281371cd43968835094a139c04d8e7f0a2a1c3273fc7051afd026e28d8d7e80b708ac04d805b001d38f66aa8ecf1c47151c2ab868895b70e9c1d48b99070a2b6a6d7cecf1aa931de382957d0d112226072821f288912162168090813b02742428d911cfe3572441c04107b220043fd878f10d605641ce85dc890b0274ab28889199a31dc1848d67090a561c68983a707520c1c00a8123004600746bc84b70c7e220c71e86749107010425b863f07762204443887310561e343ff84a302b20f5c26181af0826037c4418eb31a330aa46c5488385c608ac2d5854f0a86103c2c48d6c890b55946bc84b70c7e0c241dd85571d9e35542428d8b1a32388c33b88811056129427393451ae616c44414d19890a362cab28daf1a26155c6bc84b70c7e0c241dd8d190cee388e375957c9a3322040258ecf1aaa1cd40ff88830b6235cc0548dab0a16073468c488385c608ac75c8858890b155c7678d552aca35e425b863f06120eec171822b0b5e388c0028d630dde0a4c33b95a31102220c3ff885910d60f641eb85890bae115c2098d6d0c3635cc08d84690909388e2ab8ecf1aaa16bcab28d79096e18fc1848d630dde0a4c33b95a3110620cc43584a51c464dba759c63f1d6531deab283a707520bfca678301002a048c011865318ed568e1dd82e304561e8c75cc5871b093ace25c88330ffe129497b8e2389ce115c9a28d7298ef36446bc8d671a2612e4020863b1ac60c6c7118c772afa362a711c7350e5a)))) (q (q (ReplayFast.packedGroup 6 0x116c82b845308a2139c231888710122014439883110b6127c2e484c3198e19ba19bc0990b5a2e620abcf151dfe3c5c771863f01724c743d5887325be3c2205cc3191e11003e2a385630a8a00bc0098011001e02e40ab8f2d1dca351c78f41578c7e04ac1e08229063a055c77d83370946129426184e7081e114c7788ef30b0a16b42a18ef710e61e2c33b92f307d71bac0d7851a866f0c741148835106220ac3d7888110f619dc33a859d0b96150a0abc31d045218fc0ab883510561e3c3d7888125e621ec33a85a70182301a0abccd7063a08a431f812b0782128c25284c309ce103c2298f931f3a161404c8c8d1f560fac60384370a861e2c6a885148173158c2a287cf10ce097431f812b0ac615141e081570d6208bc18a83370f1a20cc97981af1a66106402c8c0701721db2358c5470a8a1ac4416882f100a204c3b9845b21d61144234846321d2221e2c2841900b20fca3b9c545180e1064874840d167a118c87580990b5a1102358c4a3094a130c273840f08a643a469090ea866f221c31f86750d5e0cdc3c4882b1a510cde443863f0cea1abc0ab86770dd604ac1e092f3035e31dc41883370a3a43ba19bc22f0b3a169c2a185c9180d055e31f812b0782363487983151a9a0bb41778d55110e19dc33a87450da21abc3588d29106a1e3c9798157037206cc0d881850dea227c45087d303de1dcc02d83369aab18fc095883319be128a6a6c63f0f9a1f1c41988810cea1abc69448678a8a097412d8867220a3474866486784b618fc09585470ac615146a38d4d10ce430c19c825121f60ab415c840f167a434426190fd045a0a5444884a310661ee26a6c54504a6430a6a3c31b1b6e06e4443878d25e5219e20c8059180e116c6a3845308a2139c23184a52a56219a6a3d0fd06724322699c4a3094a130c273840f0a2a4492694c63f025631de63b84a29a43116c20c8c068f9f1f3c12e825b1f9a3f1c68ec33904a533fe36e87088f9f1f3c18a831d1f951f3e31f812b0782096c12e8fc71f963f741298251045e0cbc15c82ed1f921f1c3e785af11021e942ce8674801f003c7ef825d1df933e6090820c801f003c8a4825d1f65003e017800f1e5e01f40958f2f263a1eb43c6815903723e0a03ec3171f05003e09585490a8e151401780150026004412e800f08b644d42298451167a139c231912b0b0a106402c83f3101220c466f84a0801f04ac1e08c0713521064895840d081e11a423184c3226a02642d68441103220543c7800f1062015c03e84a3219e055c32590f506120c0c19c91069733116c220443986720c0a1f4c56317320fa49469147208a10e4675c317247110e6095802f263a1eb43c68159037248e21f4c12b0a8e158c2a2802f002600441f491451f5e410c114831d087220d43c787af02ae4bcc43d80c119fd10e631f812b005e004c00884a3094a130c273840f08a6498c93a8059013232321f4c63f0256151c2b18545078233ac7ed8ef904520c7467c8c8d1a3a128c25284c309ce103c229902d206a10e460383e909b61abc2d68dd90a85347618e8229106a20ac3c787af1102055c43d86770baa33fe0438c0699f304ac02c902d081e130c25188350f1e01ec0ab4c8d863a08a431f812b07821d840078881106a3232675ccd719d60c6c8884ceb99ae18fc0958cdf094620d4415878f11024bcc33b81af0dd6147489f4cdf8986137266bc63f025608a414d831d10f61e9c3d5882b10e632362518c8d0ce9331e35784e0973342dc85c905d1f8218fc63a931d0f5621cc33a8b99191b1abc63bc4c309b531d618c908e973318fc98e87a70f5620ac439849f0cee139c375851321612e1622e83d497071cbc3938b818d0e1c225bcc6ad2a012cf62a3854508d21034595c01b08a12b6e021823895a702642d6845b258611023efc239074a1f7c3d4491f807600d477748a984ee069c1bb42eb825a0c2c17782eb0471225601f8365025209bc3db92d70f961e9c177853b0471220e19194e28ff3008c06f47e38ca213cc9d947c990e616861778849072219da199c02301b50cc617682eb8f8e1e9a174c4571a150b6610a94aa8487046c06e409f8136027c17182591ca9090638281b58af21a4204fc09b013a07dc0ff809f19d6336c66381cf008615dc1858129036a08e43d387ad0f521f1c3c687ff10d6090c193832b05b20bbc31d82411a161b1caba8cfe84831f1c09482ef0c76150417592d707760b8c11583a707560cc466b952908ae09a41ea85d90dd61b1c3448547050e341404a85a10ec209045c242d982520d94a94838502b212e467c8cff0ca21b1caba8d0b070e09a622b85ad0bb9090e56d8cdf04d20e1417183a7048509a61d488492a8a343a0dac28905160a6466b95551a15027e04d809d04d2027c04e8df906160b8c1d383a9075656741998dd2813f34a401f8df906160cac04f82d91cf615c414c82e90f4e4b5c3e381b5066304a417183650b5e225417542d9825200fc171822b074e0ea41d595931ba60a2c1b282a915a6247c59e8b2b1cca090405087f92705027e69486eb013e39ec3828e6e813f00fc1858c750ae20a6417487a70f561ea496b87c70fc221ac04f81b5ab3a374a04fc12905c60d942d7826b04de0bbc1d282eb0bae0ac4157809f0c8a19243aa81b506624e1a134c2e3008615dc3e48309064e) (q (ReplayFast.packedGroup 6 0x16241f94a658826137202dc52b0a523b7402d878f1cf237a42b98a651d4e3b5c22c8ec91a122a8c28a8513035e07343758d45008236245318ebd07924d749d28e130c76380a531c63f19624bca420c04d07ca38523edc52d084e046c241405b80b639e43c7c52b084e137202dcedd154637bc6a88edd00b618fc2b983d90ffa21cc54e866e80b738b476e857307b21ff443987f70f8e2004531852b0a3e14a475e83c926ba384c6fc86410f1e15cc1dd8315109204a433b86750422065c63a82ef05da13b41c881731082211c3e987db0f3e541402d94689c5b14a46134e1b80d24da2551c4bd096e2a8c6a24e158e661cac29487090a251dae3b587fc9933151464c4d89863a3622701c3150a52531470185130a2a39e437581af0ae619dc9f988489c231c1454d4e0b8af6503a704c45907b1380e2958529097a12ec73c8ebd07ca00542574dff87b2515456d4df99aaa351255cc52b0a5214b4227844d0046155c25a4aab8a5214b405985c308a92aa632983049547355475e4a6394c62a763758ec9153714a42894a6394c63b2454d87330e5614a42898aa3153a2a642478ebd274a19443844aa38a52144c76b87330e56299473c8aa11d4e116c684956d0e112a86294852d089e11340098547258d29966f484571d4d298e5318ec90a52299455c87051dba502473c8d55155612dc75e4a6599ae3a9c5318a9b0a5a3554532848f1d79298e294852d19ae3a9c5318ab9155210c45504a639a8a335c7538ec90a5214b43828edd14c6531473c84bd1556299654c84311545298e72c8d4503f20804294852d1a12073c0dc8a6114ca10c45314dcf8a5614a46754dcb8a5614a429684090816153c00d845499634fcc33b4ab381d251f254dca9b1d912a962128cb0953714a428a852b03f20804294852d15662a9454d8dcf1b9610c46848ed71d4e11742268e79039e151ca074ddd842e377429a4def808636226f4c5290a5a4d6466b8d0908ba3b5a6f1c1d5160d374e6e983b69bc31d4ca058ddda82e18a26ecc7550761374ea1287ee9b9714b42958aa50a522acc66b8dca9b9f14b42958aa50a522acc9ac8dcb953610c47534dc1802215149644daf80ce36ae02393149aff04d425a4d7986720d5a6b6c7050a2535663ff83d49aab14ac2948d329aa31abc9d54d4d8ca24e926a0c1cf0a2934ce09a84ae9a5314ac690d3f90d5e137a679c6c709bd1f26320812907ae1fdc40087fd0f8e1e3c3e44ceb87924d7266fccf327d6335266bc5290a5a331e2db844c996301a420546f78e921bda646c6e703560df263bc56f25c931d632486d105dd301e039943497334f3435a499b8eb64c924cac1392739219e14d887a90bb0a347aa47738ee60c4c18a8efe8ee73c1418e8f1a82af0a5c0ab46b186720bfa2cdc319052e08e21edc6db0a0d06ce2dc85f2836318dc2f94157862e06e4975823880bf16dc228405d8a9e0942007c5c308a50036aa6800b809a0124027802f0026004424685630a8e15f42bd83db001e002c25d800d0b363ecc9be935b1986331477e8cc100fa0a6c98e87a70f5a1ea43b188030ef621ac3b985410a7e190c248864707d23e7c229845109f211a423584631f2a0fdc004805f00ba1ac40d781b3036214740f786eb02ad1ac635880c28ee74c743d4886b0f5a1dec3d3882b10060a6c09583e91f3e114c2738cdf094d166e0088013005e002c25d800d0b3609747ef459b8022004c017800b097600343b991492286166c14e91148b3736446ca85470ac6151442e913508a613e412d91070b36433a42ec5ad08b621743bb877d100621c419b85d908c6186c240485d88b6026405c80c901fe06bc241851d08c61bac56947738022004c017800b0976097400644a38a2a147436d84a30e110fa62d6845b066e0fa405c41578bae187c30e8862801b15149469147208a3ec4675800c8173026422d80c4801b004412b918f04a20ab415c889b2365002e2a3800d216e42e482e8fc118ea0a6c98e90b10f4e1eb4401877b0172429c229845109f2139c7e090b1100602e4853882b0c7e35046a2846b0b9635046a2848b08d603fc26e85c90986002a05cc09908b60cdc3b980c4801b15140068f151dfe3c5c77180b904b23c0412882ad0572226c781400d8a8e158c2a28157001a151c2a2825d20ae416c22984f91a2e344c12d904f2092166e129825105820d043a086c909c9002e25387410016166a419c51303421472417c5130a3a1f3e0d0850e8ee7118c07f84828d6303fc24585cb8c721d042e4c4e50d4213722cdc0c3035e1474251c75909c900362cd83c10b5a116c12e90610c7e416c2518819102a200c3b788130efa20c42e49055081e130c434845b0b5a02641e0800d0f46161c82485cb0bba03243758cb08b970a2414a904b05720a0a006c00d094e139c28986eb20a20a742ee45c98b0a10644ca885c8947116c2d6809907820cdc2218463091e125c20690550b0a106402c83f5132a1d921f4cdc10bb1055e12e8fb4801f00bc009801107d2003c0ab84a31f863ed47e2863f0b921eac43992df1f7517269958fba8947128c2cdc25d20bd128e2a385630a8a0f0412e90610c7e128c82a840d081e2cf423184c320ae16b422d8337180e26a440a876f10e620c43d1849f0b36139c337905b0dd6144a251c63f0782161420c899b180e) (ReplayFast.packedGroup 6 0x34c21f6c3c10a5614a42968b5916a62d5c24d83ed09324ed221dc6b10b5e015c55583d907d600ec02d856b0a5214b4227844d0026008c2a38a9b08764c7412e825906121ccca078aa30bb2186c2d2848707aa03fc5d8c8010efa32aa21dc5af0a5a1eb43d4877b10d632ac21d85d895371174a07825d04b22a8a399c86f0ef64c84aa746b180ae2aac1ec83eb1a3e37b43588aab0a5214546f246b1835e00ec555873304020df46e886b10f5a4c74995830b1be235146e646b18ef62aac294852d089e113404a85470192503c22e8dd687d70a6c1468dec87b3335c02b41618a520faa03cc803066d015e03c852917620584358805707b2116c61280990b5a016c2b28a9b0dd61774437877b019206bc28a4a9b953601e2619c047275a059a551cc9d1b5e36a21eccc2500b6015c6bb8c3315460f6498e4aa380b62a8c7018ca895471eb43ff8565154639a422e8c358836225a619c05b1d62392c6aa8e9d0c7e1594377932b06321eac4398d510ce10fae40087fb0efa21ac06483eb0bb9309601d8031007a35aca7b8c8480af015c65f805b04ba363a02bcead008e015c7498daa80af02641df8d551d86016c1848e3b063e363c70c8229007637a409687a70ec2014c02b8dab197d015e295852d00b2015c496ce9727d63712358c1610d62397c14b8d8e8d630a7414d8d6484171a6442f4161976201e47058161041600ec358420b984a30cc6aa8d7d00b6382c4968d651c22082c6ca87fd096e18fc4398d510cea0e7c3374c339c220a5c612805b1c1624b46aa820b1cc2016c705892d1aaa393c25b82371aaa393c31f87fd10e6309e6a88674984b382c6fc492d8ad615a46b546b1807a35aa0b0c0791762058402d8e111c16355461282a5125905866aa85291ada05821ecc2591a81058601d805b0ad6382c0b08eb11d02026422c820b10021df406280ff04b209746e493c71989058601d805b0ad6058470586b1041620043d78de906320f62358c03b00b615ac11481611c1639a473689a91bfa0efc04c812d0c960c4c6f487a70f8e1d8442c82ef0b5616c41b18dd7054a229c6d4805700c232744d68e6282c3382c02d87330402373c099824102c20a941be8c25045215ac01d86b10f4e1eb43ff820b1cd23a0473689a91bae0efc31f85b110b1082e02d820b184e3a7425b8eb0984f14ac22c8a6507a91ac66f48c2704b20c2471f86b11b91082e2968e0907ae082c209811f0905309e6f4825906120c6417f8e210672368a612c52b0a5a35ac6ca8d7d1aee355c1dd8569007a18fc25b8e09045a16c43fb88591363161c2c289319aa64fac6b841618482373c7058161125b35ac6ca8d7d1aee12dc22c8b548483194c191824084173a747348ca91d620f0425b88ac82c300ec02d856b0266373c705820b125a0c7c498825904ba36a46e48db51b62322422c84b70132011c7048161100206bc3be80c89263194c120492d80b609646cf420b807615ac11481331b9e08d470580b7041614ac10085290a5a4fac61280b504ba309c7138e311c5e38ac64983bb08b2105404c804700ce0f5401687f7126624b44d88930984f0c7c399820106720df4a674c25857255ea60ed4cb07a92ec660e807883f307e41008bb0983f14ac29684130836102c0348c7e983b07e410080b71763073c584c5290a2901e603c8d3e960f14ac29685870b0a346c9f58d30954b10b4a0a4829905211924d8c49b07da1d824d6c52b0a5a2a924d4c52b0a5a161c2c28da927d6398a3b7c06706720ae4126459780ce023a2c1c52b0a5a37249f58e98892f14ac2948d7e892304cc18243d9862637da03cc07907b110ee07f861b090d0f661ec803b1b050f667688d551d6e18fc02d85671d42026424b85831c1639cc25b84590a5614a42968c25184e30741ec849b087612443fb449781320efc768805b1d9a116c6aa8eb70ace14ac29494091c0639cc65a84b70836225c6128c271352125c3fb45838452360a03ccd3f257a3a8403c8e72892f126c3b084971d1a01647018cb4892f014c295852d27d6102c6dc842300ae32d2248c803077e1244220407988b200f402d85691a9a3adc04c83bf0a5614a42968079184a309c60e89a907b2126424d843b0fee12463b0885900a60fb46c440799c0e116401e805b0ad2353475b8099077e14ac7098b071d9a16b424884e9091e125424b8c31135a160c61985d910d2380c1688761196a01e452245838b5a0efc28f852d0c361d4c29784871096214407f88790b0602e2248c5ad0ad20efc2958529136230bc221849110061dbc3fb88690f460f542cb85d8960f353475b8e071c26198405b85c7160e2ec45848d82976314ac0fc820109d2123c6188c350e921bc445088532796378a584ce07016e14ac2948c2f187612440fc82010a5207547298b0907220e841758bb10646383a583c5c71a9a3adc0fc82010a5214b40ea85eb160e123c61b8c21161238dc61c4b078a5614b45838c31183e30cc71bc2171c5b17fc70ac7532831384e295852916b2123c5ab4e079b060a5c7294e038a5610b426e4df99ad60a5c7214defa82e189a6f4c56b007608e26c4c58126d23a326a2c65302660c8c1824d419c960c2c6d88e2f1c0e0ce49574d098aee2b6a63ac5290a5a4d62551d56d03f2080429492bd1a81016e02d852b09be1b1c71b4a9d80c2))) (q (ReplayFast.packedGroup 6 0x1b3ca6c94631142076ca574647832e160a2cfc2170379160e10b81be8a870854a39453f8e9e53f229bc03f063a298a176c64105d9136e3a7821d268e54321ecc4152801055e0ab80570a3e136c671415787b20fac0ab853f0fb635aa0abc5430ad6097401f8d4d0a6e54d47368e4319de04ac0ab4537995e04ac29b45438f1e35aa1ecc51f07b114de64b815718f50f666b0853719c6015c01c856907d60f6409581571c410f6629b83d9082a15a46a68cfd00ae00e41f583d710021ebc02b85691a9a35f47278317052e2b6a29fc4971556097428f8c928a6f147c26dc4971ac209745558c92896b0c5c7104497896a015c1c58cd51aaa36d424b84db1b9212dc29f8da8892f12d41c5805719aa354c29b8d551b6a15ac1ec84db1b9218fc29f8da9082a125c694453f908236e229bc4db1b920c646d144b5896a372426dd3ab0d8e367a25ac3eb07b21e3c6d48415092e15a41eb87fd10e612d46da863f184e0c6c6d144b5896a136c2138da889b712d4209852b0a520f249ae8d9b07d615a424b8d4d274a372431d83151a4112d61f583d9096a36a42b48497082a12d46d4852b0a520f249ae8d9b09b635349d286af1b9218ec18a93f8896b14ac29493a5095e152400a92c8892f010c6a94455aada21021f5c3eb0f1e14ac22a8cf31c4d11566a6852b097233cc71843eb892e15ac114878f07b20ef429b852b0a5214b41f58da91d020c7425d8e6d07924d7425793a51bfa048c011801d0aa218ec2ab84551cd2097464e93a7065e094417687cb0a860ae42d88dd687d7125c01f856b04521e3c0a183d9077a14dc29585290a5a12f420a8ec51b920f249ae84af274a38740918023003a154431d85570622115475883eb05da0cbc12943eb8f9a1f2c3ff854307aa0cac1f544978f1e125c6b584bd1b29125e24b8d4d1af9125e3c784b91ad50f661ec852b0a5a24c21ecc3d904ba2ae21ecc9ad1c8e26b46b883d916122a6a1ecc9ad092e1dbc2a8856b07b212d401f81571a9a2c1c25c8e630a3e1caa25ac52b0a52048c09584b5160d125e3b785530b0614fc4d684968a7f14ac294863f0c822c1c9ae859e892f35c41148dad0b06159c3b785510a9e14dc4d4853f00ae0e2c54d84970ece2c1c74283c110b216c42d68ddb0c8e3a5a29fcaa11b5a019c2c18d7113521f1c18e853f049a159c3b7854f0a6e0ae46ed8bbb0856398a5ddc2290a5214b41dd88590b62113474249a99b5a159c3fb8881135200fc18e842b1cc612f41eb85a70ce91dbe5dd876f0b3d2eee70d8dad00ce081c39c82df17760d3c1294bbb9c3636b49d3943d1ae226a401f83110ad60ab46d68b0915360ae46ed828d012e08e43d392d70f8e09b42a0853e961336b4555c0671547011498949a99b5a015c1c5849b15351dbe5508e1b183d165e19c8303003a347229bc5370b0a161c2cb85830ede0c64551459f8a5614b458445978a3e2aaa215c42b0092165a2cec35509bd14de29b878f135114de2c285870b3e14dc25e84b91776160a29bcaab0b0a161c29b851f0b0514fe19783391c0204a417645378b3e010429b853f0b39167e2c28587155614dc29f838b0ede355428f8043160e160c25b859d8b3e16749fc4c1f9b5a019c68e4bbb9a9a2c1a5acc1cd01252c2670093eb1b352c1e295852d1b6a4fac744472b88561cac39c95350d964f4255cc52b0a5a328c9f58c889557161c2c28aa09547391c295852d27d6368a550c52b0a5a38ac9f58d9e953714ac2968cde93630c7c966492d863e1f66099804b02cd1dbe295852d13611ac605382828c8f0a9c422451f8d8e4eaa24dc113278d0e2e02b8ccb071610dc6a5449986720c0221bc52d0c6e1ac21f5c5290a5a10dc2198bba8717015c665851f00b6015c665838b09321f6c696438b9a2e08a4323838b1a9e126c02d8b070ad60efc3d187ff0f1e34b4021845707a90e2e02b8ccb00b60e2c24c83eb0afa34b21c5c64700b6345c2b5805719960e2c2a285470afa34b402187671a6e115c1ea87f725ae1dbc68f82a304b2211468d476f84520a3c448825d055a096463f943d1a351d9e294852d01521152323c5ad0b5e34dc5558d1e87d7104c24c92e71a590e2e1f58d1700ae332c02d838b252634b21c5c38b0a3f31d469b438b80860f042b58229160e147c22b83d50fee20043fd92d7100621643d7886b0c8e190c3258d230ece347c050828f27062244220844304721764987838b03320dac302861f0fb11d9e12c825d1a4a346c3b78c7e8d63046c243449b8a5614a431f86411a7633ac691443b839a2c220b0c22d0aca555a02bc05719ae05821f5cd4d1a7505861f583d900ae016c6c18aab1aae2a846b5845d007a15940b083d51c06104c20a841b1b96328a0b0c5af052a025c22e803d02c10fb63b383d487d7363c1ecc05700b60f6435883ed1a9610ec1f58d551d8510ee295852d0b0e161449643eb89362aac1f5856b045214a4296843b0b56113224dc09715560fac01d85290a5a1ddc3d38de904ba09641848cbf1b8a011c9e380ff018606bc0b4844e88770f0496b8859271e192c31f83631c32351477043ed8d62015c55583d907d6016c21d849b153614b42958b071a76096468d93eb1a6216bc04b803b0ad608a412e8c7f023e0fb4241845d085234b254dcaab0e6702dc155449b9572015a24ccc1f082a) (q (ReplayFast.packedGroup 6 0x20a2740c7310e6e3a023ccc1950f31490617888a89b53067c6d4837aa44319fc17a83289c631cfc39e81371c61473e909901108ba47d28ddc0af222d46ce2aa855b0c312bbe1c38aeea293173c945512b8b16104284ec4592139449e32983029bb71d446ed512581da01d288bc5bd050d43ee0118304a1e7162c20450e981da05f403a50778a8a41da85bc30d237542c68f5907f062a46d2850c67f27812bee1c08395072e2bea78acf1526e141de2a3861896ff0e541c08af895a32b441ce8b7e95cf41dc5738385174541de1ca838115ed3b3e2a98ecea0bf16ec228505b814a028c10650558b7a0a0a825c0af0419411e53381511501405e02592cf01bd078e3a881e2a017006c20649f1879254644f84fc58b7a0a020f1c3990296078a7ddc5d10ba62eda7d9c67f0cbd3e5611a83529e2b209c3f84f038952197a75ecc8d0a292da62a885570c310ece2938d230daa3af20f1c21103c60eca5b1cb6316aa10c45b44ee18296086c1ce937103c71fb43f887930f36078a76ec1730d3205aa17cc2f9296d2b0e5618ac1070a2cba561c39507022b0a1a6c34f069a05f412841a7834e0a0a76bc42109ad3b3e2ac86189d9316cc2f84ec585e20dea761c231046a0d32358c5bd0d61078e0f1818a9d7f1cc439487089d7b20fc4524eb98e7e1cf40e1815f2a2e0832758c5b30be5183e309860e9d5f1d1433286b49d4306047508b789b3748ac6cd92209d5b006401380de9d4f053c334816a9d4319741a94e9d8096058a74cc235079219742b0493b927624f42b04937926a24dc2b04ac9838a037a52dc21d0296501c9e54713a24e105c88f46bb959229b4539815114b51ade35d87130d6d3a5e0d084b29d2703042a14de3870e1b4433286f2973303f4106484d8e9e19a45cc4829886220a2323c2170c8d1e666f193e48c8f4f9442680c10f32191a746c0ab05053a269ce850e988f311c3348bb69d0b087425e8e649047348c4118d289d03143c0fd84d69cf708740b98e648f3b1bcc3ce81bc9cf319ac5e54e6f983e45d2736c39d15952e665cc852e9cd31444a1c416b82d61ad2562c0bd15893996a0393e49bff06041a94c27984a309c20c81dc898b05dc2624bc5978a37fc5734bc58292052c5e24dff829e2c5a564cdff15922b026ffc14902962cd2612cc251bfe39948a34de3a6a6160a0eec1dd1bc5399618a831d21e1398e178832a9cbf08942964c3b8046067461d4e5985e24e7a727c2f1273e392e0fd8352995705cc6554e4787264f5a721d41f15711f5610e87d49c7b1d4c2974dff984a4172613cc271bfd1f563ea95049c77106c20c91169c6f4b740c14e338eae5012718c13b041938be95390132012115c8054e2b8dde4842376c6ed10bd389e2c483f69c37115c44e4e198356068c2594e1383020d42708cfaf24b2105c9314e09aabe1ea2082d2b702092e0693a904308b249623b9c83f0fd507763b98f1706223d820c8c7310e522e020c6c19103ba06320f1c1e303791dbe18e84bd0edd381e03782529c03484c7b8841b23ed37fe8959055062a43a26fcd1211fba11648994df1891e136a065c0cb228137b603982509bcb1b1c1b04dc580de37126f1c7731e5d376e1d987b50d71375e7ca8fb1082a3e3a6e8c07109a2103a6e6c6c70afd372e3a7821d0a6936e687c8db91e3937268248315217d371619f82529b7f1f4ca874db9882e43ea6dbc4cd041936d60198f2096672cec2e78b32898f0f9c2634db182660c0a6d6c41908364902564c14f159136ae36384e48197447422b912e818f032c00180c69b530c7c0e742c5858a18625a6c39707022d326d1d01908ae405a6cfcd9f2232116c7e84d9f88ba115c7ea4d9b88b240826c7c0a701b536265b08387168535fe92e927908b2411a6bec225039d35de235934e9ae301a420642ed82520bb26b6c01b0505355e2a485450672347400e83068e2308c438841db8e96076a531c4bb14c50bae32582ea912b0c3444a4d55843a4bb26a9c295266135462b7930e9a970c6c6db4d478ada351a17ec06f05f9350610c949e9a770eac9784b0782762c1a420c22110811dbe2bb876e9a6f00f470443d98ad20f624cdc3a71335219e11488669a630c94a9742698ade09a2696c2932a9134a607494849a470664a284d21843e51ba298c5210a6133ae2bb8cea99bf0a5466f4d1f873250ba48fc043123d346e1c8951299fb0854a3848ad877622b2448c22d112121ee114887a908b0a8c42242a7854e53aa679c529256533be24b8dbe99d7010c1ea4ce399c626441c2891499c70e1c1ce88fe986b15a461a4537897614da66fc0970b5e09b266bc4f308a533560238166884b01a421292d89997194c190868e99571a6419a4ca984e2323208cc023002a04640e580d8994706842854c898b16103263ac06d041930ee0b381d098730d541274c27984e0c4c18890a0984f41dc18e91ce984b30948ee831d20f5309618983112171307e20d841722f52eee18f81d296130b8c12c8e32960f08040ff8adba8fe0c12296c52d01e2083255cc21b03152a8611883c50b26038254dc215043e086c50049ada43a115c91349a987020e1457249318b8602cc28884528c1f183c2b0484181ca5384a0547cd81ce17fc233478f816213ec229476f808637fa3b3c0a705091cae39487310e0d17f629485fc83b7) (ReplayFast.packedGroup 6 0x894a4281d4a7b316c49ec8890a75752545b189f49c4f069c1658ecf1c4e4304118858d25ce4884127508396c64eaa713c1a70b660b2c39f87310e7a1ca439b847b084204840888b690c324e8c8c6870b06be1cdc841947309be4fe471354859afa498c75c4b6396c64ed2a3ec2f127a551ce1af945196f2137a8c6c32121070d7c6ff84de858b16341624fc5a8e63ba20d3c2d50c2e069c2404d59a92a2d420d3c1a728fa43023bbd10520260a348cb41a7884e1ddc209811b0dd60c2407f87310e524634a4281a728fa1c24192928f21063ba46ac8f2b1dca3c6479085651f89356692c82391dce53643d6845d1ab1420e8a994730b5e5144a9a94a322a616bca2890831aa2447aa28c25704ba45d4a288fee834f1cc439481a6a9fb0a5414e90d2a90b0af4156811b0dd60c2407f947d290a53f47958ee51e323c842b2803d1f8953f6773889b1e6152168a99473290a54d4018809719be1ee43bd80c52947117488f825b2189521612b825d11363fbaa39d1532a260a54a9a545188ba35427e2c45d28a1069e2de8fc528e6069a8c6c77728fa3d0a774cee9052a0a6c78c50838aca454c12e825b28a23f1a7a1cf43231a451412b8fae9e87420c79682591e85420e12e9082a80b11bc24053a58b1611bc30c4e658b464e9210ec21d1cc94e4e9b484e4a6b72d8ca165265a0ee3ac27a7c087031d1dde3bb82d50c2e1202778cef1082a3be279fc41b082e499275ed49516d52d8e43f93a6932b0a5c1458fe08eef046c18480ff0e5211ec2138eb10ac615243439077055a03bc75e936909b20d541608121057a265479f81af27c2525c9928e311e6a1ddca9d8f4f1e5e3c847928f27096e2d8a7a7c91f1dce08e43d6877b0186025c04c8f4e8eef454caa0935b2a6a00c404b80c30eee4b5c448939306ca43aa9adc91f04ae09748ae918521c30d9417550d9a1c2435425b90d89e7f3ac483b82bd0b8e046c2fd93471e7e0c7c79a93d326b64fb6aa0953aa6b74d6c5b94f3f9d6241dc15e812101de1a1c2a48f3ea5c34fb402f4f3f8e621ca4385832b29fa145275ec47b1d6241dc07786870a920484a3e82bd1e7e1cc439487370e160ca426f8e131c62525c75e4f3fa8fa3ac4343873725c20c7c1af954729093ca679f8f2904b23ea2970c42708f6108409092e0932b1cfc39e8994a5c33ac408d805120ee51f4077854d0a960d7c87492e1271a528c6be52e18e6e0d7c75880510d0e152c39f87310e7a1ca4aa4820d06a64b84a02870aa6b738549ad554986be551e0c084deaa8b3f6c12b8feeaa7754ec77282911e3155068a99513052254d2a9dcee7051a3cc2773cee704b23be2a9acfdb04b63f1aa95d13f04b6432aa89d15304ae09741468feea94f34242bb8043294d5436122835ea9c7538c1af55058ae6451aa80d13104b64322841d0cd04b64512840d081211212dc84154559a12515467554fd991a38c2a75c32d29c70ce419554e18ad64a32860d0c11e3a3cce7998f6ea1834594860825b2205459612e825722c953667c582591e6d533e2b78569228949662b585710aee4962a12c28b2849532e2c682509e670964799520b8bda06428f8d1f1097a12e490551f1a3f212ec8f854b78c7e19047ae4f879f0e3c2c78884b71e2d3e1e7c384bd09723e9a7c3cf8f09763e1aa57c4b9227952ae26b84de8ff300543fc535ba6b62b2a8b6d11f218a096c7904f319ea6096479850c38c7e19da79ad0c31efe3c7c12c8f34a18745b4888825b218545b612b825d22d9527e88d90530976448aa46c1ab273d5216194835306bd296e3a98a5aa80f0e14a034b73a92a2dcaa3ec2c105a9310e2d385a51885454e8a9825b04ba42f28a9d0dd04ae454a774cee9051e3b928d8c28d2361217677d885d1e594b8611a92e0a8e70c8438454718cba389aa34c03f1e1551462d78295012e523406254459e8e0a3c78e5435a92a262aa01c6870afd36de39f873d0e6e137428a94031b6e3a02a12c0a11129506639887290e193b3e23d8ecea80f065416c540583521452a01c1fb09ba145427b84d6a7fb052c1088edca7d71d4c9f5519da03e0a6c8885021a04246741469112a7f31cfc39e818128062de29f9ccd709ad4c563a89315076d2d2e09c84ae959b2d2c566838315ed037e00b802501bd4fae2e99418a7a3088c9e6c21b11d942b685684b721313ece39887371f654ed63aa83b6a7572c841c28bfca74f1d5431353a59c7a505c31253878266058a9bec41720594dc69ad8af507062b2a9b4c7290e6e4d7634186ca96970e641c28b4aa6b70e641c28b489cff1d4434c8e7e834f4f4c0d3939ea6a71cfc39e8e3125ba0caa9a3c223043608545335331a6620e1c1ce8af4a66330041c28b249c6338c41834c05860e0caa594c615165219fc9734b298e621ca438481910cfe4e4257ccb29070e0e7457c4b2996520e1460253258b7611ac22651bb8e7e1cf42de8287237602ac10653218cca4ff298ac7b50d6d4c3e9a58b78a5f3173ca9052f38cfe0caa978c0e701ca2e3a976c04501b1283e1c3839d141d4bae2d985eea36b41fc8da831121ed4b9e2d992e58bda1582970ce310059389e09f84b280c30184713408b808a022a961d2c3072e0e7450552c3942e0e5451a52b98b7a4b82959c40300e949e600b802501b136760088d9ca4c705740e748298a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x52940e74d039cea359a66ac0390372032265ad2dd19a9282610d821f14112c1e1b98b068fb716bc2ee442ba916553a1f5cd8308560fac3ed8e7287d7010c1f54497a99a225a215cd0300760fae1f58e53052e0a6468184371d990fae02d825d04b232d40ab84971da2373c69f83eb063a39e42d394a7085639ca69fcd3f00ae126c6814dcf8c8218fc7078dcf1d6d57de09584bb0c7e1292afac1a5028157ce6f680fb2a654cfea05933f27691f66a72819f272e1f640e9483b907e20eaaf8c3ab0c2a1d02af0c22501a60752a11c217284506a60d495e0abdf107caf155ed82922f0aaf5c5790bdd3abe4478eaeabd306ac373837a8f6b3b0425c8e7c8d671ed435955e790d25602af2c54d0abe1a22af1c57d07b957461e385792ba157860d2802caacb55942b055df808e4b42aeec20309ad576e36d850ea89306aca2446df8dbe1b8c2b055d9899234baa08c57328214b3e00992ceabaf149c2908c48abab0ae46f655d3859637b221fc5270a4610faae8c5b70ac1573e01e95b7101e0f52ae6c62f0e81572e2938523014216c422255c98a9e17caae3c5af1c1221eaae2c4c91d35570e00e8162ab830a649b75317853a4c5aadfc33f030556f60d780dc887f201c3b188130fee10fc00183d4ab6f149c29195b6a82312dc1eb94112b77148c292863f093d22762918525096e18fc44e9411093d56e63b183f0887b149c29185ad08790fbe293852507dd56de04c843e87a7010425c83d3282256d6291852502561282ad9c135005956c602c83f0ab5f16b422155ad8dde15b42eb42b781d20ada9ecc22d27b156ae33d86810c1d56a61d486a30e81557e3aa955e801f02cc007553380e654ca94bc6a10d950cce00a8332a33f005c01280daa26f4a5c12a4e3ba33e469420c8f4a958b02fc5624713a26e38ec3894a2b94f6020451555338b26103289bcf2b1e4210547914a05810e02145024e798aea54ca616c6651cf1195632c86550e8130ae25b91368ccf30b45d7866718552a4654880811479569e327864d0e8156969a286e50b860df2ad1c15d02be03daacec21f07060ed2acdc37b02821b9c37084aca82703a4a0955938d3e1a742b0541f876e07a43f68793283d350610f94b91a814b962f292e4a7df1d749f7869d0cf61b2aa8ac21f2a294ba605c92e9066d564610f80812a2b545408554db810238caa0fc21929b53466a0f93b48a7f1d3c68c853eaafb112423b47078eb21c1aabdc4232b3d55be38e86289f973ed418a8fcaaacb00942294cb18ae621243208cb0aabf18040729380a1e71024879858f8b1e1d021d8d5230761555e2bd92c8aa9708c41645549a72a0b22aa0c5a323cd54ae10f83b487630e045f342b78c0a520c1d882b6aa27545408454fd8ca212b27d9cfb324b524961c9839b1759056e2ff815a9247248c492802ca99f15142a785f0a1bb43741499110a95f07f40e94b2f965e0e1c59d54a383ea07f40698d7d24c6057ca8b549d809e4b2aa42c5bf089951ce2da85f08d6f1adc44988531b95501636d949514a54fe63a8934091472acca4183b1904e1f0a0abc15700b5056e3aa88a3076105560ad800502a906ce15281b29bbb1d4c6ee53f7906635f428e4b27870e2c9a9d5c4bd294d4ea62d286248a6f15d429b4d4b8ada352a6a3c0391a8d0bf609b82fca72709dc9d453698aee533a850c6d721413a863568ea085f31b9c17c4e698db639a2709c6ad1c2537b62c98dec9aef16ec6bb5353875652720b7c17302dd46c630b860b05a932262378c88a22f1c1419650d5853643425d8cbb107a940867e490209ff3445c1554beb97d60a6c14a90d497d73fe41478fd084c7098c3d887ec961b2fac1c28b0c9fef278c4f5848f13ad3f267e48ff6a28b45148d890429f930a7414982991f913fde9a98fcf051e3fda9a9c29b29f94b9e057836f027606b295cc2591f6546369d9851125a1420e2d18c5a9fff063c7f4d41f075d2bb605885010359069e08f81a695af2bb411e8ad6932b0a5c145899504b23ffa7d9d283097242e2767c4b7097a3b3c12c90ae9d733ae412c93dd24b53ca676794af20c13b3e25b84bd20b13ae6829906304b2426a74ccff31fbe09648224e319fd23f4412c90289c4f15cc02084bd27ee19e20d3c631034d37be43885da9b6f3f147a14da98b46473a53bc7531bde38f2414c38517d11cf679482c5aa56097412b9188834f1cc439482c5034e366438443ada7ce43020d3c2c52726171c2fd81a72756525410d88ee834f525416284dd034e3664240846b0c2603c4a0287310e521c2c2e3811b0bf61cf41d689f327a22d8a39ec2c5280a1cc4394870b024236da1d6d2e7075a07ec2668d7d063e3eca1d6d2e70bda16cc39b93f909ae070c74c92f2858b1cc439481a7075a1c2434184df032219fc08d82cb1d9e0b1439e87bf21811cf60c0873c8f7f1634127473d8e7e1cf439487371d860d44307858d25720aaa162c7310e521c24341867f03221cdc8c682ab046216f430782c4875b389c9b48e27034e0b2c76782a50e621ca4341870b0b66171c08d873f0e7a17ec1aa847b024204448d98b690c324e8c79a90831b521444718935306563ae40b694951052077c10d83ad15122aec3df8a7690532d8c5c98bfd189e319c61e80e9033220a2841c7310e521c2c2fd93470a2a52546469082a7f3) (ReplayFast.packedGroup 6 0x58fe1e283c90d2e1a6447e563d859a27f24eec9dd16f225d2b1dc39d2bf958e601380192b2958863259620ac6f1204245963581e211dab19c74b2a2958c63aa8628ac5f17fc300962d938e4c844a9494981ce03944a4562ba062117431b926aac530a5ca5356278862222ab12c215032e06f2100c2010e81588e31b82dcac4304b495dc36505de4aec9c1561f833e0ddaaf3c89108ae4b5caf344a78a4a148c253550b845215c42d6950b04710416110810527c9481e31b85ee95f7481c57d4cb7804e006465b49a78c0217fc4a4c9492642269ab0ec6010bfe272c9908956ac3715bc14a85d9261a225ab0cc21b2769585e10c88eeac2b009c00c9328ac271cbc3845611844a00ac01385590032525c14180d302ce4fea451c2651145583eaee8476abb70f1c1e495da913318dc155438f871e2262aa8c4dd0b92135aaa2d07320f9424684881ce933f0d0412948eb91d6512446f497f878e0f244bf9449133d54d6a9a825d2a8954fe1e283c902e605d4a90c97916f22782462c9af0f3e2de44b548b991722de44624ddd8b463772a1ed43d13ee1d4c4fe543d8e9a1d3c4fa5091833e0c1a483d04d212123f647e8b79120d508e1e383c907b5406614c9018a6e70544335879ca6d3173c31353218c2e0f141e380fb08ed4b6e0fd81f303a54a6694a923323320a3c8875295a5324a548a0529985160a648d7525996f21372474c96f11d126fe1e283c701ca039c4df523ba92a27524b7c3c5079205cc0ba896e939f03ec96d496f92de2de44e749bf937e4b6c4a54df98cb212b26cfcd9f1bf1481e1ce953e95f754fc57d9550a3930e1c99051138af217ca848d09122260c7491d504da09a0c6483e504da3924184187904ca3930c3418d90f497472e8c5e7838727ad471e3a084ff2c0d471638186fd0e8146f684391f50972481a8dbc46900bd0e360ca838d0182508a8c8c3872a413aa622e84591d51317e62f8fd5007a446262fc03b008640925ccc5b30b6a1d02541d05b173129a65e28a6902a22a0a601cb1718b251ac62f4b278d0a15fa57bcb2715ee0e746014b27870a2c9a345c5470d15448632884b29eb749649b491210aca447a7acc67b0d0215826ffc28304fe0dee2e0837a818b02640624dfda0ba0c348784d5380820f52075c0f101d61142575c36515d609ba67cc7052ac1337e38295ea94df4b2c00583dc943b088429846238de24dcc311485b90b602140438a0290b728740408a6e90171ab46ff47a389e651c215bcf5b08ba0adcb088cde8edb04e42798b4b1eba13342ab880a893b01641e087630ec21274a9c449380b216141e080310aca08b404b85af10b61e8c402876d092654e266fc42d1eb12b165628a1c856f11747ad845b238e583c67c82b70036004c66f93071eb1047608e930099f3161c2c291572c16471266fc4dd08ba3d6c8e5960f0aca116c8e382b70166464411685af0046006c2618cf9238a0ef4a9c880d100a096c3dd885b22ae18ec66f8f5d1aa533e622e8f5b08b6471c15b80ad0162340c6fe846909a233e424142b7ac1e11747ad82b722ae505412d8f589aa72de412642b79eb6117422d91c72c16471411d91cb2c1a583c6818dfd1aa6153c9d1878f08a218e4236848b0242047c10692991eb20adc3dc8cdf049a0cfc8db4d53ac1e3d6c22e845b238e582c8e2823b287a1ee496b87a7056e3d64033811f011a439c023931d20ea0c5c8de480b8f1e083215bc80b0b0a0ef42b2845d1eb6472c22d91c700620164443953908c60adc2ef844f232213cc11680971aa6472424e876ca87b11747ad8cdf287a3d64b08cf5b08ba583c12e90e699bf3d6c22e82ad0572337c8c8560f88ba3d6c8e6560d8b7e13e4229560b88d254cab04c37b2acd581e32a84b2ac0b02b4236844eac0713e4a42560189f6070c28a50ed967a11a4964801100264f6c20650eb88d21032252c82b09493d6e7ad801507bd3d6eb008f5b08b643ac21390ed07b947662be8690a1db109c965800b21da475a875d0eb23b23d748e950eba1d63d7412e90eea1d7097487556018a925532876c25d21d9470e3b188869eb7116c2138f5aa12719447aec4f309653d6e1ee94bb2596151c7af8f5b0026002c66b8f5ca0e70c4c18c831d20e541f683e8311062e470a83ed093061641f2a15d42b020d50be1c2942ea61f4c3c98455ff8a8e155c348553f95f654fa352c52b0d4952c6a3f8306908715242f7482588621b540cc8d232962210c0ef882508c956ce15f82508b3715d42cd410d808e56ca02ec2b900ba2112083c10703be0432ab7c74d0fda1fbc44788792ade1ae23cfc1730f3d57f63a5819705b157ee21894b0abf31a9c1a8835305ea0d82a58c535296213baaa5c42108ed541612d86b8a5f31d1c97c53518a8a15443484d6d849e09342a78d6ca3e318dc2fa5081a6a234a2825c27f0156412a6f0c6011bc1311e27a84ac985b47c484046678cce30b462348e5a8e22de2471c8e511c600b2a66c18d2973086ca5c528d8d5a1382800d07725d53f762db84529c6f38dc1064ed18ab615342fb4ecd8e5e135a75bcfdd0516400273cc29d1f9936266c4839b07062fba73ad4712a620ca2739c56f0ad215cc9464e538ad254123bcc03b04721de40614e0f983a031a0edc43103b5373e2ad854d0bdd360e2ac854b0bdd359e119954a9a7f)) (q (ReplayFast.packedGroup 6 0x22ba2e6d2ab201d05362a5814d0b9a06cca4b85c7292a58bc486821516c517360a683c3078e22bc2e682890d25173601380190b9a0a8ca4b95948b9b15742a585590aa6525449b414da846082c4c388c3066a0534387433587860f1c1e49267249e115c93e414d8cc20f0c1e3923b0416508c4c381df0e9a0f141e4848f130a22e434c889f0ba61734369948f09ae032c0b688df0d6a224c44687970fa20cd4175814d006a063244fc3c7113e49c2461d23b04161574015854b0ab20f141e485c70be60aa414488c5091e230c4c28b79060d23161e183c70792499c92784592075230e91d81df0e9a082c1e183c7091e22e434c889f23a2491c913912f18be0f3c175489f8a4613a421889832642227c4a248b9878a0f244c28b7912cd22de90e84b7245922d6397870a914b0f0c1e49254914319948a4489f8c02526a105c20b247520f641e91908de31bc441ec8a110a65032105c1df041620f4a9087451bc63abc44f48639afe40e4926845b205520f636882232391082e10589fb104b4fe40ef47238e9e14ba369c3c3078e1ae64d692328417077c10595db03261b4c35c8723042a0e149eb952113ea168c6ed47238aba152c2ac855305a21d441c282d927ae26dc06089368d731b4c10583c919e6077c486874f2c7e14bc427888f0e46244423f89030b4e1ae2391d63f0b461ae2369c20b2bb6064c1e48cf303be1b4c48688b50e9e088429a885711ee234c29083c5079235543cf88fc8da7009c10580192bb6064c0ef802b00421b4c4db88c10e9e085c9e5894910ae238c29083c50792355446246d380560f241058cf30032058c1c286d3004e082c00c83c919e6036439193d711951c8e1e183c9017a4ef2369c20b2bb607f40c981df13aa230c4df874f11d24bba349c54b004e15641e18019078e17ccb21436787860f1c1e4924724ce12e4852420b83be082c1b389e90e9e14c449982d1118e088429a88570fe64cf2302c73709ad14c61c193d686cf52541b344c588f213921b3c20b136e0d9c23e89c7104658b21b3c1df0ea2232c1b38479134227040ef8751010a54521b3c8cb136e15742a585590aa6271c6918823108e254c3f9959d059a24da15ac48f0989082ea1e81df078a0f241b382b5135626dc4dc89a71366230498585210daa502c10589ae856b077c1e283c907660e3499082b513ae27d44f58955119a4c2c290819901ca08844f18a1d16f2215c4bd879f11e10ad61d9838d264250f40ef82b50a461b54298952112a658bc4658723114a03943c18879107e189ca1f845b2c2e0422298c1990daa148c990943d03be0f141e3852f10ae214c29888630bf6180423b894b116e038c985822112861e7c46c45318d2e1a644a1869311710ad60ef83c3078a0f1c1e489d113d2253c41e88c70a4214bc0728de10c020884420884b10a238549aa885f0f06116c22e82b50da6042c91e849324890ece231848686cf24ec1c68531104a0d9c2ff860512a90d9e293943d03be0ecc4f489eb129e38f4425885326aa20f443193d706ce2aca41ec3c507921a5c34c89dc8a63149ca1e81df078a0f24298482592760e34293943d03be0f141e488250a6326ac4db89b9134e26cc98582230daa26bc298820b96f2212c105896a904b24ec1c6943d107a0ecc4f489eb04464fac1658932876720940ef9521076520f638c85ff13ea27ac11181992bf50e36a4a89c683bf077c41e898e83bf23cc1e383c92892077c289928a83bf0f241e3944913da27dc4dd88f313fa38f442588212c3a0e3446794971226272c2188d29286e255c0ef827127d624f2489d321120a069cb08483d93ee26ec47989fd1c7a212c41e838d119e0f1c48989ff1cd227b469189cb127711ec272491393ee26ec47989fd1c7a214443c961d287a4da2479c8cf0f3311fc272438d919e26ec4ec87990a2a27b41c6847d1396591423f89a4871b244c3cc89ed032e0e344fb89d9287a06ec0a588f28f330f1c1e49449131e0e344fb8913042e4ee43cc438d93ee244c1e383c9071a1454a2493e3131d0e364fb89bb071a15642a5855d0aa6244c060893b281a214443c8757016e0f0c1e388af0b8e17ac4fe961d0c4d0e364fb8913042e233c4dd855d0a9615642a983c7079227fc28e874926be4a2c425847d107a272cb1389ed2892263c1c682d11275233e46789f704424f94428934912ae1e0c9df87f4a69327dc3ab93211396233ca3793490ab2152c2ae8553127608849f2885110f2540cb1e546f93ee26ec11093e510a21e0c05f946f12ae4c84a5489caa693233c9a489fd0aba152c2ac85531276591c1668956ac8f4d244fe89f7137608849f288510f06212c41083c3078a0f1c072810b0212117422d923d2906272c924847908322692a69c3c70792143c4198506a69327dc3a9961d137608849f288510f064d244ab93211396534c22d94a8a6931d4c1109348a51715742a58689137627f44ec83c3079227fc6c185cf24ab49f492a84b7251559161e183c708620f34923560f878a0f1c1e4872f0e62583a29fc2230a7d191e1cc8646920b0f141e3963491ef039c0728905264223dab21d329115d59061788326ac5b0b3c4a95521878a0f2434b86992a41270607380e52c5923ae1e383c911d525361e283c912da2de44e048b9878a0f2445c4943878a0f244a18b791299) (q (ReplayFast.packedGroup 6 0x22cc46c821f010a1fd46eb87830632191e3f783ae843b05341d68355078a0f245bc821d0d8e191c332d49511dd191e00c802b02ce191c23f949507860f244ea88cb01023e1a323c21b00ee4ec416886470fda1e4c0c6818f02ea25bc0a7895e8c8f15742a585590aa64cf41d789370726258210ec14d075a0d541e283c916f223c44f1896302ea0872313c3931ffd08764eb89f5029e08721d6c3ad09b752544fa43ad89b60eb229fc085116513a61e183c509823d92247c087010222fa1d6d3b1078618dc0158021004e00641e383ad059a036c8608e2f0572230449488e30102123a26dc47f0032008404782cf075913067b384151edd124e20b841b23f5123ea228f70856b1a6c15a445f8c0242049d34335917e087c3ab8535066a21444cc878326421fd44a343cf8e0a17da1c6c4d902990d9e3ac935c866b039ca2942ef9dd22172105c7310e15077e20d91a683774adc3fa414d904a26dc0dd923b0416077c2ae854b07860f1c1e4814d0d120cd4289851d2892534c4c589930d9a1d3c33286f124da493481c84b9039a42aa0a6c1bb029a48ec10581df0aba00ac2a583c3078e0f24177868f066a0d9c922924d097619a484b895b2a86124c812921b079e24621b3d23b0a961574177868f029a082c0ef83670926262c4ad8669109a14fc34c88b886cf48ec0a681bb0a961574177868f066a0d9c1e681df005600840138019078e24644918669226a10b493b825d1f3d0bbe0dd814d2476077c2ae854b0ab2154c177833508be0e349fc8936871b053417784930719117e1e183c707920a241b39245249a12ec84b848f204a486c1e7c3c3078e0a7431b924a86cf0a241e383c906ce49b425e90a3091e58aa1b3c28907860f1c25b84b92156123c31b8862866b0f0c1e383c9248e499c25b927285df06ec91d820b0a96009c1e18019078e0f24177924724ce0d9c1e783d111064744897922705d60a5c144932920650bbe33083090dd606ec91d820b03be0f0c1e3870505de492c90d833508be409426d8723109e20dc26081b9074a1f843d5931d2231136e105854b07860f1c1e4898b28921454a728ccb23dd117e0dd820b03be15742a585590aa60f1c1e480b708be207c40d878710a21c8c4c58937289214540698171119634844a9433587860f1c144829d2c2a4092177c70506121bac0dd83c707920bbc912926b08ba40c426d83c7079206ec22e903124760f340a6820b004e006419a84e901b206bc1d287e10f56342489642efa4760f3438283090dd606ec0a6820b004e00641e384b905de422c854845d1f7e136c19a84e901b206bc1d287e10f56342482b44e9829a082c069847f0a2a139c4bf4335805600840138019066a248a26dc2892c290bbe91d83d1079e1c140dd820b0a960f1c441832505de48ac8ea913305d60a2414b848f206d0bbe0dd83c708ba0bbc144848f20323f52247c1cd1d590bbe22e83090376082c1e3848f025a192c26d82ef22161f2c3d58d08891f0f1c247900489b748ec1e883cf0376082c1e382eb21f906ee1e383c9037651241c644938dba4f021c6c20b28690cd623f80da8377053410584c50376239c21888ea8377077c0a684c5066a48ec0dd838d086237c44a6438d878a0f24a288974866b27a421889c68377077c34c874f0a5e53ec3ea884f111e54120a6c20b03be0f141e383c9029a2634a2489eb0a4650f44fa83351fee2de44bd86990a5e212c42b81bb09d213ac218885f139217ec4828477119a038c47882210f3d06ee0ef923b029a50f44fa83c9078e082c4c69449066a3fdc297884f111e0e343e983c516f225ec0dd83c30926491a19ac14d078a0f2419a89e316f225ec4fa943d037648ec1e3820b131a51240ef83c30a5e213c3e9888f071a493c249c51329ca0b7c65588f0871b0f141e48b7912f61a6447881731d0a1ad219ac14d13ea077c26d88f0837705344fa814d07920f1c105898d289227ac48881972476077c01383c300321d3c9e585151096208419a89551a52272449d80d9119a231405e9027097206ea19ac3c9078e51244f593210c8e121c1658938829b082c1e383c9029a0cd41c6851528921b4c480898b0ba6248424989452642125616584868927077c3008ddc871b0f1c1e183352476082c0138559078a0f247348627071a4c8434982871316261c49d8945091622f44208de1085a116c22e924523423e1491e849509251a4e19a838d2642244c16d438d8c4e174c19a81df0e9a15742a585590aa6121c1c68693268224da349c3c71cd2082c1659495131627a44a994970862228a313c3c7066a39a434981df0c4e39941e389c713d210c42d192748c4f077c3a6820b26421e5c53b86271316254c43a949712264d54132937511951e5e0ef8e652c5d1a4e19a814d0416152c2e381b30da61454a4b898b14ee18042ff86928da70f141e383c92892576c4c581fd14ee17ec2ff847713051a4e4c1932112890cd60a6923b03be15742a583c3078e0f243448d83066a19942e7886324ba4a1425c90bb091f046c65b4335829a082c1e383c913265124289414da476077c2ae854b07860f1c0a686891b0622bc45088a50ba6250415183c5079248ec19a820b132627c424789e516f2157401583c70d26067ca7883770e5e583c18184d7139a07cc2188bbb23fd1a4e1e383c32c72) (ReplayFast.packedGroup 6 0x1dc4848235046208cc3dc8841007621348a79159012e4e3c29c860305d61de4278939b0f8a211a426c03b046208cc9c18099109a45346848459190d21061188233217a4e0c86447b9909a4b5c3d387b90ef608c44208d091bd245d2420c231046642f486488412189213600b83e49083116441dc03d2a9d20e61ce8646904b08c41198fe127063faa410c23121963fb46f49188903f0b841b182350a9a08c411990cd22be455440f91810b6202849c1889525ae41b43d3940f1a1245da40fc0190abe15342ad85552ac91bc6325952d05d51a4e1ce88fa8c8f01dc349823d0c8d1a4e11a823306ee067c1bc86cd0c520b8448d897311f60854afe853f28c9191e118916b05c208d41198377033e146a314c235046208cc1bc83770e5e392a29fc5c70e651196b0f8914885317bc15540778c520a2429f881f059e467c3239495046214fc40f82cf1192087c34989c501ce18a4378801f0466005c7e28077011a10a49b28beb0efe26d422b882108ca5182323d495046214fc40f82cf1192087c31b86f10d2627147a1807726ca1e0c323481fa92a27cc40f811f02364f3429f8693292a27142ff86290de208c41198fc526b5207e314828905b918a6378853f0d2652544e28527126a0b2c46480e7043e0b344f98755285a1fc43f487ef0f0a209c43c86288de3525429f86930de226241c189350596206e16684868da708c411986d28f9b202c26f46d38da654ec14891528c53042c11a8231046617fc3e69503286e50cc31483bd0aca166412d9153217e4f64322864910bd1fd607395148fab242c1c289888fa317fc5b147c1843605da3cfc79f11ea0e1448e479f87061e5e1cc88fe8f2b039c2334787843e4ed2270c80b09c11c8e2d181768de308d4119837706f207f43988d6688cb1c5423246d384621ad6a9a8ee71dc91a6e10182c88d330e1ca95469381f6185c6b34675907649fa332c2310cca3f9c12c901e8ccb08c4119828d0c4f452c12c919a8abb15342ad81b08ab317ac15582d124f1154e040818c8a971b44a32453fa92a2542189d235221e0c4c8df44db82860c5426d44eb846213a608f8f3489b708d483e911485c306ac17044c78c220b22233c7512a290f9e1f388211072119c38e84c6837706eca88449d8c2e417a247c4c9180d10ce15c82d488631af43618740879302a4a2343c78c5a18ccad343c5897248121e1c69f0b290ee60fa94ae875b52545d5438d872e2c421bfd4b71ec2192c7d343358b5e00dc6a842e1846a08cc373837e847f2264169422b8a1e142436d851c843b08741cb8395163508765e3839d15c505de3aa8dd2805700ac7ba8419243d00ae20b84151efd0066a4a802b13420064a4a88ef043654fc9da87ed0f263d3a015d495005600642ae854b0ab2154c49b88ef2a7e275410d8177119611ec4e393b50fda1fc43c98ab90286052c48680d30596254c6e381931af905de477821b2a7e00649da87ed0f2602040c7402ba92a00aa0a6c755299901fe10d8d19157100ae33280192c5e086c5b185d3136d009e2b983d6804310648f6401989b6006403f8027043a11f41678021029a08f4015414da92a254a015d49512a605341e283c9138e504c3e087930fa6543c4f086a109ae23bc0b6821b031d006600c807f00560e34a4a89c113c223bc0bb8219293100ae00c838d00fe009c4bd897112f223740ba822129fe1e5423c878326ca25b200cc02700320086a4a8978803301fc00c80ff066a268200cc019004203fc046807f004e154c129814d07860f1417086c71bae08ac0158f911e720964791422b87863e2c79b82591e4100ae03f8021004e154c12983c9082a3d047d1822b047e12dc0158faf0c6e275a015c3c91f4612dc31f83c71f3615cc0a686af00560ee422b85ad10b21fdc44092f71a6e19d47898ef90612550c7d442e180fe006401080ff011a13a203fc07f05c211fc26d42e18cca020410ed495119501fe03b802700fe00842a9808f84a6430203fc08f0042009c2a98253029a0f14363821d134623844b482cf00fe01ec4a3823d05c245ec12e90c685c3268c167894708fa26644cb802712d208f445883c3075a0b848ba856708650b860138969047a0534357855d00560f1c1e48573086646148bf863f096e10c49b3897f06120b84181915c886708f40a686af0b0a16a443294130ec61f046df83f4875b053435783b907860f1c1e49183230e463c8bc8433086a16142b485a910ca127442c421d8042009c2a9825307860f1410e82cf075a021c46c823d11b90eb67378c1f083245c210ec08711e1023e247853f11c1009e0a683ad00320d541e283c916f2008410e808f0d8e1a4c10d802713c6258c4d18175010e063c34c8fe8804f0064010808f004e257c4ae8175010e38cc4b040278d3611f416782d10c4e021c013855905064f9c10d802b004200641e383c9133a248c4a3899922a605d41c9823704ce0ebc4bf87f10fd2371c9aa941304b644e427591308c4f086c0158021004e006435a899d124605d431346b58aba152c2ac83c30aa60f14389869927ae08dc49b469b84360f0c1e2869b0fda1e4c247818f031a05d44ce8713063a375a34dc21b267a0ebc4d080870d330f0c1e287130632375a349c3ad029a0064010821d011e1b1c1aa83c3078a23c447088db0e2608dc46b82d1059a)))) (q (q (ReplayFast.packedGroup 6 0x19d415a401980323d623b4c01925c91c5600c8b28821b006408646df80321b7a0d4c01903511c4600c8d3e8def0064a5246f58032528a379c01927dd1bc600c95928da70064ad146d18032512a34cc0192b551a5600c87688c1f006430746938032545a332c0192a0d191e00c93908c530064a61462780324f3a301c0190e2117e600c936a8b3f006498c41d980320762070c01901c1166e00c92b48b0700642fc402d803200b22b0c0190ac115767e58fde805305d471940178052005c0b345598b4655ba2aad1531e623c6229fc21b1ffd14e6405835e89e30b8c677820c840307fc10044ef8e9620f2275c21f076d136e3a5869888cb1d2c8c844298c0258c21b4c4592b9d0d0e111933e85d7087caaf42b1a2ca3cca11fc659188d08be01d859a823b10b408e42178aee394a0b7c223141103de20e90ec81af0064156807701ed0236117816e804b0a2c44a401f8336498a003c217000e11f411f801f0462005c23c808d1e69001ea4a800701ae156c01284511cd226d44e289e709e2208c03b4217847e13ac10b423f847e046c158823f05d6047c369892685d700642af85550a9a156c00380d7047e0894158855d05d61444ab28017258e367c1188233132a525449a42eb83ae075495488af257a1c3a158c23f05a24f44158949513e50ac606b80d304660aac03b86010b8e2d8a157c5112bc108fe1588077042e0ab411982af267a1fc43c28d21016e08fa157c2b100ee001c10b82ad04660abc4bb823d05a617ac15580b71a420b8610f877f0f064d543f7939b0e2a0eda157c217055e0e0c15880070eb6035c49a85eb269a0b840cc89e685c308d4118880b06d201dc15682d3043e01dc0728007046617ac15580b70f4208d4118880b13be05d447642b1a92a2322157c2350466001c9e988bb042e01dc15682d3000e08d411993d3055e1e0c3f7933d13110abe119800700ee17ac15580b71a41099e1a1835e842f01dc15682da81bf1fc43c28d2081af08d4119800727a6035ca4a87d481af035c119807727ae242c06f88c905a227cc3008755042e02dc15585c72885085e11a8233000e4f4ca03898881bf4f5c06b890b136a08d4119800727a626241708077046203fc05e92791fce0aac15885eb13e610a4a1740d781ae08d4119800727a61e7a06bc0d7126a23d410b82350466001c9e9891d032a0b8406f826700ee53a43f49355282624ac23e84ee84cf53a415787f081bf01dc15682d281af0b8417580d701be199206bc2eb00ee099c012801708ca046c06b4465846a08cc00393d311fe3f3c060898085d708d4119800727a601dc133879685c30bac11980070ab213c4170838505d600941198017121e11942e395950555119603b860114ee242a175c465046a08cc00393d300ee0ab449a82d305aa1e7c3ab82eb0fd24d5426d44f1846a08cc00393d3292a2622232c2350466001c9e982890f3e0b8611990d30462189a003c00705c20a241198ed12042046c8cf42e185c20e6c00342e1800e08d411982e107060e64232899088531fbc43c87f10f0a01dc11993a70a7e34821b4c5250a46276a16cc11b0555001e0038077055a0b6449f891d126a1d2c1c3822329d21fb43f887e90f264d5427782d306d2504c2144369a6aa01dc1b484db956610a623e892a86d308d41188077047a246c49a85210562549434a835302da0abc46a8369031e095c87242d9800e0b6421489f9070e2622214c23308520b4444c8757044601dc05b84db070e52cc45d44db80ee52cc468442980ee0ab416d8ce30a9a156c11980d308510b66170874b05d61fac44282d885d70ed4a7493cc85b31d2c16c800700ee08cc17586f50b8e0aac05b93d71312242c069888911910bae36893d713110b6600381af19c60b640ca93bb13110b6617582d90fe233f216cc007035e338c175879b09e208d41198cfd0fd6221416c89890b06167c05b81430556171c37b86610656256483984db21c913c611a891d126a1d2c67e86d1032a1fc43f487eb0f361f5c442859f1a361bcc0a183150cc20cac48b42af80ee08d4118823d055e246c405892f11aa1494a6844ef80ee0ab416a42d999fa1fac442874b032a08cc8c8853f05b10bae00381af19c60b869eb89f8800f08d411982e106f20ddc3668193000e27bc17584ef108e1fcc99e89f885d7001c119893f05d60aac11a823306ee067c01280172b290bae003862912fa08d41198377033e245403b823d127e08c415482eb09e23f9a175c007127e18a44be823504660ddc0cf8915055201dc11e823105d63f84278c93f0a9a156c2f789bd05a202f446842eb86c64e0c96b87a7000e08d41198377033e24541ca893f0c5225f41548077047a0b8428d8820800f08d41198377033e18a403b86470d2608f441c88f5000e0bac154823504660ddc0cf839711f20b8428d8235046208cc8ad91512196458c40f85af01421bbc44a918b064a41a2175c019072e01dc17088f5047a157c2a6855b0aaa0aa4ab282e106c6157c11a8029046208cc8c090c9229e45642b885af0de212cc8be4007803208d41198377033e191c3148693107201dc17088f5047a064c1bc86cd06c6157c2a6855b0aaa0aacab2839711f208d4118823305d63f1c7f18fe11fd620947f285b101421edc96b88950f961e9c7db83251fe6001c42a42eb872e) (q (ReplayFast.packedGroup 6 0x3cd47a18299053a54d47724861a18222544f3886106ea26924dcc28104fe151c4dc49e7a18222544f349e98e26258c14d899893cf14ac12749e58a8e0f724f1c1810d5a0bc41a949e1911a29aa4eec0750ded276e140827f0a9e402a4ecc75b0e11275e46988c70655275632d832893a31a840c149cd98d231445ff88231729272e6299483172d27262ea81da938f525460449c58d4e0d3a4e0c04f2aad26fe2e28560937b02bc142474f8e9e1d1463649bb815211da4dcc01325911b861d383eb087710ec37049b38e5e26ca4dbd1f71ee2105c8fe49b38b8a1a9a4d7c8ed0dd126b62bc868b0be125be00d896e935719549ce49a7978a29a455749a5920209320e8c22503a1233e29588ce9347560c18149a18d4e0faa4ccc9991de2106c9be499f8d460d541b3499d8eb2232a4cdc52b04a52666811902908323bba4cbc34107d52656113835f067e08324c9c8f7097a495a4c8c14100591b863708560931f1a943548560931b155c142498b89ca4a5c26e43fd87fa16524c4c5490bed261e58c8c5b28d631824c2c0190efd260e36f8f02930319544bfc139273925f684e90a892f73ef47e184571f7d25e68f984bd24211aae355909b1e26105c84f46ab8d56106c20a8f0c8d573c2c20c90948d4f1aac353856092ef0a142ab830692eb237400c49738b7e0faa4b8c6bf0d8a0faa4b7c023030525b636086c907d525ae47685f1034e24f24b4c46926ad259e6818c95083639524b1ce111b5a3e3420a8f9283bf38ec4b181df1e99258e20a84171ea525862fb86d70ac1257e37886ca92bb030405f8a10928300ac4a0921892b7253c397836692b31b744a749578b22267a49ec93d0be125560528ac892a713344a8c22b0a29253e341894d8eb21c224a5c72f0e4a1b2a4a4c1cb038a08324a3c8c9266a144a4a2d4e306c1250e0268d8e879f15e41e74941a446106c7bb493fa3d60c7483f493d8de2115249dc6ff11a524e64988477090d24de02680da926b57e41af493389a2102a497c8d501b524ae2958254925302a406d4927826600b2491c117021e0832490c58309ad142e0d4850a923b069c22a40c580760312489c913123a40bc14691a8923b0a3c14d8ffa9237140c100491986ea0a12286c6df0a19245e1ba8286922b1b6c0d641578132055a489cfd322520a5486b4911a1b63f6414a9140921f068c016436d96622ea45bd8b9b06da2eaa486c0b108a5242e64694708fab55143ea90509213020410c944d0f0d241606b82c892070ae440f490180de01ac10648ff827e197421c48fd9c2612c218ac57328010bb618a82ec909312f4424937f004d23ee011816691f30704106405b87560ea402d82e291ef42b485a48f5815e0832479c0e70bfe4e02412c31d2755193e228844f0b7e142a326c579036a57fc326864f111217c202bc057104923c602b94be90cb015c432458f80ae163a444c05711110f1e02b83c68863015c21848ef80ae2a0a476c057173123ae02b91c691d3015cb0348e780ae4712471c0571c6d238602b904a91bf015ca58476d80ae1db246ec0572be1236e02b8cb491b3015c5a548d780ae2b6a46ac05720b5195602b865491a7015cad348d180ae43ca467c057226d233602b941c9197015cad448c980ae266a2e5c0570b95231e02b947e9187015ca79413980ae04e2314c0570c51230602b94c09157015c9a9474180ae5202301c05727a90b1e02b82c68bf3015c455452b80ae4e8a294c0570c05115602b85f88877015c99c443780ae4b721f5c0570e81083602b820c8717015c412840c80af380c02b41f983720a5c3bc4157a63a00ecaae405b97ae08f45c4405782ae016c66881f900ad055e460805b02ae07e60a181f882af016c02b8c7a80b7016c1f58455193a10ec63f838b190a055c64b85290f5a342414c8437197d14a6021852b0ffe2994a84438b897a12e46628d4d195d016e461805b07d6115421d838b04ba35ac20d815707d614ac29484df0a261abc36386eb1c4e365221dc43b07d5231615c82aa9187358464988c184ba016a0b0c63f02c107e60fc83ea8e73283c520451f8aa21a3a0abc7390a3e055a39cc7391b2a398418b88c11c3a353c099830907d6550c02b8d108e731ce44608df71aca0c74693813306120fac02b954319d11ce6460830907d60c6418d8d5b1a2e04cc02b954319a112d63778d5082af055c71f8e2106323582103c0230509055e4608df5040e1ce40ab823b06a24abc25a48c186122304186830b07d60e2c02b8b5919a1230646083151c42147c73048c18612349c1f5805716b233a225acd61096a349245fc315196122f65778b0291770044ae148b982ea546a459c5570a9217ca458c57b2a9922962bd85f291470044aac48a18546363a44fc4b30ca21b5c3854899a5960f740088545081922565848d5c91270b8c72a82591ac5223e3a4945a911b0e741c38a5c911318d4ae6487580264db2432c045297d2176342867d0ac12136099832302cd211e320856d0dde16bc33b888125ae1f1c5754841991a0c1a41ec80b06b520e63008176904b01c463a482183561b9c762481f8166170c14147f38bfe174c9ad47d5a22a0c5487247c581f200b23dcc0d5019e160a3d0ce19273d1e7e9ca82cd2acd1e5e36d87088eff1cdc39486ca8ceb053c0ba8e43075d163e2c5858e856b) (ReplayFast.packedGroup 6 0x37de4ce83569beb232c4cd4df1800e11526f4c68108a9379e2e085bd12e1378e1d486a311d9322e2a28c8a9bc317b44af4d95808636526eec71928c9376e3ac895e9ae311a49ed8d709ba71d6438549a1875226826e3c2f129193706af4800e9b7f06a428a4db78bca1a9c6d6c1a711cd368e27b84b298ff170463f828494d300f45344d95807600fc7de4d83834e165422a4d7f833e31d26b5c00f2bd2559a6b3cb5f27f22d6a58dc7370e62197c30746718c7619c2579caf3070e2c6a557c6c5155d35962a485f0981b30342d18c0a9ac347848f3841523bd356e9299455227d35562bc86ff11da17ca6a7d37b0a5535362a295c89087155c4214b0f802a4eb2586cb0f0b462c3269fcd3f062e0c2c83d4d3fa3820c448474d29a25e447422c8fd89a4f0c64a2a4d1b83e6073a0fcc31703f1211e18788469667117468d4add84363462388c0070e212b0e7dd8b32917f22fc5614acf87262b3a45fc39315b9212602088489083194c4204715800e1c523a7c4bd117d1d363a6874e9a4b13cc2a38453004615242594d23800e1582295c23b0a5501f618e807c9a431d1c3114497806e125a310c74d0c410e861d093729a3716bcb0d4d198c022d8a68bc1a32b3534463a6941a99df15bcaf34ce9877e4f6234ac2350d291996761866499c752545ad4cd1862e0c6484449bf800e26fa65fccbf072e0e745724cc586320c3c87749c5869e3b0c2cd434b938a08c41a54cbf964a0e545e64cb78cba38649a546d19d861b4265ad30d0bad32c622b91fe995f04ec1064cab8172522c98d4c9d800e1a4a547cf6508ba3dc24f0c9e1151d26a664e89a9072a2e8264ec9a915e9325e17b83769927299c55f8a8125822ab2647cc5d070e2fd2643c70f0f2e1452642c09f13ad31fe1b8832a97cf0e145f349bf8c4e26fa0abc45b02ad31ee63d8ef308ae3bea63dc45d08b23e7263ac0af050d264e6ab832a91ef495c4c993df11ed31a609c88e893c30e144f04c61a7ee4f2262fc2df1a35263e4c783ea88fb11f459d4b2f969a2cba62dc75b0e192f46058844e967f1b841834b2d92020942560c65106551e460d08790935f13d4289479982e6531a23fc215076d11f61ce8ac087cf1b744ec42d1a92a2dd2167d49514e90a0659f818a81d303a43cc423d9cda2dda0c7c15d02be00b2074cbd1059e0b44140875d08fe525423e811b0c6204845ad8b51165a29d45b2823d0436021c07483e7031e2ddc5b786a107d6232436d8b4910462dc21f3c39d0e960e1c56594cd07ce2d223c8c1ff0402067c4d743e782864fea0c7c175031e0f9c3c84acf872e0e54567423d87520b8c11e8b40988f3c7ca2a8f7497a3047c583811f08fe311c168828117a2316c2d38ba91efd316e9eb8b74988f0b3c168828108fe047c3638bd1188e2504a048f3513da0d5419c8c2727ae2cda623cded1e69307e64782571ab92ffe704823897d7181c304885d0efd2f8e11d824f0a570b8c2954bd7a92a2cda5e8d3d716a12f164058ded16f12eee1df950a975352540438a7497374f5c5ad4b9989f2144a33ac21b0ce92dee90f8f7504b645a25acd16104b63d925a5c1a90a112cc68878f7d04ba48c2594cfd90522436a58cc29705163ff2574c39307362ba2588c6f711c52c269f68f34955f1afc5574b079ec643dc12e91e695bb0e0c1cc8adc9607401c87b828d23252bbe8cc901d051a443a575c5790d112b8e3738e8895b70ea42cd802d041a04ec1a94ac992de0832559d091065516a67b6920d04ba44021f6c56907da16a2557c8ed10b92a0e21b816294ef08f4a094a6b815258324c4c55713110a0631b828094d301047da46a98d5216521fec6a907f929961d3820c94bb001c00c87089423437414c90dd051e466a4edcf2d13b63d52504d19321ee0a3c8f449ff93fe3c641498f1e93ff0a3c14c8f4893fb10dc74e49fb86121a324fcc59b06bd27d6a808f2493df408475b8291052e437a4f4c5450aa21a224edc28b1f0126e68cb828b23d124cea4a8bb2924b1ab426f49138b820faa1baceeb1e3a0a6c7b8436d852e404a177c2990536401a140c11b05020b3c3cc837508fe11f408f81110c6204843ae88cb051226e41779021124a1b7436d839306d90bbe3ae88cb13720bbc35183a91f92451420c89132a6624cc0fd8b0706a526e61aa877685031e641ba875d08fe0a2416781110c62048446585c1050227bc26e437582360dd2430c9f51b4514c65f18531181d0dd61ba886106ae1dda1bac47f08fa0dd443082cf023e0bbc6db824f049a27b42a7801b08a2271c6cf825d1f924512430c7990eba0a24167811f0c62048443086c113720fac5e889ea93730a242e089eb0506234600d824c8a0754d477343758f3211fc23e8375023e0444318812105de26e4a0495e3065a140c20c88d08a07140c6828d85051a379a281c96d09ba0f749658a6f0a9200544ed84cd0966140c10649dba07a44e414691ac937327a4a998db691a3226448943758f321d7423f847d05120b3c08f81110c6204841ba89e913725024af183a7065a0cac1b8896c86eb276c1d3893306ea2344218896d252d24ce02b8933041927de9ab8d7c93eb116c95249f3a2de3e0412d923693e314543cb851c93df0ea40c086ad041a0dd41f549ed849e370412647778eee27b414a90d493db3f341478ff493d7))) (q (ReplayFast.packedGroup 6 0xd7c26f86ad075223b42728413216a0c2400382a505520a24421898703ae0574950815f063e202cb0f86e9059657846f681a127662de2374c3a905b6091416086f7005a0fac05a86e9219711242434987930e494ca53913ea19342d41aa85c7292a316455690c915ba0b2c5c850c998b22f745268aad218f05cc48450c585b6420424350bd9dce3cd285dc395162942d655283570e7a42d4710445f985231645c88c5708be312285ac339062542be04094cca15b3efc24350ab8826122a7c7d1231f1e095c8bc50a9863e242c47b45fd9bda093c4d287bf0b2207ec0fe85fd09ad428e84f90a3012623da84fd09f28e1428e0eb93970921427e646934a998b250484e8712862733141894aed827a2bb2797cf2f228e096c867509d86160c648ee909784ba3d8284acf2f061e3c6a848c0bd020d21fe43f8624998b33148a1830b23b5422e39787370e76263a486c5b7121929965328302a1033efc3ba89ce9217242cab14ac1a8e22b04259507f81660dc4143507d88b2117493a507b83021ab47e18b78905320a45854b6796ce0e1c5a2507384760b8c0e581c512023eca2dfc5bf269d41c60e3892e9f67072c0e288ee89d713ac2ec4915849e14ac36e823b05c6093c12689a50a56006c00e89149e7f3ecc9ee90af096e426a6ebcdd71e7e490c20c925a923302bc48c42078b820dc410388dea0b716b47f44ae38dbe143a03ac42100e90be636d85148357323417c85df035657a417b8ae28a6323dc298423da0b608f2836ca23017a2b2a834ca4701762c2a82dc39b07322c9282bc2d30c620b227f0c4470d4d2bf63ad851c8e831d047f08afca0ab558c37394709f5f175433b4e1f888e1452595c0e10e110e2e02b820d071603d401646098c12387a47ac0ab11e92bf63a08fae958b04cc46b495d92ba2bf2260c3a72a3232da205c4090816153c59540218042124c260495d92ba2b12826c4cb11d537ce4b181df051e1c4a303c60711913576236820c930b4e7461646099aba0c2c6f94607800e181c3048984a097252c4ec503987f6100426e5037a92a2dda715ce2b241d3f561b88fd4a06757a428949bf8d3e26fa4edc9ff13b540ae2dd934482ff05fc8154c95992a33043778cba93ab27547ef50318b5e3fa2817c45d1f1126ee05189baa05703e4959497992f24212489d53d12261d9a547ca8f1dd5409ea4a8a22804347d40108f6498ef16bc63b44eba61a0f5206fc0df09d5409622480b4815b02b41065023a3e6403c22e920ea04347dc25b9208a03b53c46469484a0334a7490e4fff87363ffa805c5950dc14016187831b20e13ffe1c18a3a9963483c65891f29e171cbc2ca4a09800e1b8439794f086db0db47858a089ff7006cb064ff7a3ea3fce7b2825d21f13fb61668dec9fd74c0c9484fe98ae2562c11c4fe39ee60c747834fe184f215827efc3292af20cb27c8c15d0a5132d62b78cb507ad2786008840e911b22344f04b05803a3e42521c5cf12c5284e52180c1017e284a521cb050176290a7eac5c10dd13f4e2958b2c9f9f094c16449bf8e5e1a744df4fcb9f963baa13ec27d05913f2e808825d1f993f2630b89cf01f655227e3d10328aa47d27e2cb5b16a6372ca0b8d109f8717f41064fbf8c2e3eea7dec0e901b93eee07d82c89f5f51d42b04f9f85720b4a7cec081148d3e4e42083269adb0ae46b64f91803606b44804f5d9ba617d2785c293053243424dcc5690ade484a1b6c9b922090bbe1778f0b06da44127acc29121a1045e6578306821f043c08b84369cf30b7473c82d29eab3234a7885149cf3044416442ef9e160bbc73c4679823627ba339c6790a7619ca7a9c5d318513d366b281b494db0af482a4a1994da020450c4f418c8e0b4a79cc3ab05a53cce0438f318b4a3dba794cf1d1ec60a647b84f238eba0b7249fc93f21ed3c6665783049e1b32349a24f0ba00e43dc14d91e89e07237c183854925d5368e10681391b453bce58a838517e93bc69da83b70ea231aa774cba1070e2f3216ac381072e2fba169c2d301d20b52666c2e3199a09646824ee7a92a323a570c6a30c8e2b826b2c5571ac936ce6d982aa9d5b3ab475c4ed1a92a303a5d6c9d715650ec6a9183b117593b3e0748d830bdd3ade57b85a315f13ab68338ead1d6d2bceab98af29d8b29641c38a389d872fa41c38c409d733ca4a4f4eb79d72419a757c0470392070c4784c038e620b224c3c9870b46300a5a1cb4316c20e1c5cd49ef9f9227ba756cecf25712b5630085ff15a92b86719845494c305440a78a60871b0e34570839d176d1f5682687d4871b0e541c64e859a7e4442737c2f525e539b637f86f913410a7e060829e9a3707ec68d4e658b6e1e3a730c04510ea036a729c3171a1126ce39b89b29c97239426f4e4380824ffa657c137195d38fe6aa85f49c7b03a46d685f49c770ff40704e37886e059a4bed08722060c448dc497b92f625f422d845d212d17c62bc88ed0df217c2719c247078532de2dd844c98d332dc5bc4c4399ae155c7ae45fd923631a20cdc3a90b3617f4106819b0a313036893865314cb04ec09b8a6506012e9e6218c0c95ff16ec229468b99be1c143454a938eb21b2a4b9ca93174e052457f45bb8b7625ca710d495178538762dd85bf12d912be27984ae9c231a2caf54e09844a4fea701d5ff2bd50b1e46e8dc5058d) (q (ReplayFast.packedGroup 6 0xeac0038cc51b8a3efc24044f1800e0b2c11286f5049e007c55981c302be120426e851302fe4094016420997ee016e56e86c105ce0d5403d8aa5000e0a941548d2909e20c7c10481af0a22070c0ae815f1872137402d82db07563efc6628cc7016a160a02dcd29000e0a94154828901fe36b4240817f005a02d42348987292a016a278cd290656242c75642098dfa17942f686c10d92001c18f92cf04120b6c46e876913061372104c6fd034e36b41008209040a120426e851509e246dc9f944f188ee132411542e795ba136436482e706aa01ec55282a50552147442185131066300465193f7063e4e840038d5b0ac6072461c81af06120a94154828901fe11ec601805f012a25bc95884f1199a1de46c2825b1901300e64681af06120a2479a8c030a0630aea4a8ec298073cd47188e190ef2247c601809704ae3d2a281c503096e35e2281cc2b1a9e11642814d4f9f2e095c8be43d19e6a0f447c78e19123e353a70cd11921b2446cb1090e69a9f300c6a7825706fd0f461e88d799d323cbc22c8779012e46aa1e8c3d1096e30ac6a7837f0c8209748eb4c2b985611647eb4d5b991655845714c01854a144c6468c8b06aa001c11d8dc504a60b8c600801d1e060caa6a7c5752ad608e2173c07b15ba17b42f28aa5054a0aa414484d9000e1bc4694875905ce328c01186fd0222069c23d8201016a331c2578511259e3ab26a0c6f11a524b3c173c42119461bc4209830901fe3b3c23d8d0305ce333402f8d411d4635cc12e8ca49a83026422c849728aa3202662c1c91989300628e883303923002694c23b05c636b447382c105b533160e18c01987208320fcc9991bae077c38989410d56122c2ba809701fe07e2270c4e106bd260e4c1851495bb01ec6008c9315ba0d7ca7582a9054a3184651d0ad05b5324e00381c903860d7c1d48c392a8e083261cc6f50da60b6a615d12d096e44d2601d15722d245cc870914c980301ec56e851c97ef147403d4add80f617b42f286fd0e062b7416d87cd800e0d7c4d082c10c8e0bd43e64add800e069c4d0835e8cb7196ca784373841a0dcc78c4ab58db637e2544d56f2c312a163a58d4094f32bcc5984a378e6238ea4e6cd4f04a1261e66288b793321c4c6eb81df012e15d43bc487f8caa4e8241bcfa11ebe3df47a896211f3120768e591a3249e588492347439f5a1e4412e87428f23450c615911c8e874a2492984b724f51ce645b92348dd3223404380810e711a9684082da8cb34bd465144619786118479a463b872e0e045fb455385920b6a25fcee9072e0e04600449590fe4ed2230d0bb0702525c5fa4313962a0e7462e42b594f20e1c542414d991a51c41bc83770cb2386203dd49500f502365f48c31070219d203dc2a900f64ab4152814d292e075c2f285ed0dd22a9400385c7011a1b243608dd327c21cf436b80e1154235e49d983131f5a135c2308553010212fcaf092a9092a2fa461b8c31056a2f6a2a9ca89156e2a3415a8ab4897f28e451b8a53056a294224acd2904ba0fd2230c355048e2a045e48add16f9023603d814d0dd20a241b084df09ca0c24209808d187a30fc2d18d5a811b0d7c15481d706c20c7c40580070bda179435383a902be0574184814325420a94a4b81af0512171c24a82db02de091412382c11de200b437b876901c21fb43f887ef012a02d431d86a50cbe1e4c41b881d10f210bc3a1848d097e0eec10b83d108c2023455d8abd0b461892046d4cd03160234040877921dd12560eb831f10160ea40a192a10596069caf0822508f637b495481a120f634a43a189cd07ea168c12e94cd15750fd6929903f08b249ba03dd495268e05343748aa5054a0aa414484950752154c1b084df09ca3bc4184947d0986104c3f687ef106e21e44c38143259e22ec18f90cd10160b2c0d3847b1bda094402f8b3116f21604414848d0222048469484bf20f634243a187a70ec601ec55d8abd1a222a9a03dd4cd00f609741fa92608aa70d546e98b310dba26a224ac14d0dd22a94152835706be42a436486c11ba60cac39a86db259e22ec57f873d0eea09344e78494829b525461c82a91926075c0a188430dd22a941528c0306aa0c7c26f84e50ebe587c356879102de05347788b310fda0e1c76287930aa62a323c8c8430596578423d90010f21300e601961f06263ba45984c03a542075c19c90a309220894a788c0305b530e664986e9154a0a941ab835f21520aa40eb814319160a942e394952c3e1cf411d8c3905c60b2c160816f029a25b43a586cd076e1fac442946508ca3b148578a8c99270a9455286e9191643541d48c9306aa137c272875f0e7a53ac45d825105960b0415f82272169324e649873ca1ab0d5c854832b1176094c39e414d957e31b452c80810299433e0d085089af30c7c6bc4c9386ae024c19c87d5292a324c5e68ee115c943263e6835ea16b108483d46e9a192139426f835f0dd242d415485c7219e075c0a1831f1016435416595e108f6068422fd49508bd43561d485ed000e0b6c12382c10ed203843528743292a2ab48578a4ca19f42d437482a521920d7ca3e84e509be2a942e38987063e4b3c866847b292a433a310c5a30c41433e7798c5902b63122866c80b0302001c2f685e50d4e0ea416d8227048e0afc3b48437041a260c0d64987a9d61cf2374d0c90ebe) (ReplayFast.packedGroup 6 0x1d7c645815f25522e747ef8cd129ae0d4412290cb0cc9334666393790c2e3eec1a383ea973b0bc4a788c8d203a1cc47ee8ae799a23eea516c2a510860d14ac6874d058605740af8513191a3f7c16d80d72a8e07e23a6c32d068b34cc1a2452984760b8c294452f8b9a2ed42d18fc6868b2b9c16d83ab05520a941a2852f1086322c1618b9d09222e8c5168e0b1ab606846ae874d194535760e48eaf218224041294d5b9916144c2e68ca31fba334600d825297474c2426f4b9d85520a94a788c8d0e62144c9508a3b85921d369e385a8868b2b9c421852f253636c416d82a510864a6cac382c32536121c65180fb068a07e451d4621a92a31aa297cae705b60b0c154893f17961d3449f85c7173a14bc5e484bf2a8114be5d186210a5d2e760eb8ca90a252dfe5db8387173924fe49f8cd1220e0c6c8274ae79a660b6c2f685e5000e10b42d48d5b09bd282e393908a8ed30bcc17a8768858734cc161851d0a6710b42d442c3885a0b0c16d82a51a66171c144832d268e0aa4505848701f6185c4c18533191a24349cc4a0b88262f2c516875114161a6c05e8fb9202a3f344128427201114ce1968b0713522b9c299885110f218942d18b7e9ab70eac38186fd131e350616090c085870b0c049469ba92a2b92161c2db1a660b0c34d851d093b2a942d442c3875634cc19481330586322c3af8f0304e21272161cd33065204cc9f482a50586082c6a08ca927324e4c7ee81fd130535067ef8551093b22ec6a042c382664fa411383ab0e063d5426f92cf11be356c161849d12a608326add601218935061298ca28ed317b43b48647048e0a944824a3ba53e4792353c1fd04551a6e69985ed0bca001c35382a524421da416d8647048e1a6c1a84a1784b23cf2024c04913ea00346a74a0f941e28ec1c28a16980b50ec02d404f802a013c6024d339a52122a05ac19d016934a6213805a9a333b94771831d1df91de63ba89cf0ef1261e69981a1130d344e8dd8476999b13342658fc2977f01a42118c8894ff1d143fa48db91b6073a517c0e508cd205e40b8afa87a30f444a04029945e2f0c5df8a7f010200a2662c15f0b0607e2649c6d3122928ce0fe8476941728cc3108a0b279628c2601c51303a92c460af8b10946f28dc4c74c0183aa4e5c63a4bf7806e010477f4be79b5a1c0c8454bad896221fc1954add83f222ea516cbb5145a0d0c5d94ad79086322c2bc95d125d611da56ac0cf01aa00b2230c6f90dfe19fc2304ab384760b8c7c849938672561240bc04b2522205c0988376821f4a440878fea930f4e8469985510a19087610e8afb029a23da41ec83d09bd260eaa58486922b07f40fa81ce91f7140c0b3859b02660d4a46ecc8d1152114a1b9c33b067a0dcc100820c916b22d446e48bd917a0e745f348dd863222de7d88257231d22d618c87cd84ba09647a247c5a222529c90f47bf84b23c023bccded049a1efc03584768e532b5470a46a981ea1f12105c729041519b665788de8cc752545e48d1916f912a639388b480b712a4363805a8c774b8466344a986c2016cac48579000e179425481a71cda0d7a2c6c4010d5113c612b91748953001c15286f90cfe1bfc65184618a561da21e8cdd706321c4a03dc78f1ab9016e02d807b06ad0c3e013857329dd0b9e79a909d1e5e0c3c10bd0f1217e096c78d40c387520afc19f81f880f701ec16580c3091507e60e481c3041901ee061805b00f62a9415282a90916048426e848109160ea400381810d5a14b441985ed0bca239c9d2860f16f2427c2548515038607e43ea83ac8187030c16583a900f60b9c3608421090e185c4e7896d11ce2e62061c05b00f62a9415282a905120b9c35786c90d8213646f180c31c420b6c088847b0242085c79a83d10a26323431d43d1a92a1182061c2db01fe0ea4210811108f604842c682171e6a43a40618513191a0826a4a84be81871ad479a81af0752001c37594970a22239c46c8cc70c322da427885811e32140c56d802f0412427486c89f51e5e08b404b83bf0b6219b4331945d0185082679a893304120f447c785751c31085e1d4833f041a20cc37e82168b1b024c28e88e70c322da42c6897f09e1140e00988fa89e3419c7c382571d71117e405909f16f10b9e02d8360842f239c295861880b7085c0d782e700b60c2403d8aa5000e0a9415482890902122c76884f101e203fc16588b7038605740af8ded08d2137405a817f0059085e173805b00f62a9400382a50a3a14542458703042e32341658121122a3cd4a4a8ef285cf01ec173845f0a060b6c1d58c8b000e0a942108ca3090e144c6e289cf191a33144c995608a07117c173807b054a144416d84211946121c69489cf12ae006c7ee445f85ce01ec152845f0d8214746948ca288bf2fdc17382db00f617b42f286fd0e061f32173c05b00f62a9415285c705960b9c23d84f1063e324c0e183770d92117c2888c01217913c61548225003e001c9fb8d7d0e06069c10b81ff17590b9e02d807b0596104c1848aa5000e0a94154828905ce0d54360851d0bda17946d68d4105c6340c04f889315ae58a40dc8d1285cf001c1af851d042f0ea42f68db68413085c281405b80b62b74364835500f62a9415282090656242c7c38f3f04b63004833420980b62b7415482a5154a01ec1aa82e70412210c64584f105b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc074835f0ebe53ac17a82f106760cf44f282d30222048410684270afe191c4de49e586560bc4a7580e90ebe120407891b1024208344dece7907d617044de40af93ca046c56d835f02220484195833906760cf41558051041a02bc2108e1495b7109c4f2c35f02362794003832b29d60aac028833b067a0444090820d015e38547748ada93cb0cac165811b05560444090835f1cc60cec10689e518e93c2e282825d1b3d3c0e07486631c5b088c10d8a80873338b41cc4f01844a07540ae815f19393bf656683991c5a4dc2777c4d109b92bc62bd805a958f01c40c148e19a36238468d88c2931b0cec4c6820c87332b1c1cc838315e13ba60748421090205fc271497f899a25fa771c8c71faa0faa115c8e70a2a132c11549b39fc226ca767cebf18953726a729032993b32740fc485d93de1f545eb40f3855a01dc1e180f310b931ee4de82c886f73a341bd88e095d30774612825d04b6372479746138b1e103a2cfc0070afe2caa282cc7b15d1080636186bd11da167c51486130df210c2058c46b01621414100454b8e0a152a762c6dd129936fe36486c108ee25b40588dbe922f02bc10085c1122d3abe255822a9d5b0f347c44e99a0d6461425c917491cb23949844e89884e5162742c7010df60802736ce6d08f939ce8f191eb096e477a736d3d3117d38568928e1487c315f41f043c5a3e60f148424e3b8a1e1cc42f14e33853a3c7a5a2c0b108a114162828452958f2b1c1c28b448a3f151428f4dbf8a0a2bfa634cc69261125de213842100a244946df436f815e32bc1b78976932f0b044cb498d815e0dbc4c68f189c6315f46654a0b9416135a70cce2f126538567ca8ada9c233a143e24e09862e529a6fece7326c12b3e39694c89593425418583191ec111f65678ac908f937862d38c189b6f34fc6fe8e8497a313ec5e84db1a0fa116c92448639ada218c18c8d9e9b37226c0ef4d79966e0e645724d6d90c2366a3b5c5730ed517c639787250be13446a4a8bc8994730fc6888c228a0f54649ca82850dc6141a310d4950b4e328c31045a78b4e168c60b4d41853a3f6a4f5c9ef1ada27aa0d9c57b03650a7e2ea829e9a671cd43844ca38b4a3062376c61d0dd9050610181410d51312e3848f0b1655243e487901e987321ec99195ac979b115c4fa4b9fa5e25642586c45721492ba67c68f8508b63bba497c0dd039624ba564c39915d129e61cd94649477144c419882f09923a2251ac0dd009641c24c8c64f0a1125f6a4a8a3092eb0e4c9ad493b805217d2487ceed04b63f9a45cc0a301f9223601496228ea71484292852718951a2e30694ca8ccb092c33246358dee2642317c9e92ad22b8a304c3771152243a055c28718ea02ac56445e387d6165436f452fa7ae2eca277cf09068b423c12e9050846322340408a0e843b1d4c45c41b5a0ca095c7874029805218dc69940298c6e08740da8029054a56241188ca2843b18dc01481b50d060b6c1d58a28836b06d431b82c2836b001c10e81b50c6a17a42f1895e836b0a940148329065a0b6c3bf894b1c16001c6458843036a0d1417894df29e207f445d8fce868b0ca419684d909620d149d7874314f10d1619682db0efe001c61c8a3a836b0ca4196851d10663d5461c81c911563f7a014c029036a13bc0da8029068a14bc2bc82a9054a1a2c708868f05b6075c3288653270a18248da897d0c2e2c3431d84270b9914be2bc8c330d1e1a342f582db1a8218221a2c029036a0d14277c5eb0d190d165e580290af20aa4144868b1c221a3c16d83ab0dfe104c32888d30c2e18ec213852e836b00a436186bd068a17ac31781b5097f22544694345800e380c16d85e50df225d2014c63700510ad66498aef25360e9c4634029868a001c014821d8bca17b46ed4029856a00a415481d7054a109c216821c80530ad41a282a51c16210c04984bf09224a6c61984d927421d0c01444bf929653c215ac84305b60d1415285c70a2632a426c82db085a10846518427090e0afc4e78c9f0a3a0eac15a893f097e2b9c5cf42b583f212440b6929b097e13bc58394db0569059696792d102ca3f72304c6530c1224ea514d5892bd61b0c35e88ec843b2cc4049821c89df28d42778a288a9717943818de0897f28c45408219179a2e8425f854a973f2f1c2778b9e992753b449f4461800e324a118c23108c10abe0d082ae8c2b18547194d71884635c20abc29b02ad211e1498846969b0e4c5a6458d8c26163213ec5c320fd03ce079827c98c3034c7044927846a249a4b5c0e912d52ca60698c6092a707ec4a94a5d8eb22972103ca6d040d261e4c3854927412bbe49f8db1253527764ee8b2915dd357604b954f271209b26adc6f703a905a6009816899a352545404b9d96060a5c7ac4a21817a288258cc33301ba525c1834207840e0faa573cf3f1d7209747c344ada8e212b4259880b057e04e2486c421139d04ee181830102764e62056c90d015a3f72516c04b0666059a161c2c305b9277658c8aee858734cc1614769a5424ab44ee81d48e9b12dc86142c3858628b43a6834502be001c152949706520b6c3b48fdf2ac6154467990c5198e3f7430b8ae6945b210c3a68345058605740af82a5055228b416d8cd1173a5582668d2ad2542001c05a802d19a251b47ef4cd186520bc48624b9d8a8e4ab4421958d0652) (ReplayFast.packedGroup 6 0x260e102875b02e202d44ec8a9309be23c424384cd266653944c189a113ab42c480290b7211126860b882050eb602d438789d915261cb426f84cd1c5a2f2c4d080b71292038c4be8d1102121e0c3f793b4934326f44998da91a21260e05a93430e1e140c0e68c1f276603ec6d948db800e07ec0f982030f72236a478c0b513b22a4c27284df2686108447246579c2637b49874205816a276454982050e121b740b884e509be10849874205816a1c2436c86dd268605c44de8205044a034c37a84531c5e195a37ac5032785081605a8709040a0b3436c86dd016a05c44de8c930dea386440d84211dad081605a817104091bd69a1870f12624d141554205937a081232bcc93126516564c1848a880b1b64a27420580320b6a0ffc0d31f6505c60ff8327040a14440ff80b512b626f4196867f0e021bec20281710b2a02dc04e86568b2b07fc2ca832d0cfe081438086fb016a256c288840502e213942098309137a0a2415589311c5e3f1ca2a842d16b1195e06980d5038a072c47890c082e355fc4cd8be3003a05c4183440589be0ea42024595840a1444a3881ff016a256c18489bd035e3d6c82790f921fe0ffc0958a871c8514ce00387b91a3510167258e130d5a37b438a83ea87ff413c87c84b921fd08160ff80b525b6523c4ad82050eb64d34193947110ed08160ff8327279202d4387867f07724b6c0eb9419291e256c102813f10ed081606a8007019e00b4151855305b6525c122830683ff02d4003815d03fe2b3c10280cf1566071c0e086292181081605a81ff0e1e523c95686870cfe05740af895b040a0abc8908876840b02d41559419291e001c10282db04e60ae413a802d0ac216541ff84050911081605a92ad159e5064a47875b269a23a443b41ff8392070c0af80b512b607fc85082cd231a2a94860823b1fda0b8ca2889a483ff02d44ad84e5085a02d44ad84e503fe02d44ad81cd09ca1084102834b92620aaa125d495153d081640d82da83ff07240e18511016a256c165842109be239429989a5218102d62f580b5091602d406985eb137a016c2f285ed000e0814af081ff2552120412582011bb5092e2e68ba72419081605a85eb137a016c003854b09c902d62f589bd00b617942e38029016a4f2466f82cb127e0cb478140b58052047c01480d3044a17ac4de805b0bca17b416580b50e0a1bfc37c92ad272e35141a589e6816b17ac4de805b016a1c0c2d440b5800e17b42f285eb137a016c6ed8029055e034c1128f5102ba057c37a81a708f60a946638e750652525c05a802d049626847ef866d0cae081443b424b800e03844ea83ff049643a27a8c02908f617b42f285eb137a016c16585c7054a525c7a886fd1e06001c94d8c9309222da44d04f518bd626f402d85a8937b22c44de8d338afa55324ded4091379307e38781f9254634ca4decebf1d120aac48a870f126226f423b8c1e937b3a2468d82ab13b24d0c75f841d07ba4b2c2a385490026005425988770eb225344de86dd091639661668286983f109c240481b939e206a595c16f076d154e151855293b31c9cb09486586c239641af453387520b8c1af8c1e897f43f422b9104803318c400c434f8122430200cc007059a0d3c2a285470afe006425f86dd09be2a948608ded261e093a25fc007069e15fc2a2854700321d6c44a83eb124a1d6c1668f50869f1d6c299834f097e1a3a1a7c5330eb60b3407480070e1e2cac1f389d90a9e1cbc39a834f03960714432873521822a844d2930f09bd0d3e16680e905560a1c00d802311ae21d4860824d069e140c68d4533a0961d6c16685330df626747a8cbe31e9f2a948604533859a2b3ca4785f9119214cc0eb82ab0a060a1a299c75b291e001c56784550bf21c3433d934d268a03540678533119212047a78aa10ef211dc4e281fd03ea12440e94f4f81d24304acf85949e974a5435c49e187ba4b2c2a289e0961b42cc58690989e8b41e422b9074985f14942918c2e9e7b046c0eb4d55808a04544664b5592fe08323b4c2b9218116f60038768825f04bc491427f850a09fc2a785bd0756115239fc7370e7e082c6aa94188fb7553ca4587da944328845aa4f1b8d5a0d7a78cc11b2c453ace1a4866c98f722342454a6582be01422cbc1fd033e31ea1b9c37314c90f062a485450b2d05861e0816093a3232c4e8488f839a27f23a4c7491d66223a428c85103d2509a565d49515953ace0f494dc8d2f086c34b8eb29e1f05d47a74ee98432020c3a8941f2a292d5e2db9112843b03a45ae8a7116ae08745ad4ea98a0a367c6b68257052e0a647f8410f839a043a5afc0e916be2d747e28a7084df16bc1374c1d807a3074a3c4a699b2a29a267ac22304362a7a174cea905d233d2490c6a11241120e95b81068903120407484829daf046c24548fd91fa242a563c4d1158d28ce03180fc86ef237451983769d9b18dc24548cf939e11dc0fe81f504063b34467414183fa0502731c58d0dbd38561a0824e98eb18dc02d49bd8596245c6be49779202255a057c0af044a046c6be938d1a3606841af832b15820cf443bc4e51dae137a41fcd7d1066075a276c0e9292a30dc61e8ca317d21b54276883f10ed02be05782d306be26f4387800701de046c195833906760484106897709c9243e22e890e95b7146439e49e589a2138a4dec32b000e)) (q (ReplayFast.packedGroup 6 0x36ac20981859c860c5c89841278986080c93784c924be016420b83d70fee1d8c082c3f1265e118c8bf82bf20e5038e744924924de48a40d7811b16fe429c020856f016e3a8c75284bd06361bbc531874f24d2474c09f865d096612c44bf8e690992038c5278ab118ba497c10c93e5020a105c42581851c86049c3b84a8b9d4612f425c927724d219445458da28947128c649c51d0e021bec2e483ea96ff3a8c0258131839a058c097c131025e4c0a578c11b114125fe0e5897f1291028e06d892f014625fa570c31d0ada18fc25d95f7106a20ac3d788811f5e21ea4bbc21b076d1cee39d8976946b0b9451a429f87460a7a56bc06b2b6529a61e58a6893cb03d4abe41a38346325a2f4c5e915e108ce074823291f3071c17288f8833700540cd49e3a67a3bc247dc3a915c112b61d484ac802f005c47d48f1a09a26aa46ecdcf15ad13ae2b784ea8e83001c3a0488f800e356a428d2e311b90b5616a8b7e87130e24a20479190a253d230cd3c107ce1b6472c44e99d72223c3c842a785ba08ce30c82a705720af41d5811f0466324c37e873c84670a94153823313c6171c9a383ab057a0ae49ca88f11dfa13a2478d63508f6279447849e3854e0eac15e82b90c32047c36e8c9319320d7c1b089e309bd326615382b9023e4302649c96d218124960c0835e918f479480781b921090a9e15282d2846716e411982250c3202d4aaa8925054e35fc14194671d1a35f41068013003653949cb85031c7a0bc426988c6924b186405a95551926326437e82bd11ce26744924c939926326630c80b5044a16e408d94f89927186405a811f2aaa0af415c88e721821b041af4619854a17d22f5c6190bd6271a622c3851e6917ae2f58d288c33271c01482a5016a047c58383850dba3d542d4438f8e8e0e3a2d9c5b30c311d5e3a88757183130ce3aa874b18890466ab884f30aae5814259811902712f4e2108bbf88d212025a6d061154a2d3478b4ba785523c625d2c45b19552d66022957a969b097485c4b3b8b1a1202597c5b709e6335c9928023096623a42a487030c6655823b2c0590eca54e22e5c60b0b952c4674087cf08ee1cbcaee4acf9cc6263a045c08b1b4a018c032894880df08ec1718d9d00d601bc4a44a8b8ca225fa51ecb1b08ed28967ff8a2493cf484490284b723e518460e6870e880b184420242e58236563c30d8a3d016e3ce414482a92812340c04d889505ca0c2468487a910d6568476c8e5513ce56b47694a879db21bbc7694a3d9a6222524f3d55b1da526b682b82dc934338ac8f243b187624f5c5d54989969a262459d838317492626375839b165d260e15182bb05a525869a893f091e303a473c81210b7223d414248db9cf2069c1b048c796222a0a1b9c8c706e506a60d484b290af08341be8eb307d50e3e30085d1071d20a639787270a5638521c2c83b070a2a2c41d821110521d5c9e58bd310ad20eea4a8b0a84c7021c10d87550b4a098c1db481f8d061cb63ac8c8688870a8c7cf40c9a63a1eb43bd87a7100600ec2d68099088650c499380c8879f1c141e78989193216cc39695748f730cb43dbc329009607349c3478785720a8c40f472d8af210c42da89608deb0d8cab34315897a0c522eec4c9273912262109532883b15e4a398ec912e226b21f1c57b07c50d2e20e945880cf019c97d43358842582a102d1dd21ea2a9484b41d98d462a4a0c9c4f3001d043669683650f6e1f841d240c795fe008c4744019816a26f400c80c7021a408a0b8c3eb086252d40ec40c7954a16a44de8aa51fee26f40b88193003202d455285110df6073410280c708ae48047b4825d097d081605b8d77268a52d404f8430818f2a94063410d869638ba063c0b51ee208149094019816a04349098019018e3dc4102c25d2209031e9098aab220a09648b34019937a02d408691f7202600f49098171051206bc063801910021df441d9479232e02649019105126209740eb8c331ee1006605a89bd021a47dc4dc8e392426064c0b88007186a0f547b88413082a47f42e484e5003212245df90391bd1031e8fb803d137203fc063877d1002047c70083d4821b26f414486eb035e04348fa820520120cd42ee80ff018e1df42d28dee8bbb26f405a8171003242ac19ac10d138e26f42168ff6840b26f408691f50bba1bd42168ff2821b0a24375810d040a177437a82a3066a010c12e8d510b5e10b47a34335885a434419a8f1c8deb034c0b880b5137a302451e83430032302a2eec0d302e202d44de86f4840b043406980b5137205c44de91e7040a421c2ee86f58826006424545dd8512354c40087af1ca6440a102c1cd2419043605a89b905121bac0d7810d202200f410292010fb64654498920c821b02d415580b513720a2437581af0dea177443787ff186a04341028aa51dd51bd62d6810d821a24c487e825d154a3da2086c171000e075c8ff80b3001e4c14679810d0b5113b6a158786840b0264134948b28f1064e05a89d915264d0c0b889bd09ca1ee411280d308f61bd42278e2f040a346c6308d7d032621dc24684ec840b1ee406980b52686276454984df02e2089437a88f1040a1cb438781c311b6083443b80ef26664ecca728db291b74c1446d89398596093486047b9816a276454984df09ca08143ad870f1d7e001c210898310ee080c3dc89390555) (q (ReplayFast.packedGroup 6 0x7dc04e809b013e010c1728ce51a0a336c6858d0f05560c642c3864104ca2eeca9441f78512340c1d383ab016e1cccab382e9154a07dc7698d8b1dbe32ec72d841b1a4d07de68180b705d200f40fb84b511260b8c18c8ed904b6330225acd03016e0ba468494550f52259c43584b51d46106c65244b585c609a4543825b192907de6c28d731ac63644640841b0b5a12d208ec42109ba1084240847108de2f4caf784c909a2133c20086b712a213946d586c303ee08344a48e5f0862001c24586fb128e144c57186e30af22c9c3868989023a35b44f78b9a8e1b3fb47a7411d850a229c08e90c083ef36ac272895107560ea40fb83a70e6a20bc38280191b322974aa985c52a7a37fc28181ce8d6f3a1441946778df61c0429546738af2189c2184603899236ea23fc75508fd16865488085010e281a2c4c4bd0ae61f22137c45b04dd16066e093948a3357a49e9851889e311a49a744c397a6392221cc45b26350a4e02084bd07e502be74780ae84df0a742d6809926de522c66a40a185260d94050826e886b12f42b981290c8216821fbcf831eea21247ab43f38ed6009a0d8c5b703610ece2799325018d0d8e4aa8923125d0bb69808d70854319dc83788ac84db0cfc4d24237922a23820c3cee51c663cb20b9d5e31315056606681c10b36248a0a9c15915ea054c0748bfd1a3e1fb43c98a8d023e3d8c0b9808702ea09b45f24173830e2ae20accaf502a605645528a8d042203a45fe93b50fd61ef40b982a117d1061e0a58bf482e72a345d0835517aa05cc10880e917fa4ed43f687d30f2608dc0a18187010e095c5f2950f04db13645fc423797ea052c277415986122a3457a814902a608dc049905082a70a249b841458ac20384476870c826321cc96f410f9a4a4b1c00980151885038e2b8883510561ebc4408a8b0471028e04a842714de0f7481e8d25207d0256071845b0ee2009404a8299203d0256071845708b600948148771012a50247e04095884e5534a7b95e3259629bc24085450a923be48228011002a40f4231939d10f6130c26487a7205a273c3b1805907ee16241288fee804b046c04a802f0ee215c407184571d12012c84d80a3021e08e43d4886b0f5621cc3d387c70ec6009492d80451f1600442d6921f1a9656b4928861b0916121c209842108c648fc4e78059153a0fc41f99175098616042588255239a0cbc1764025804a038c22b87711d120254025909b008a3e2c2d6825723ea45d490f832108864734a1291a4804b046c744877101c6115c012810f8532487a012c0e308ae1dc47448095005e012c84d80a3008a3e2c2b882290b5a08e43d387ad0f1a04c48e68129028a054c0d7810f234a0284012921e828b19848fa86c7028a2f2c35b8bc28263038c22b8e890ca647d474480e308ae02543b88015008a3e2c21c84f0821f0a8c06e409581c6115c7448d03149e1dc404a8309021e426c051c317243d025607184570ee23a240518d03149e025409881c50396180c9894131822a048e6ce931281470a3c57891a4812b028c3b8857101c6115c7448f8b006a08e43d4886b0f4e200c527811b01b202541d940a38ee215c407184571d123e2c01a82390f5a1e343d392d70146496c6818a4f045216b40d781cd2136001c90f8131023622848d280a104da009413782ad239a0d8c329814502a6048c0958aa924a20c84258897f11fa13343549072828b1d8c1df814523ea1b1c6d584df08261084261923f00b21d8421a83f0826306bc0ac812b025249448e691f50642212c43640a381c6115c7448a4f0ee216b4098909b063a2ac47c580a3103606bc90f8299265a1bbc3d687ab0f521e34439886b02aa19cc54495ac9037090c08d80e308ae3a24098909b0ee20a24527887b0f4e036404a87a910d6200c2b883b38b5a147428a86eb09ce175c222861b0765028e2b885ad0146147428a86eb09ce090c144887b0f4e1ea4401886b0bae186c08d848701b2118c04a844481473e2c2d681cb243e0a6499687a70f521d8c43595ad0c362cb408d93dd1a06363c05191a50cba206c8e64b2d8396071468180d30916121c209842108c648fc4e78059153a0fcc8ba858116592ac668181150e9d04c607184571d12340c0988a4e825f04bc74e4a8b8baa430a531c11b00dd293e071845b08ae494c744903e8ee3038c22b8771223d212e288947090370c6c094864125751dc6071845b1d123f6a071c0e3206a171c6d89409214e038c81a85c71b6244c414d818524d253dc7cd84272a9a578c24092cb09ba151493b84630022130c264887b24be273c3d380590ec60fdc2c4825122fd06162138a6e824f1c0428e41058c62122a071ce89249249bc5bf90a71d46046c07180dd260636743a78f9b020a49dc28e87010df648a48988317024e104c24085cb0915049e14494a7097249a412b8651273a45fc264852b10360942082ce89249249bc08d80e301ba0a245bf90a7245244c472987ab10e60c5c25e86ef104a19cc2098cd281c73a24924926f2452072c08d8b7f214e15bc0719277024e0f3425c8a8b24d244c414c8e530f4e1d8c3b8926f1d461d3c7cd82030986132492f80590209049e751926f0e9e3e6c91481af0ee2049c4a484cd09a249a492f812b082e06123b8c4df0d8e48023a7c42d0115049e91481af0082049c90092690256) (ReplayFast.packedGroup 6 0x2e9c5aa8bc1086a00e42d88e67097a2eec74184c30f160a5c6ba478b8a422daa2d8cb55174e2ed40d8943b1782159c21a8b3d0132149c2918e410b62111440c87af0f9516c65aa943b174e2ed40d88bc10ace10d459e85b10f1637523e5c22f1ad110d65e08ced19ee10d440a95cb19b21e2e1198ecc886b18dc29188312bee33ec3e5878b10e612f40208bbb19e222cc673831b086a337409f85dc9783341c5ea8bc11d492f5625e8e76978339dc2b98a9c967b12f454e41b18b6e2ed45d385250a4218dc2fa81b11a0e361c7638ecd1cca1bf438183a71cae03ac090820d07d60a5c2698b6e83632ed45aa8ba7036215ec59e86370a922f046b4825d1936047c2454bcfab7620d43d7822f1c812f062908bc1179e12dc67d8d7b1d0e1054726829716a12f3e5ea8cf1179e333a5eac03d17763a1ca08841b1942047c7664bc1955e2f046804bcf80862eea5e0caaf007a2f045dd8e8a97832abc31b85b7175e4ecc280848b01d604843e4400d801a32b254ec4592b6e203c69b42ed882a106c74582ed19651dc64808a9d09f21b7c27a85930ee1102e21084c908152eee20a802717734c7c1f74bb5976a2e460148ecc90ab37547338e41172221525dac5c717722ed4a1d4bb981d2016c6af811f1c6a09746484bb581d21c8429381e10a4211ec5b18c4e975f12f469e4bad882a0fba5d0c6371dad2d566c98aa516a92e4697f95ca96ab2d546614b858a4e1484074847900522d925bfc03d16db15bc5c240598a4e149402c841707e12da622b843c96ab097476d4b3986560cb41aa8116919f11ec014477196f2233a0c4c0830ee2515c0c44b358bea22cc3418fde95872b0c59c8bb50baa2f3a597c365056d2cb687c845d220919362bc864d0dfe05c2582cf971f4e3e947888ef504de3dea3a3c6310e8d2bfe284846d13212bd610f951293932cd45d78bc7178227245dc4849808a07144244add92ee29cea4a8b9092ef0b2c29a4853955a57b458a453592ee29cc56e8af10ba611ec1118755276a2d8c3f885ff10a614d46244af1a92a30a256ec0e9159d142e01684ab0a1529ce0748a73159f525462c4a7394e6088e111821b155929ce76893b50fde21e43f8885312ee50347a993a892ef03a45b6875514e625dc3f88853281a2daa562c3eb0db6248a55cc8df11d51d1e44a832683bb309412e81dc87673edc7da82591f810e863a383a08137026c1d94159813605623a7c09b0e9d13a604d84e884db026c1364ab18136324a251c09b09450d8e04d8362828b026c0a24673813619ca08cc09b0231045e04d811690af026c42b4aaf81362cba54ec09b159d2a6604d8e5e8b97026c2e54a91813638da541c09b1505022e04d808a83ff026c0ff48f5813623d20b8c09b02e12a2e04d8d54879f026c1e740c78136031a11bc09b046d2a2604d8f008c27026c309498d813626321b9c09b06e527f604d89fc919f026c4674a878136327253ec09b1c75298604d8dbe8457026c1154201813608021b7c09b06dd297604d8ee2932f026c4cb4a29813628a22f1c09b0bc5081e04d8206815b026c05640ab813602aa527c09b199928de04d8cc490ff026c43f4a2181362b72509c09b17cd17f604d85fc93af026c5d641f9813607e2336c09b0cd923c604d88f09357026c51b407b813601ea4d2c09b1589266e04d902a932b026c7d94949813625221c5c09b0715263e04d8fd29303026c4d5497f81362c124b8c09b15fd25b604d8cae92d7026c70e45f1813617c24b3c09b1bcd247604d891c92ab026c6c145bb813616ea49ec09b1be124be04d8e3c9257026c6d64923813632da48ac09b1be9244e04d8e3e9203026c4c748fd81362aba477c09b13ad23b604d899491d7026c4cd48e9813625c2473c09b12d9238e04d89a491c3026c49e48df8136240246cc09b12d5235e04d89228c9b026c32640578136015a2c7c09b0b1d222604d8888878f026c1e34431813610c246ac09b11dd234e04d88ec919b026c47548c9813623a2460c09b11cd22b604d88e2912b026c46f476d81361db2449c09b11b1224604d88d690eb026c46a465581361952425c09b11a5212604d88cc8a5b026c2964139813604e2314c09b0c51206e04d88c08fbf026c95845f9813617e222ac09b08a910de04d843687d7026c1f5420d813608323e9c09b13011f2604d8b548f8f026c0e0818f038e015a1c1c39b07062fca3d9d39d01362da432a478d813623d414347718432517a180c09b0602449c36e801d07d6191c495476b848e0b4a332c21b294117de2c8866481fb026c98280fd1c6d10ee397843a8b7316e411980290bed1d960748028825f026c097473590ea4bb21bdc09b03fa0aec1bd45e98bd217ba399d42d29d230f21d4c64101260ea2386c4ab2be91ade33f86870ac119060d786411532298453e46418292052c5d7440b88d2102a20ec09b00b61072277d5671a25133e18b803f0fbd12d62b784570f6622421a2c345154a3c221d5c8c9122501e603c87a68753047c27743a788d61202174ca1314422b2a172d577055507de78682aa813f026c3828a288137225404f809a813b52e455c409b83ee0274965809a85c7025c3b241f7aa5e026c04e83a707520f742a4804e813f0274af1809a813b109c04dc09b1e7231d444a409b9e722a94171823b2182365c1448d0305c6)))) (q (q (ReplayFast.packedGroup 6 0xc646734193801a339c291852109e6064c3d18cd9029a33741b28bfa804f00340008d0d16aa5704673400d801a009c21a845d0361009e20c83d5053a10d40138b550846527469e8b55086a0a741ea80270832108c246878b063a2cf2211c48d0a4e5274087878b1a6a0f74a5d92cb10ce3a942a48ca7002a1e9c9ce8763110e13243e5441987aa0a740068435004e2d5420c8e9b2b7620d43d7949d1a6a219c6ba441987aa0a740068435004e2d5407b84190a4a52ec5378ebb176a32b220cc80d10121ebc41895bb0f16219ca4e8d3887ab0a74733800d086a2d546b483d51ce2106473584f3084651c46fd442396aa35a421a800d053a399c1ea84191cd639c40c98dd5108e390220cc03b2b76038c18c8e4087ab0f545e78e6a87ab108c738429d801a10d422d81b0801b2d5421a856d004e0004293800d08320f543358a991cd612ec695829d125e1204291852108d6310461b8cf309450a7621a8b550ada009c2408a99000214842ee8bd308d6580426e84e50b92128c26b81c902f6001c14e80b3126218a4b068c1b11ce008214ece41053a2de405b85211baa2a741558b76953b148c29087590a22525c44a8b2f17f52a6629185211532177427987a30326144c28a82b729ca37545fd83651c812a662938423125f399c569829b1ad119ae013841907aa2d5421a856d0a4e00f422e889d097a21844978a99084619ac69a8ad3053a0d1254cc45d1d0e14846048a3b882a3aea497c52717a6132474d8ad3053a3932430c5250a4230c2030c5270a4a0182335cb55097a10d422e802708320f5424084dd0992108c000866b08ee3afc2908c408cd713940f081eb03da1484088847305221d6460d8abf031229621eac00d16aa10d42b68e71007a117444e8eb507aa2a9465943d588ba19ac01e836907aa3a7c3fb8a9d0ec60164745441996aa10d437784191ca119ae20d8ec688332d5421a86ef0dd6003401384810a2610645e9846b09f2148427288e70cd61174712466b9ac2302220cc6eb0a3a20cc28980270902003421a85250a4210642ee8c31162226bc26685cb1532122a2eec45b08ba399a20ccaa5004e31cc013848108e21bac28e8b55086a1bbc00680b709ba13440fc8f871e7e3904430841b138d003621a802716aa24bc375866b167a553496594f714de152400a800d14761e9c98e8d7b0bba106251dd4f70a4e14943b18803066e329c74d8ea52a7226bc51d87ca801b10bc087878b1d7609740064b3d8a4e360498e87a70ec6200c19b8bc11d3d24be0138b55086a15b42939409167a24bc6c08d3d0536219c56987a71d3e1d8c5e0c0f729ee3a2c7638887196524be246856d2812149caa6810f259653dc2a48015273a132420c829b178224ba20cc5210f16361c6b78c8308b610646044bc18ada149c14d886715a61e9c7528e832386329a59ec027086a2d542b694090a4e149459e84bb1af60a6c43392cb29ee3aec56987a7001a3a6c3b180f7176b54e47434b3d94de34e2497cad31a6910d600084351cfa00046c694f71daa097465e4435804e000421a8e95125e31cc7604a9d899211a43a9492f800210d474a8b550ae612dc54e8bd31d5510d60008ed5007a2d542b980270002148c290841506d250447558ec11d9613cc60a4027800210d42138e7d004e3b5221ac42708691f2e741810f1d1510d620984351cee00f42108b6d1d221fdc3b18059085a32e221ac027086a10b464d478b9aea36040878d7a895f2ee45b640278842009c2098b550ae60da401e80010f163aac74a8bbb097a3524765813509e612bcb0285130a2a133460f478b8ae60da401e845d16da1fdc3b183ef1d063a2c211c5230a4213cc61b41b18a4230a2013c41316aa00f4a0880011d822db43fb8763004e1084743402788260fbc75d400196aa2e9c0d884130f961e2c0138001007a504475d8d7b085a097465640018826149c2928cfb096e5044add8001006e20b463c880508460fc46784027974e2ed40d880270c6e22cc44685270a46148423d8c4d0242044468087c989ee1f22013cbb503622e9c29385230a42009c446823308f631345b284f313b908be293852101d22e1423c8c23017e292a013c63716aa1f2c3c585730362104c1b4803d1d3e3924497802710021ebc1178d74925f2ed45aa81b10f961e2c2fa88b3097a34d49d993a109b2132c73482c3125e024a3e5c42703611e2e0d88655885a157e73b8c9b086b09746b441b18c6e06c2148c65510fe4ecc26584f507d506c6a1d81b1176a2e9c67684351a5639c429185210f16122c7208b7104660a446ea44c39cee106464d41b1898606c45aa85730f962a741b484b7167a2ebc75a8bc11d1654dc26485510abe103c4c388ba978310547634b3d96aa15cc26187cb153a12dc1b48459086a14942908b3d1a7230c42648d43082a34ba59ec4c30f9611645da85230a4230dc31b878b8f1617d424593e10126172449747cb974e2d545da87cb090212dc67d81b10a4a14846838aa518f2106c60984c9102b273c16947cb8a42303c683841b1d9a047c63c478b8c661c0c2fa44c3886a50ec0d88ba716aa33dc7338d3509863a0c01e8ea50b62106c653806925b116c629285212822571460944c383622ed45d38cf72876399c2908e491d4a10546048b51017e0a4451f82331bbd10d6a1d81b1176a) (q (ReplayFast.packedGroup 6 0x147c2b64165800216dc2058579025a066c32893a12a6213fc2808007120211ac313905f1d624bac00980b502c9066e00085b7081604b40cd82e308f2233c5ab440b8af21bfc31985ee85c715cc000812d033611ac15785b70af2106437c800712010abe29285210cd6304a0cdc5b70af218ec903412d825a11ac0cd81430ae6055424682e3055e16dc20583cd0b61123600086610a46078438b8521186e2a7c5ed84f91dba10c461f42e3800204b423487e3091a15cc0aa845d1d2a3b0470b862d105a201402c8061197a36bc6e1412d80021f8c24681550ae600f41dd85270a4a14842ef800d0902270c611845d055e10b474a8ec11c2e37ac76a8cbd025a0b8a361c5b7045e57aa1c8c3910f39066e00087e303361d4c5e98b78833700043f1857308d22de40cd866b8a4a148461883cd18a9066e00087e308d22de42928521182600043f1846916f211b4235848d0ae6055429185250a4211e423d89df186258046318a510bba11744f280bd1d2a3b0470b8b1d0c5a14440e4882d033618a44028026891b055400085230a4a148495783231a8a123433587e3259a004cb0686c30e9e11ac234847b16f230c46318a51017a2c74288878988621a323a7cbd108a2177ca3a46c3890200043f185250a4211a45bc8c128cd700049578d45091a148c292866b0d8654643c5874f18211b0e36180008cd7050c0aa81eb0e2e1484157851f013a2a7a28fc57302aa1174765448d8cd600042b983cb1a8a0c8c32992af109a004400980470a3e1a8c24686910dba1d644ce85bb08d61142246c0010af2123228fc4130646220c28f857921d6258a335c413000215cc335815508ba1e223c5c5270a46148462647898002351495787890d87194c09992af27421ab4240846b119a1b0c27247898a4e148ca8c8c2f18421d3e2348b788cd74abc3f1811d0826496232ac0092b7112be0aa8573007a105425740c59d2a0314741464b817a294a19bc5b50e0a10c457540c58a4e0cdc401886910321df439081e103da1c5c2b8829b018a4e0498d457387de19542b945dd8e0a24ea2b9c3ef09ca00043638e2487df109caf1800087b315e45c28cf8855f00042bc85b7045e28a42f988cf0052113422882af259d009e1f7802719710556000815519920f6495e8cec87b3341c0008d01023a33c42b98c7900b22024418815519920f6467d85dd09be2de49578cdd0c5b192c09684a68bbb00043638ce08b6300042918521182a139427c84308ae700042168dab19c115b62918521186d12ee7538a9e887f18dc5144419800215e431b9560881700042bc85270a4a148404f87050c5a18cc4e9851318921dc462a41559a0200040aa8d3319d905560aa84b919f6341c1ecc0010ca20474678841507de201c40983151a1a2da467b909309e6327c011851309961c044b843158ca21c145149575135e18b4218415582aa33b40068cf11a0e064e20a80e397720f62006c11d0003003400080e302ab53dc6678d0704ba31e2071ce890001009e29385252b6100060138e7101c610fc013800116aa12dc7658eb51b0205543d38763100601645b4840b1d1505569968e5081c7009c25d843f006e064c20c81551b02012c0008b551d96038c74f89290512394499683190f4e529c41584170ad9055601384bb087e00dc5aa8d3d02aa0c54415856d9d1656ec0008ecb1d6a038c205c40b1d3d055601384bb087e00dc0c98b550ae610643c487a70fee0f5c6c0831d10f6021c14495bd02a912ee0138e70887f009c7388419004e2d5421f84bb096e2ebc6598eb5278a577c29bc06500c623e225dc43f0832001c013800116aa3b2c65984bb1a7a360402180e31d3e02a41e481c1038e1c3c72886290dde0c640ae8bc6897700040138ecb16aa01040718e9f015235c47458bbb1d8d10fe01381928833009c20c4315882e016498f83148833046c0c9c00d1a01009e00081931cfa2d5420c8e410dde009c21f82991ad1009e5aa8001032639f401384191c821bbc0d783d51a560a8c6b4803f0a6e215408c8e6a887f148c2908b710a222dda20cc193004e0f546958b550a4635a420c87a7100620acafb8e6b0232399cae58dd508470a8c1214419804e2d5443d82890485064e013819307ab07340974193804e108c21f84bb17a6064c63e84171a5d064e1ea800116aa148c25e81930832105c65e8cad113a2b84641441997a600045aa85231d2a1064afb882b1102352c72244bb804e10fc1ea842316aa148c25d856d194e34d420b84bd1d0616c474d889d15c235d22d8c5250a42132462a456d87aa1494290845716d2038c44e8c31102212f44028c7d1a720164aec44bb887e108c000848d997a106c76a443f8846104c14e4423884610d608a874e884700045aa85250a420f54a088423083210845e98c09182616c426484571d81108e5aa83d52822108c21a81191a7110d625e8315032610fc3fb442396aa0f542b98001086a12f4211443f8ec60164656443598fa352469a805908ae10fa211c00116aa14845dd8c29004a3b5220cc00116aa34bc7438e95097a064c0718e8287ab00dc0208c7c853b04540454027801a009c67641938a4614842798c5681c72da44078e1a804f00340008d0d199e038c67d819319ee16b422b8b69100621a401340e3808600340008d0d16aa12dc44e95bb01c6) (ReplayFast.packedGroup 6 0x31340aa847b0c9630da062c0c500120554000871f0a4e07840f587170a4a1484071812d136a30c4611816508f641a45ad816b0ca213d40d8851d024e13642658a9f187e0fac753860f24162eca0b5c5210a4a30c42938c2307f22a7c5bc8bdb0002198438b84d918524ff461f41658002031408e85270a4204b461189b5018a0024000871f03c207ac38b816509ea30a428e812702d61a6408281a7187e12ec5d9416b8a42149461884cb07d505960b285270a4204b461185251862002474086a708ed0596290812d0a4e308c062800109e613e423584690862148461f852518622de45ed80010cc2078473f412d81c600242b981550a4202f409680e903da11e451f83cd149904b60aa80e3017a15cc22e80c5025a0f2c000852102d6122c2ee81651a9213cc3da8a4c82d7055407180c10ae61174062812d02d612040c482af1a9206e472e42af87b200020b5c47b02d506260aa857308b204b469a81b91c9105ae0628009000205ac2358ab082d705542b9845d08b200240008eab0e0a1472071c0090ae6149c2908b0b1626038c50a847b05c5038e0aa85730a420024585845d0a4e2c4c2928b1d018a04b41e5800101fe05ac2458165082617741fc84f31a923a543da80e31da905ae2b980090a42149c589847905c50316004857302aa14840c480e903da11e40628b0b160205ac1768ec683db149c2908b13184602f4525418983da0a24157852100120622157c00102d62d5c28f41ed801215cc29081ed055e11ec0628b0b05c72c041e68b14855f002409685270a422c4c55395d7029634f20f6c1ed00120554290848b045e00a4765422fa0da2d6a0f6c00902aa15cc290845d03132c2c062ce51025a05540dc8d3c801304b40eb81890002002438281e7000200243828513000200242bc8189025a15cc15780c50c660f1c3058007066e1dc2062c70527ee122a004c18900021484004840b03da30a4604822f023a04b40aa85731a5e12e474384f3018a35ba117c1890012102c2b982af0a4207b46148c09045e12bc20b8573055e04b46a18cb90972047c75d8105091613d426582418c720faa117c12d0ae60f2c0008d490f6a12ac30181911d2907b6096857307960554290845908ba3aac6a4846909e63a543da8c0f0323105476a4009831204b42b983cb02aa000429185250a4211ec23c800918c630dc22e81651a9211ac28986fb0e02315c1f584cb0f6900260c4847908f6104c0d7857302aa000433087210e3614942908511001205946188c3d18820fe40c88eab1a4215a41b4419182aa15cc01e85270a4a15bc5b685d106d21fdc60e86551d050026288818908f2104c0d7812d02aa15cc01e85270a4a148423484f3032215bc22e8b6d26c61fdc1448763183a00241f88d2f07a63a1a0c8c12d0ae60f2c00086610e421c6c38b85211a923a543da80e318b2188c62e4189825a15cc1e581550a4e148c2908c4d0312308c240845d032213cc2888c4903da1ed46a441ed82aa1b0c00041918902149c2908c230a4631340d0812d02aa147c0e8822f090d062629085270ae605540008c230902116422e816b1d5608bc04f412d8ae6055400085270a4204b40c4845908ba05ac75582410af21c14702851d1b9239240c8848117e216e41b28dde832304b40c4816b000205542b9845908ba3aac38288330a3a10640c882af03cf11ec23c893a8323001c2bc831515c61004588418980020f6c20c812d0a4e148461189b503220624a108e6903ce194430786870125079e0fe85270a42308c00086512a6e11da0c4c521083204b40c8862b17d2050c00086610e36079c0f0871718820e4400083db0ca2064429089b50a4e308c9d08419025a050c0f081eb03da50e43988a9f05c611dc4f2963501f2063c523868d0312136460442e380020f6c3289536832314844da8527184600041ed86512742106409684f5032214741c781f905c613542bc88dd0c4e11da1c7c0f901ea11cc0c7878885c700041ed86512742149c2908c23136a10640c8851d188204b40a181f909aa06044e78477255e2f6c5c5860f0c1657a41718c3d17d21a141c785031ff22d6a0c8c3db083213d429089b50a4e308c0008651274204b40a187050e0239a40c883eb0d421ab41718bda8323183c0c8809287b7106409681430002149c290886118460f6c24486fb0a1e07f408e8e8108ed12260a1812d083214841ed852718462184000851d023a2c421edd4490a422fa400086610e36079c0f0871707b6433c620839187222c2a20cc40b0a4614842938c4d025a11ec23c8165186d102e291852118ae15cc0cdcc15079a30da0b5c57302aa116474f41658ae60554000845908ba3aac2ee8e9e825b04b40b2851f0a4e14840b58c2282f712245bc416b825a059428f88610002148c290846b08d205ec0b5953116f22f7a0b5c86102860004330871f03c207ac38b852117b62de427f8431187e05ac54f417b88d604b40b2851f000205eca9884ff03350b8e2908c3f000219840f0871705c5066e0a180010cc2078438b85210862102a0bdc46908d604b40b2851f10c2050c000866103c21c5c290819b13ca05ec26b86a1081730fc171cedd153d05ee09681650a3e14844da814310c215cc1e580010cc2078438b81fb03e605ec3148a9f1dba30fc26c86c7004230220cdc12d02ca))) (q (ReplayFast.packedGroup 6 0xfaa171c5bb09e10abe39786a10c2509fe77d8ee505323bb213dc3eb0dbe25c211ac4bf21f100d601a9468840f23c44c088c90a1a132c48d41ed8eb205c49f0417f82fe120209dc32106c20c8410386530d021afc09d81ed01d2016c16c42078642194c34086bf02760d5c19c82cb02e2024c3ac81ed154a08d44b382a30ac201441038aa90dba1a542c790e8840f008c17d828682771d6411a813b06720b4c0f580ef11960b2436e90fb04fd04ee181813b0046081a0f6c6c71c6102f653880bd1405051629582508113194c04485470d0e15f40a2934b060a33cc011827b00320a14229833313de07b213dc0890d0e05c41b04145833e525c044868702e2194c432801909be0b4c15c90c11c262c3c181408982e2194c11a82af0eb6189c0a282e30df6332c044949700320b4c13d82ed9202137a044c1710ca60abc3ad814505c608d431386fb07d6332c1768089060e1d6c37d83eb0d5a05c426f4089802a007404490c085db0d1c2c88253003a2252171d4891a8a075a0a2c2af0eb605c4171948f18b652246a292db07720514aa9956327d20c840118019040e26b43ba94aa828b0b8c157875b2912351496d8653046a523c0a281710d1e0c841a880190ed50b8e3298235055e189c3ad81710df6072c665868f07d60b8c1a482f3068e252443a90c100c6011401642e3839607143ad8ab92182011442488a11632215c16680cf08f228ca157c1710ca60abc34740df9462037c5be42af8642006416e41ef8dfe1be42bc81b107d622240f7423788de10220d8c0b50c6e0b745d3870503ae02d411986370e6e001c37c8b57257a193419289dd0b9a338a0aace7902aa0b4a0b8c68103621be400381710bc21bc444441718362001c37c86810d061d640b881b10d0207be05a8eb083d70ab403b864683c3004c61d41b18cf61a043418759000e06c436e94970d8e1af40b880190c0e191c53686b105ae140c112823683631b1c3ac86830d0219ec0d881e103ae1bec00c80071e8205c20f0c1b10d02001c0f581e10d06140c13f89ef0d8e1d649a6940f12e207b67178ce283d707846a28759269a001c34086830e5e1cdc35086f1291e1a8c0e181c9260a22b4101837b2c0a17120f0c6c7003106c636380190236036416e419b86ae091c73c400180021bb20c9c00103dd0646000885e8313249c4e2416b91be094a0b2c471041905564cb835e825b252c48a412780121b7a08ad00b11210366363807180e21bec24e40c586da3562038c681000e19ec313843080cf093c86040618df219ca02cc25d1e0d003613688df11a90026169861506ad000e47b8e208003000c0008e91001209746b74001800238d4006825d001100360068d808003018400040098006000402c8009194201862108daa8013002408a848480b3000c0048c911c52014e08a8b58806701c400e804b0382071c1c54027a5fa4bb429b94d4804b012c09a94470a52036a001c027082600240018ba107de014a001c03307de00947338059101a201c3d78813000500960048027018a00cc2098415004a3a9421e8811100a018403340c5818a105420b8cb8818b0fbc2614053832239f2019c03307de014c00481191ce1014e019842f004e10540624033804e0fbc0198a3b1cd5009e01980270012014c656842d053a3ad2029c033004e35ec12e8eba804f0fbc01380530abd000e00485270a4616b42228e7100060f547208d2b1ad20c5c0b2815480a7009c1f78009008a0454216930101b2001c29185250a42304c2408c15099a12ac73886a91291009e55280530612049c0048027101a1ebc6c38e571a120a645d38ed480a7049c02980010ca21a3c3638e34824f2a940938bad100e204c000800904ba360408c83151aea2da46c64127975a201c4098001001232cc08c8315194e2da465e40c58012049c75240538012149c2928563018a04b401383f1085a014c97d412d8a421d8c3fb8ceb112e320c2168c08818b04b45d692d5018904b6000857900123b54012812782323b1a062c0010af22eb440687af024e363409680c51d5504b600495cb1d9637ac1ea80a71cba3524729828904ba4c4465e4127975a20343d7800908ae031474f8d7507aa392469a80e38532394a062c0010a8e00246bb8119268a360427f8431018a097465940c5885a1392019c009000255b4019405980c2369c00485271cee221c5558c9a8067016400480e3018a04ac7388e41025a10d40938c9b101a202401987af1062129c29d8d6902ab055411c41658ad639da0aac0011c82001c1448299079e39f2096c3171ad1049e0048525086a049c64d40e380b20024071862d105a20140308da7025a126c64d412d8a4a049ea9c8e7681c7050c6fd813300120004062804b02ce0c8c95e8dfa818b0024000956d1a55016606284b901c618b4416880500b1038e0718127025a097468a412d8012000402583d5109a3832093c0091a860f5476340e3954a002463e83d51965031606287f70ec620acada8058818b148c29280c50942127c002853b07ae105420b8aa5197103164168805018a01665d6806100b200246a1849b1b79016602c8cb9082a009a062c82d100a01640c98cb9032620b44028061001210b4033c0671b79002607180c50a4614842b980090335038e2918521018a315a004c5230a4200240628b1f0a4e) (q (ReplayFast.packedGroup 6 0x97493443059fae44f482c910d01ee09bc89642f7863a0c6484642e3851e40c207cc5cd01f10abe6fb8360854b4ecc195420992fe094a0ffc42b2b0106c608d8928830748540bfc25d220d01668279087154a01620b2c58306c504b637f83ea824f00f401b80431dc904567f18f1c80cb018c0328a5e81f3231c41d4061800e2a4c03089d881e705c406cc75913150296a4781b10951022e37d870107d5018637985e10bce15440308dda80e7174453c407184e20b72037c751299901ae3a880e715e901a615282332c4501960a5815114f5018e0a5814f15bd00ce01482aa804f018c0328a20801b133426e400989062872001c00d09020034a2c80330d8200245528069054618c4166802700061d74037806b133611dc07c83570e7a09444e683390a9e0dda035c06f0c6e01ac004857f000618c44dd80330d822a94034800d05460b3414480270eba03a400393350bc6264c038804b1fd6071c0e0948715fe2a42038c61b0faa0ec44b18dd70d56250438981df0b5e30e2037c63700d615fc318803311ce01a4006875d000e144c371877109b901a6006806b0066002415186310c6e0b34144802700061d7407480070c361bac4a6870f0db6276404583d528b2266c2408f5b0afe11dc62580f9049a0ce43ea83ad12c6375c35587132b8e077a006c06b006600243188637059a000c3ae80e9000e11e4034894d0e1e1b6c28a8427039607142bf800d189501a623c806b0066002431882cd004e03a40348d9d26061cd47f588b909b21d740748981044e109c1b987d500dd01a623c80330c6201a42df88e680d3109c03584d90066002415186310c6e009c001875d000e15fc4df8aa506ae01a400e9305130201bc3ea8339022901be5738e2080d3002406780d501d2001c013803306ae166c55284d908f20b3456a86f7132a23540e38b3100d2345c104406980120b3406780d5000e009c01983570b362a9419c806880d71b1c019404da6ae193a019c009059a009c3ae80e9090a430401980d926a201aa004c027009a000c744806f08f2136431880e9145a18dc6e686c10d8e0ccc3ae800711ce2604004812708aa10ec2898891131223dc3ea89c880df009c31b804d01d2000c7448dcd090204144dd88150d821d74003800904f5013674480e91cc2228c860868b0c6e1d7403786bd01b203a473090c111460174013804d266a266c4a38304809b2624583402780e603a40138007009a2fac03786bd0006037416980711f3e1a143ae8333114612044dd89cf031e09ec4b882471f2501ce07480271cc2001c0268beb00de10c406e82d3000601c415f8333114613640398247030625242d440738d0a036400386df0a2616a2038c00717d64304079931080df03a4451875d025a39848604027809a0b3407480712182009c035c06f04a1009e0358631059a1d740268071218200cc31b8027086216fc26c867d12b601cc00d8023014a033c967824d273a2544284832705e24dea039c2cd009a01c4860863712b603a403981378a3a16a2039c0d50bee0934037c06f0b5101c6074848480d701340748479004e0d3a026c06b025e01345598aa5025e073439e406b8d8e18dc0358e89164d01ae026832b0c621d7447782cd06aa000c074800700d63674981824d060e1b04805406ba5260d5402682a30656242c31882cd00061d74074800700d6525c504819f05ee32341e18ad52b4a1de403788f700e2525462e4071a92a1d2c5268b9f155901ae003875d0006013416683550c620cac44a801d049a04dc06782a3121603544908aa509ba01a623c81ff0e790136074833306aa228c02684d9030628d431b84270d8e15fc360875d0006001c318898100d2402c029406985a628d406e8f9f057e252447b92991d7901363ae863701d203744518aa50006001c240810513760b4c06d818f139e013403486c70d82239c4b88c7f2c1a13fc6f988f71d7901a636386c111ce35644b8960d0dce13fc29840278c720b3401380338d96252c3518be2804f516406c82cd000618e431880e9090226ec0138033064e2acca23403381d218c431c8003059a03642408027064601a4351803280d30a8c31c8637049e09343bc854f003a07dc3a3403381d218c431c8003059a0364240802706461a144dd80072c820bcc019847703fa07d40358a8b15aa2c1c374851d070a22f47568af280670fac13d960d0bee01142d4402792c257fc56b824f04a211dc351834d003a01bc6ce9345119a196200bcbcd22d9000e21080e90eba000c013803300d2071c0e080172182301ca9984d102c9005e0748017145a0ccc51a8355158d005e0258007019e3fb43e3801706ad01a609780028067001c34f82af00663672029c8950655000e31b80e90696000c1998053084200746448fed2182373436380070eba01cc15783eb0b3e1b7c289873c800705fc034842119121d74157834b00e218dc6e683eb000613743ae800716760d5c37088911015000e3638637000e164c68e848f1b9a038436f85130faa000a038c6370eba0b8c029834b21821b2c0388fed023a57fc422830599620db4671417f8842014c3ae8069055e05fc365811d0b5105fe31b875d00d2108464482af069602dc1aa86c70eea2c9c642832b060a01ce59d84dc80d301cc034842102fe108426e4305800e189c59f42fb8c62) (ReplayFast.packedGroup 6 0x562105c4090d8e016c06d8e890afe033c36086c9009626c400381cd090e082c0ae8ab30d5209ec43f846b130d09ee58d8a3d078609ea105c0db0382071c40d8487019e016c36386110d92012c4d881cd290e2a449828aff01f6056415183b082b3273439e40db8812012c51680db146a0d544b7405b881218dc26f86c90d8e1b044698c7b298a016c00381cd0382012c11983f11a9a056446b820b1c0e39e2204c0070096102c2c184d1015210244e78481081a102a204c40905a5103626c8924881710240e088d71469102620580d3091624b4204840b809626c426c836102ba14a429c440980060d8455984e0880b3bdc8178faa880331d4155428f930e433a146c911051a0a3c14d8ffc87571d6c1d543f3872a0e4c56542c78e760b1a079c0f323390fc62f485f484db07ec136429380260a4a117c6e5045d0d3e3aa834e846f162c11b408983de022201ac04300690fbe2f2840486df07f41b743e7864a37921f2c00718950f8e2a982dc8193116c06443db800e3b3a1ecc9d107d50f4e14a87da834b069475743cf83fa2982000c61f00010f36af2862e858f0b1c4c743c7951235f2058c5bb01610ec6003860887530c245774399949e1f4a1c1c38316cd0dbe0f8836e872323dc29a438f9bba4d6a142c2bd050a1b641f5431b940a28aa187c0d51566071c54842e990fa4afa14bc83b01260a5a164c3a910750b0ea7280e901120f9a15ac42709c90a9e41785a88543153c2dd8ae2852f190402c427f873631020c3c27f030e0a6c14b8f808527008c05389048227044c39a40ad815a003c155428da0820a348d742918eca016a145c33f04190a0613882aa845f09e41bc4039954a049c2138aa500725274093c127123e3c840188fd080734a3c53494f71b2a3f4401c90528457525460d42038026006c281871083b313641b041b7881a136420841b381d2016c05e4069817601a417740bb973a02ea002c777051200148f84165824214b2096cb5d01d2287a016c583005a1aa4201860508ed011e2ef85c300f5009e2168047004e4c1a079c2991a8103ae2ad854d0be5036637c812c81a3239c26f40cd83e6080c9568a82817b1bf43818637000a17942f680070a9602f400c85c7268e137c5098901012617ec0ec805880cb024c02c806512e502f65c880058e061c144c58005000e588c05e84df01b20344066816481b318dc4599623000a02f426f85110e061bf438281b2817b0b24b1140bba00e3fd41458fcc800b02ec079800507c63f2a002c705017603cc80a90110ace02f431b80d90dd640240db900d01d618fc25b805904560b0c357866f061e1454440800509ce1292115c567023e024c7758309054106de07980bb201202f431b80d90e061c1411581b7058508ae80390150efe4a5c14884b100b2400c4ea80410b1106de05d80f3200e02f431b85c704664d1c0a69371159a11ec1cc40f38c6e22cc06e87f901e64e7425984f7099a235a079c7050ff23a74a628c2d0ff23a7449f87b91c4103ae80a90072012403418d863f052502ee05e870501b218dc38180bb252e03cc1c888b30b8e14549a381b700b211ec07582ad15ba109c6168aaf099613dc115892b0bf607665b189a681d703cc38280d90c6e1c0c05d9297072222cc0db82330dfa3d549a385c724ca230426586ad09a607644a885b701d6048410641d983e207f4336832b13aa198a0dbc2330dfa3d54382809312561ab47ef40f38e0a1c0c05d9297016e18dc45986fd0a2203cc4c581b3836606dc088847b03f2499426988c0836f35f4213813d185a14d20d9c98b023e08941568add0842109c47281b3185a04f46be41b383862ae486040f38c6e1c14161848a817702ec26f863701e60a9c382877f03b206cc31b9497166906ce31b87030e0a171c15a893317ae38b405f897d08f65254060cbbd0fa22f2205dc70509be07643bf863701b21c0c37580bb056a0e3c04980590d5e02dc06081b90d3503061d881b3160502f63818705131502ee26f87050efe036438186eb0612445c7058291017647ac8f18e7323be18fc01e83f281771c1426f91170286076431b82c905d202ec565822f036e4f944278793050202f205dc0bb107602fc50a8a0d1cf6280205dc0bb018229145248a07148e05d452d43b1a3d6389c8ef43918586257206cc41309ca104c38280d885931c1407488b30efe230435087590dfa232c6a6823305a603bc1648977122a381c008801d14420f944c2438f8d760e2e049805886f71c9c397873729e222421bbc04317ed0da6020803f1b690d8e049834486a346ec48b434f8ea21d2c638434b88a6583427f85071a750d2604a9286827b04f474b430396f2167217fc2ff0cb60c0a19bc33f1cf10c56196832b12da0cec18342f784ba3eaa03cc41f05ee01e4a7b8a6f287644ec940825d1f490c1618b831916990bde20f84c913c101e620f94bb083e0f742a292cb0022103c264949d14de5164af7830500f24a0c12e8fa680f357bc20f945914de52741ee85452596004420784c9060a226423182f7062a406c07b931d00f2489218ad5ef083e5164537949d07ba15149658011081e1324182928f26561ea443587ad0ef61e9c401829905ee15242b188990b8e03dc238846f160a0c542d683e92b5a40ec30d848b27ee048425184e5137a4fec59c8bd6862b))))) (q (q (q (ReplayFast.packedGroup 6 0x13742688061000e07e424080630842137426485c909ca40e423480791b9a22bc3708af11b121ce2096c42109ca3c8c26e84d100c2109416e861b000618dc94b83e12182575419a95f303f227bc457812d169e216c5ad8b610e92092a06bc0d70dee083215bc571047105fe90a817f1ee50aa61a2897b07090a9e7f2916708ba4582152c413254e2efc4db4291806a08e2147c31b10c61682131c057252109062e184c684132cb47e641fd957e020452c41f3a08e052c0a78ae483df046c71741ed8ae22ffa0efc36920a5071e7c2905b1f1906f619090c88333523c2fc4195850e0b92029c05306b1051e47b8af080e32b3c5268195028e05c43ac807117862ab40cc894b038d06661aa90c717b901c60388bf5037a315c0cc86d5032a051c030841302e206bc5678755149a087c1c0942d0fd21f5c1b582df155a0b7404089bd154a0fdc85741bd828e07b40ca414780e231746478a4d159e2fd426d87eb110a051a0cacacf00e22fd45268b15285e1fc43cd81951de6547c5784071955a01c40ba8acf12122932038c07109b23152038cc0f159e1d54526821f05d623cc5398c4900e208ec1318aac828f4be457840fd8d9e1d2c10d8197073a03f4b1d9463028e06f20d4c6010f81066e15582d6822f0c7c4d240fb8d921d7a031c63700c631ea06cce8903ad026e02b809280c7017c0748c0501b2018c0748233013639e4169819b0b2224aca6740d981d208cc04d8e791b8a018c074823300be026c73c82d301de048410685f50902399446083412101018e02f84e501d2026c06c8f5d01d2026c06c82331cf2018c1aa80fb01d20b4c1568add1a9a1c94397800704a6236445d857b0656415447b40d98be223a2031c0e90466026c73c83570682018c06c8f4c80c7045c02f80e90466026c73c8357067203ec73683450faa0b4c0cd8361055a001c55288e70b6a23842bd8391091e250453d806315b9045e07d8092821b22fc36e847c81f70894074823300be026c73c82d301de0ab455285f5116635340f78dc5041a06740d08fdd023612043bc83411182075c4e08add27661d0a04dc05f012346c42404061891600e60b886370e1e05c43ac8637000618c40308039059a26f49e086d90dae02440b889d9137a1204288875909ba026c1e781cf2766135c5bc826d06ae2c9c1ed409b937a40e42cf40918c6e276424085110c62001c0f981f509ba167c2a290391416031c23b40398eb212040d4869f007207cc16984dd2072273c04d84d6807305c43ac863719fe120403081a90a8a153c04883dd1bfa18c42a88511000606bc37581fd114e164c1e781cf27661374169803913de2de407d8d59022e0d5c0ef89631282266418483d3021a0ada0fed039078506a616987590c6218dc24081fd000e05c467f806108aa17e400181a9039208241208fc884130ae46ab832b10b906a624080fb0c6e18c41048dc5041a06a4120c0790afd082607d8fc90b2e374410641fd82e22762030c17100c101c60388fbe83cf169441c41a983fa51ea082c48b020a0902014c05f0051051e0a393371749055634e865e82a7004400d82450da103b602f888c817b170448c40b5841a04e40d440678ae2538202fc153023e03a402f809f0b51017e0aa82cb00be136405e80e9016a322c2d981e7049e09440bd80ed0ebe04841cc405f82a6047c0aa80e9016a322c02f82cb00cd017e0a9815503ce047c05e80e9016a322c26f894b0d460b2c1a682510962006c02f82a683cf047c0a990c0817b079c05ac47b02aa0aa40aa8153017a0b2c0748427016a4d1c2f284130bd6171c2e68451259e231c4bc8b150e522c5a0aac0e90bea054c05e811f0b5103e60eb80f882a70fc41048233051e0a441fd82a502a6267c2048291051e0fec1f8820904660a940a9899f02aa11ec967805f1c16405c4ee80e916e62d7c16885a307e905561f8820904660a3c14883fb054a054c4cf81a701d21c0c0aa415386c24d1c6e980931eaa22fc16483450d7652541d781530fe21e6c7498b150d36053c53342a585220fec1f8811f0dfa1b7415288bf16610a961f88209133e0a4407486db0e5e22cc14784df0302108443b8e4b0549082607482911a9a0fec1f8823306ae0d7c0d3840b0dba1b6c09082091cf1102e1f881a711cd1026074840887f7047c147829107e20b4c1568add01de03a44598d4d0466525c1fd8e0b00ae102c0f693b30e861bf40fc88e71b8a069c584849105ce2f5a205c05705a60894074836106be069c0af8e79048a030c44743fb87e20a3c148823301d20fec204c94511b50fee08f828f05220fc416982ad15ba03bc07488b30466525c1128759167207b41ab84ad1bc6229457343f1852203a42fa428f85220a3c37c80e90e0a1cfc474891307633c6c26f42ed834e0bb2147c57901d2001c1478291299e359447e86888523109c148428f81d2109c20e427b895202f44ec40a38146410a105c1332851071e38480bd0e1507062d78cb4836f22dc79741598b461c8c1db871d0d6503f667e87731115036e21989ee80af102402b80d18006137a02bc40900ae137a02dc34f0139015e08d81c1038e206c363805b01b63a242bf80cf0c221b2402589b10812001c0e684dd04161f1c02b9487152205648958991036e03f406892c526f5056600383fb08ea2c6c07d8741051e) (ReplayFast.packedGroup 6 0x4408f81b327f64e54008811f1afa27dc33c896905a611ec6ac8713055a258c6cd8998800b0894008811f01a6001468d8d7d0342007c0868063015a06ca086c0050219007e093848101a600146be81a103ae346c630811f0222089400f82cb002204345788401158213bc08e8ae6824f034c0028d7d034208949e18c61023e004400f82cb00be2ca40868af108022b04a3b8ae7129e04ec1af8bc509bd00b607881f8800b001408880d3044a0b2c093802d09ca03c42e486c9078e230c1a8402d824e001408f80070022034c5328111044a007c16580f109ba0f1c46188f50342559c73a802d0901049e002811f0022034c532840109ca03c426e83c703420674003811f1cea248406bd5d32181001621080d709be017c003811101a6089416580e905ca00149cb8277146d001623d80d3044a047c165805f01d20b942ef801109be3d6c2098a65003e0a240d780ff02d6001454388af024d05ae26f822506be0c0c0c083c70f1a155c09e40d780be047c06982cb002203a402d80d705ca559c0d940d78222046c1128091272e4fec46180f10a2611ec26c81aa8123069c09688e70022018c6e6816b15421b6c04883550eb21a0c08f811b022204841cc874315ce050c06b847b0a2a580c0d9805a81af048408d8063023e1374aa885fd02da0b2c4f580d682d704b403186c100223734003891d12aa108481c848082cb45047ec845d223904b6341827b06cd02460748acf15ba18040d386c10eb2004408f812d0b4a0244768847b15e22b1408d8504825b088c0bb409181d22b3c360825d0b4a3b4423d811b0eb2069c0088ac51b3e207c02dc05f0236016c048810d05de338a086c0191651024608d812100b64fec26c847b00be047c36386c90d820d540e18091051227aa048caf10022047c573847b02420444074889302721ecc73482cb1685016e07f8af1049606bc26c842108f6017c20981210222046c008811f01d2050c21b8f5b02be016c10e82cb024e1b1c3648355063e04b45ec8743150e02446e4810c824f049c7fb8e0f1f9504360748c330496546c76180ee817b02f408f810d0d1a199c1b0817e821b017c08d836105de00646b340bd8242044421b842100be004426c9305017a05c43ac857f183e0f6c4ec95bf0d9502f6090811115e2136408d8503000e050c23d805f023e02f410e82cb0556177c0868b0721820b549cb88c305fa3722086c11109b2108423d805f0022047c074886d0d9237343608357025a1d0c0fc88330a260cfc53e40bd800e108402f812102360044074828900d219e43648dcd0d8229b41ab88cb086602f42f18c0280b7017c144811b023e01a41aa89ea800b13640af810d02da046c066847b00be050c08d80111c5e473c2ef8005292a0594074816b16ea006402d416b8ea202720b2c0e9157a168c55d410d82da050c074824b19ea062c3c987ed13c503c60af81110236120400680cc81470b3c0438d5880f72974195404981d2525455d8b93189e31b410d8f152905004621384e502ca047ca4e80791d121204078801106ae048403d804923620f3c473852d03a2043419f8f3480931204078807902ca047caf1801106ae048403d86c10d92527403180490146241c19c8f428147059474495e3293a1b243608011024212040788079023e0d5c03d804905124a3c23180ff02d6271c05192e90e7a0cfc19c852d03ba02c489740a380c61ad40518d19067209742ae416b823e309c19c873c8093120402483ac80f70f7caa680150a9213741758b788093047c1ab806301d224cc688873d0b4a0cfc1a480b10a5900460b283550022059403c848101d2048416991b1139e0f3c473896b009239e4059834a80930b7c0b5401182ca0d543648e89023e52749478063090203c423180ff0512095414183df2a9a004400980150a8a151c2a482530d6a4ba409082eb009201ec1d3960d07b10bae3e484b285070a0c39e425585063d0a0b2c11f04aa0bac0b284dc85d74304141c2cb13d9095626e8079090203c412a89cf0c2e4b2c1ee8011002615142a38453023e430409082b904a64c245bc8501115509560b295e301d2139496583dd0efe004400985450a8e0a0c12a8e7882cb578c03c848101e24c240c08b79027e197427284b30efe11dc280816485bf15141ee42c984ba3daa0e1c9230b7611444b787de83673c2c0d4c095170104d6074824b170e06a4605412d826a1eca077c0e9049633d40c587930fda1cca006d49d02860f540fc84e509ba05b42688181001a144c0b887590122035c03480631d7e33fc33c93952c69035e0748b7300fe0b3a048c225003206cc16583571d7e09b4a0183e4801b07e426e818109a2089408f800d09ca070c588846b09f2239c04882cb11c64302048c1f909ba1344272800d1622112423584f911ce13740fc84d1023e0f54a4e80e9012210cc00280211ab1024604882d300ee035c4e78241023e0d2c27288e72181035e04880e91cf2177cb1b8077859204b416f82d3055a03bc23d80d7044a11ec03c807709ba139456e84d10992100c0fc88c3031e47944f381711311035e096822505a603bc21b82ad00ee004c00d8eef01ad0b7e096842508420f9c16982ad01de137456e84d1099207e403c874285931084240412d85ba10840968471090104b63188421025a0f9c02b84e51e46)) (q (ReplayFast.packedGroup 6 0x1241c98ce280a301a4024800500a101a60028bd680a314bc1cd8bb68093007c0028011023e03a4028804915862f5c08d81ef202602ec15285df08f60eb2024c051003e012403485d5073e47a2034c04901d201a47238c6c80d301241c98051003e174c8f4404981d22dcc0248051003e004408f8f710236017e8e7825d04110146074805f16e6007c008811f023601a40378481035201442348a43206d01be209805180d2046c00f801100a206a2034c05f023603a45b9801f0022047c2d28f0b00a3014400283570d46017c5eb812101d22dcc00f86c70d9225ac81b8d590b9e11ec49184510fbe140c19d890680bf00141ab805100be046c00f8011023e1a8c034833f13de16047544069803e03a406d835280bf0484088801f000a0d5c4c6867880a300141b040498b9e40da016c03707ad007e0168063003e08cc02f80050022047c07488430bea380c165894b09ba0124028865718d20df2028c3a900420eb2024c06301d200b42fa811f01ad00b600f805f01d21d64240802d01d6017c03180e90402262a016c75900c617942f680070402257a00fc05f09c9001600f8049000a017c6cc4005809200b402882d9003e1a0c1af813b00d219fc00280110236044409082cb1ad6139421083030f4204e417582a9115e01ba028c049003e014423d8d9880a3046c016801f00921a0c1af802d00d2047c00880510092001c00f813b0cfe1a0c088812105a6137c405818102f6091405a406f95e2092c0a5883a805b046c00f8049015e366423d806f0bbe1a0c4f7802c80df01a41938007003e0124057800500de1a0c26f8687034e1bec380851505da0fac2a785c50d5a132c1b78ae2815f01a400f80490cfe1a0c34381a7000a001c6cc84df08f60c9c16c85df015e1bec380851505da0fac0d282790d5a0c1a057c01f0092366423d82d90bbe01a4037c011023603e2034c069003e0124192800511760c8c341811f09be4c2449c4069803e01241928683000a01bc23d812f00d102b6008811b03de4e5405d4091a92a30f2024c06f015a046c048801f0092018c4ec8005023e03a423d872d06be02bc5af89ef0866393c62240af8022047c0d940ad8092018c08d801f05960aac3878005023e1cb428a835f1b8e02bc18f88bb259e0a1c2a782512191024608d801f0092018c0028091103e1392048c01f0092018c387800508f61cb42ef8bd106be0aac00f81a701d20444090828b1cf101ce12d82a68093007c1968049012201bc02f847b0e1e1edc034c069005b03a40088b73005a2d7a037c01f01221392024c04909ca0484088811b0092007c13d800500be11ec38782ab0bbe145426f8953041a13dc43b405b8bda500a024c12d003f525400f82cb00b6012455f96190fde21e43f493550fe2209c00f8005268e01bc2e38011023e2e5c0f38429183611ec62989cb1882504c217811b04b6141202dc049000a4d1c00f805b00df2d8c24a85ff0c0216941658b8f08f62e2202dc049000a4d1c00f85cf00b611ec60481e705962e2a02dc049000a173c12596190fd24d5402d9347003e047c41d8c23073a17fc0bb82cb171629dca098bdb04b601ba02dc0050092007c02d934701d24ed43f7887900e605dc5b185a50b9e378423d8ca280e74d1c9da86010ab20b2c5ca405b964a31bc2ac847e809300149a380e9000a2c846368abb19fa1fac44287e90fae1fc43cd87ed0f26007c14480ff01fa319c0248c1700b6021c7878c650cca2f8441083552612317c5fe404981d2007c14480ff157600145908c6d19fa1fc43f588850f3603f463387e926aa11ec6278c3d00922ff46548c8d297a2e4a024ccfd0fd622143f8879b073a150c232845b0596012200fc00501d2525400f8b7318da2c8455d83a304221d2c1da87f10fd61e6c3de807308f6313c9b18c3d03b60a7c7498c6704ca32345fe407381d2007c5b9949518da001459083a3157608443a583b50fda1e4c08f8c17010e016c3328be100df0d547b1405b81d22aec60b8087000a2c84108811f18d6169c98a806f1ede19840a18063015d007ea4a800500b608f49a380e926c61d541da935b0fde1c6443c93a9003d016ea4a800501d211ec9b19347047a016c11e807300ef4d8c1c7407398a61fcc620405b82b62d9200fcb5100e6306a002c005003e046c02d807705de047c00880ad01462a3c67140ad802211ec67185df1c5d01de002801f0236016c08f8225035e004407480bb16e601dc051847b19c6127471791cf2c06168c12d811105a63af416882a70eda04b416090370862173c810921680ef02ec5478f711eca3bac7a382d3007a16bc1568d5c80b7047c074805f046602ec5b980a31e623562016cda905a1007e00f811b044a4e346be81a11582346c79e93f701220ec443b401f81d2001408f805705a60ab456e832502be0574003801f00c60894008857f005a0b0402d870f111e1d0c07d8249040d016e016800505a6057c003815d0d2607e406180f100b60d7a016c005023e015c03b815f000e0574349831f044a43242de805b0059007e0318005044a004408f80e9003e015c003815d02be0c9418f869305a606cc2bf85810cf204349ab80ad03aa39e4864876d2c0605540f5410d8022047c23d800d01461012056c2c100ae4d5c0ea80c32c06239c1af401f8236018c00282250612) (q (ReplayFast.packedGroup 6 0x3dfc040824a80ab117401e856f013256bc6d080b9087209a43678213032e0e82020d1e700c648dc0168031243e11745784031a81200b4a7b8f7f006202dc8f38063246e0d140209229012a0efc04c85ad222203cc1148d3324720c7443d81571fd250c43d387ad0206040440180550ef656bc2208da1032e17fc0c982e8808348c40878185245d00b680f80ad000a479c02080a7068a018c91b8e89243e15bc9189111023210d45e9922f1efe025c25c802d0ffa21cc0579239063a02742ea874c815f00148f38041014e0d14744921f00c648dc9188119245e12e45e98097086a02a4b069111015e3d5450887c51c220c2432984991e6902b600291e70082029c1a292311d12046490f922f09722bc2053c057079101060208e89243d010602082a3014e4c440564041a3ce018c91b91111422479c0319237012a48c457880c1068a1dbc91c8041233612e4917811d01860c2484f8d3e81870f2c8f38063246e0b8ca2a861b2b322502060d1e700ae04ba05ec4132c16250205dca1f055602d615c82da8163237c02e40af800a22840258345160e0a8c06e81af1286487c2bb811d0d8e2504057922f025612e472183091b6e022443640af8546001406e81cb038a0ccc328811905d644849fa85110a8e0f32056c2a3000a228c02e8f34813b2094888409788260a744a04091844252b49b2408d85560b4a02ac055024a1d82043ca230fea2d92008d32b00221eac2a0813080ef46d402c8317061a438a039ccbf258606ec56840678aea019a037c29b0191014600282da803f00144a480dc80230a6437781ec801b00f45d8400580de01cc03b805101d203ec00682cb0242044408d801f000a004408f88e706e6021c16c8d6b0b8206cc16a838d1b923002043c121000a044402880e900ee03ec1b98073001a0b2c08d801f0022047c043808d0242044402880e900ee03ec03986c1001a0b2c08d801f041a245c155408d80ee00340028de50596048408f816d04da03bc0a18ae90a5d021e3608d6d12d602c4106826d13e6243c5bd406f81d2014403b80fb001a00141ab8121022201bc419820d02f2060416584dd08f61ecc19d826d0a26147403986c11bca004408f8731236641dc3e782a1011a140c5738ae91c4101be02880e900ee03ec00682cb02420444002806f0272021c24081d90f65021e090805101d201dc07d811100de0e6408d801f0022047c23d846b115e092c04889c7010e16947d4406f801a001403b835700a203a407d82cb02420444037847b09ba2de45e2846f06e501be00280771bca046c00f8011090201bc4578af111ee02f4049406f890201cc03b86c1000a014407480fb0242046c4b5808d0982078457d806e80ef046c0288005023e03a403b824b01223ccc4e38297017a20fa03bc11b0022007c08f805f80be2a3a039c00d0596048408d8051003e0014008811f01d21d7c1b0809d08f6025c03b91cf151e408c5e89603131e01ca04bc09d08f6104c006800506c2046c144801f0022047c07480ff0122025c2d19495187d025e80891f51ede26e424b8099012e48042ef9194813b003400283610596046c00f8011023e03a431091cf026a3dbc043824a811b11ec228406f800a024c046834480a30014037836100de1b1c0284069a92a01a2046d3d700d101de00f801103dd01be0068019000a52540374051a92a0014028806f000a014400f83611d8a26a4034836280a3003400f800501d2089406982cb00323afc10182af0db21b740ca404984962ecc0468af0801b001403b800d00920d846b39495176630fc1c991eb0cd22bc2024d495001a092c0748c3d2c321fa43eb800517662d6c1c980490eb201dc00f809d19fe046c0888be900a21c1c36d8c370712099414640518a222bc461b814f0cea4cec6188bdb0302014204ec00d049603a461e96190fe21e6c0028bb316b60e4c024875900ee007c41d81492c4a1e5c61b400d8092007c0028011292a02bc08d809d016a07cc05d80af000a525405a81f3013a0b4c00f804900ee0484088811b0eb233fc05683570d460034106819d050a27ba006c005292a003405780b503e6046c68d40b58022001400f804900ee00340908111023601644bd835706c225ac3ac86a3016208340c084dd08f61e5c22640b181622d1204ec005292a02bc0748b73166e29d43aa9619029e1564a66809d16ea028c0ba84d916dd02bea4a800501d2088c5b58bc3159e02bc56e400d801a007c03b8049000a024c0888c1f0c22089400880e90e56408c45787d90169003600280490126044400f80770c22140c008811f0a22003422781b2801b11ec00640b5a72a0cdc1ab4077a92a01da057c5d30c0225d203bc049015e05c4002809300d201dc1a240af81d2139423d80af19ea278c3f78879016a525465140b581d20242057c0af292a03a45b98049003e00140088c6b016a046c05dc361204602ec49881ee816b03a45b98abb1642078c56740af89ca11ec3309495015e37643f78879016a174c0ad86250b46314205ac75514ea2dd410d8158815f5254272847b0cc201240028077044a04440578b3714ea2dd41c0869716922dbca7288c303023032057c00501d2174c1c98e2d018101de1f98d7880df024c02c806983e6214a028cc1f0689012602480e900a233d4a4a8c41292a01dc61e405180a2) (ReplayFast.packedGroup 6 0x342b58f750086342467787ad1ef21ffc05380bd1efa0f5c1a284b902323dea015c0631f0202640068f1f0ad60014414802b1dda4c743d4886b08723de404e86390c620fac03182d3007f00fc155409d80c602d40cd402b800a0b6c6f6802b1052018c7c080990c7218c41f58e891eea311c22b8f7d14d63de2015cf771d1200aa04cc063030e110c4ff403f84fa35aa000cb0700c63e040068f1f0ad63cd4002861b0b32168c05a89db1e92027415682c1007e2f2c04f8001013233a40588f7907760ef47ba80f71eed00060318f810c3e18742b581910d9a23a47c1894d0c7a00044b280b0813319143218f5711fe3dea01fcb07001a3cd478f856b0c3616940318f810c3a187c2cc809d055a001405a80991dda3d244ed803f06aa1dd47bb83bd016202bc05086451ead02c62d7822910b21e943d387bb25a60ada050c0af01423d5a057c31f06420d147c188251d123dd2050c00d00c63e0430f861d0c92064404f403f855a00140318f810c3602d404c8eed1e920d7c19783391eae027c01f86490c8a064201fcce91ef2029c1a2803f02520cc411c409f8fd2376204ec00500c602d417282d6813302dc2e38f4903360ab444d40858c6e027a029c75b08f22b12022c6370eb6026402980452ada27c2022c085008a014c0748122810b18dc3ad808500061084318809d218202c40de8637013a1d6c04280990c62108405886fb055e430204ec75b013a0b3402980e91b3a026417c8144810b014c0748d9d00a6026428a8085013a03a43ad86370546000c24092fb059a001c36d8797020a051434390c113660d7a042c75b000603a497d809d059a021436d8105028a4304946835c810b02740748003059a02dc0428bcb292a1d4406f4085813a03a400180a1059a014c05b9495015e2b6450a8b23010a28ba057d495042a0e541d787f10f3607940df819714a5028602980e91b3a4bec04e82cd0072000c126835f218102767de8053954a1d6c04c8637269a07140e681cb035e1bac07480070c36014c14480cf01aa26f416682a300323d6c00189f91292027437d8089131e18c4b0280bb011602bc79a8f430aaa05042ed848110d221bc438841325ae1ffc3d787e5017236dc05f89f50142085a05fc31704b233ac83140bb8132072c0e2875b00a60b3404e86fb131e03a404480d5019e073400c8007000627e44a48637137a3d6c1518289269a06bc375861b2c0a3cd47a185550b5e175c43887af0fca02e400b831706163d1205cc291074a0d9410b40af9e3653f204ec09900a6035406781cd0032001c00189f9129218dc4de82cd0eb63afc04e848108e22514058409d8c6e026475f875b01d211e421090730161014e169860d013a02640748333039a072c31b82c30eb6000c05789372ada0a4c43a833f00a502be00182d30c1a027404c80af13060eac1338948815f02640e680e911460274169860d000602bc3ad86371f7e120421080b101124322058c57f07c902be4ab808b1289027604c80e906661d6c31b934d038a07340e582d31d12183486088c9016201641b68ff71d7a12e48de82c907fd026631b8c5b03321b6c36e93450132027400c876706da3a246588ce2813b03a46ce8aa30c6e03a46ce809d08420374166809918b61b6c860824d11ca034204ec63701d2367406e82cd01321c3ca8e92fb21823fb412680210071026631b870f013a03a404c930318b61b6c3ad889f06420c2406e82a3059a0a240898d9d03324d1441b80af049a0b12057cbc501a1027600183608133000c1b08aa50c6e1c3c07481990612506404c89bd1eb60b34144805707724b6c04481af0006316c36d9345291e02dc375835f02de0d4c11d8fed08ee1204209809d01962c3435c84cf292a02bc978810915ea0b843a88b94815f03a4a028a4b1046289a04ec0e904960274a4a8a46813b18dc30d8081020e1e043c987b1031a097c1b49455038d026631b870f18b61b740cc876701d20224001800705a60d841af93770d6d01963c88dca80730014a4a806500722a6c51f8a951602020404e87830fde0ebc1db83950eae0d545d54039a92a3024a4a8005147e2a54040816f00ca02bc1b08bab0072306cb1980992a4d02bea4a8005147e2a54040816f00ca0d5460c8b4708ce02663f880e50f0a2e2408380bf015d0196a4a80650ea2001451f816f152a2cac04080992b2102be1668b50813b2c048488c0880cb52540028a3f292a001410f806518322a5401c8081183658cc3a5809c80cb525460c80af292a019454a8b0117560d9c6078ee1045501961848064815f1a8c94640adab2202761db809983d2513204bc06109c90156002848a806323d4a3b91bb11cd00b6016803108ba02dc0c3823b16ba0aac13282b9171a001452480e505661f0c3c2810b0432092a018c45d016e061c01e80311fda2e6a018c6390c620f2c4a084eb160e16b42d78f791e921e7c00782b910524cd2016c45d001a159420d8c3516661fdc3fd876310d6097486995d50572442444384630bbe442c21c828905a500368f3800d154a3dfc0168063246e00c490f845d008300142d0400d954a00b405b91e700c648dc07991110062487c22e856f000a104c5bf94550fee20043fd8f3510061df4435804100aa48a404b80bb001a11e42ef919a812f479c0319237005a00c490f845d154a)))) (q (q (ReplayFast.packedGroup 6 0x4304583801d059a01144f4868d049e59040228c2a803b009486082cd003a2b5c128830f1175007658390c10b22039400d801d0a520302072c04b049a0624067816924820e12012d0c11fda0b341518289008a0094531825113d20f54008c17f00b2004425e8ff6804b43047f682cd05460a2402286371962008401280e513d2388c127934f08f200e2072c97900210096054802501ca0134236830e802300d401d86370c3624fc0748011220e36e487c90d121ee1bbc0e040118c3603f48fc801123bd03f624994a681d347dc88289b7294d038ea4a811081b33b9422d8f24812f025c2408b990251035ea0480d8807b0254909403b807a3d9401d88b11ee100ee78e80d701c63bac01d85c71e5215c401e8f651ee603a402c811510f61e9c3d687a910061dec4358f6f056203f47a3889b055a3db46f68f670b0a05847b5810f1ed2109c1f440fd8b8e3ca415880e900b23dcc0718eeb0ae20ae4000826f0dde06e47b486f5099d03a601e94091ec9038e01e8e891ec9035e01e8d331ec900f601e80ed1ee100f67b6803d07aa035a01ec3cb0079035e1e58f1d01ae0a6400040d7807a01648608f6d1e3a3d9406b8f730ede209422b84131ed2582c01040d79e3a3d9406b84571ed204647b584b9066a0084704800081af2bc47b280d71ed612e41ea805881af0f547b2856f00b2035c6a988010f5e3c74071800081af104c01084c909c608fc11b8430807b43042e3803d0c360014055c2ab008500f62e38a8f1dd60dd47b28f1d01563d1c01e856f2baa000406b85db0bb24c5c375853d1ee63dbc01083ed28aa1abc4fd40d79eca21bc3ff802119d502ae01e856f027631dc17181af061205441c5409f91be0422030cac90001014e12e9174809f4f5c0384049809204b4027804902021d640318355154a1e5c4a6870f13b23afc4ac86d900c21364a018ab501ae10841ed8135013e011402981870a0a2bc46718f87059a0aac0e480aa81af0124027806300c2500c08089d91d7e1d643cb8aa506aa10841ed809f008a014c06b8f9f02720ae446840d7855627bc0d980b4813f0d5403180510086001401688c5133603a2030c0610202018c396404f809204b4024810100c625344ac86d706aa013c1ef404982960404076894d09b2276436e8ebf154a035c0228053084e03f4a4a8155013e1414024409f810204440a0809e82ab092c5468141870235b207ec93301fa055c28240d7820203b44a6894b008605544de814101ad055e0408cd081af0404028814b01da25344a583570dae108406b415581da0404396414b820201843ac813482031a0c0b8810082932a9479a414581aa29920a0c0631b9904f6076934c82770a540ff41398c6e186209ac0ed190d04c607689f08257587c28c412988f2172a041c0830e91049e31c82fa824b02bc106410b848e0142076c63701da0152082c0af25ce0832080c0930d8e01a402c40ef862a083205ac24b010200aa04cca9701020262052c513268a02d428a406d85820142005c68309be011402181251bca0c8433f8687064a018c29980d5019e0a8c0058cf3000e0074052806d0806101c4a493590162348ca0c85c4814b33cc08084d70db21cdc05285c5129203bc9ac400b824a0a8c06780d5051201145528de5035e018cab68f5b0d0619fc343832506121bac05b813d024e0ee4a0c81d3041e01441af8105055a091c12280b11a46042c2d583ef085e2cc400583a50fba1f8496b87ab04d60a4486d400b93c652543f887e729ce002c6338ab7010213b2093cde50cfe049419086fb027a1c040e582c7101604a201ac377006a077a092cde504860494acb83210d0619fc343804500a204ac4058181015e0afc12388750192348c0d6812707dd04ae6f281298d060d7a093c447005904966f283210dba0de4a7284228247097412b8e98816b05c4a5a4005800a02d204bc005012d029e00280a680e700140394087800a021a003c0070c69048600281fc823f001450c411d800a0a3a08dc005063501c6002807080c300140304113800e1ada088c0051f3902260028088821b001c56a4033800a00ca012c0050049042e003850a8213001c0c74107800a2892082c00507c5040e00285948203001c50540ff800a05ba07ec00512f903e6002823081ef001c5a540f3800e178a078c00520e503be00386a881d7001c4d540e9800a1a92072c00507910386002899481bf001445140dd800a409a06dc005141d035e00388fa81a7001c4fc40c9800a23b2061c0051ffd03060029446817f001c36f40bd800e1b4a05dc0051b3902e60028a568163001c07040af800a089a050c0051461027e0028a38813b001450d4099800a290203ec00514a901be0028a46805b0014243402b800a287a005c00514a500060158f75000222c47c040019efa00ac7ba80011dda3c7ca0483df2a9a0d142be800b00fa3dec0378098805700047768b071e6a018c7c0802d160e018c7c08f3500023bb4002861b005602d47a4400180023d8c04e836080030c24000409d960e001c78f8f3500020c2404d8345063a0c447c18f570d8a1afc329833907820c043484099821e3de2021c00505b900ae002861b016e171c13282ab05b900060028f1f160e3cd40318f810002026401582ad05723d2402180631f02226c7448eec8087018c7c0889b1dda) (q (ReplayFast.packedGroup 6 0x8ac1cb8b0680c30734a0a801300c20f9c0584061839a50540098061016303b4155808b8ed2008a030c061039a004c200808b03f20aec011408b86760d5a030c061011613740c0835680c30734009808b080207e415d802d282a018404580631ad60472056c39704550106000901900810266387803b1342008404c40aba6f6094a054c4210089029627d92e68147104c02240a180a20154ab78af8813f0a8c7df8030813b0d84009808d1566251204bc19f1952569204ad60d11cd02460bc817d021a346a046c8c50045020e07682ab010600c41ea89451f7d020e076800f0cfe1c0437d87150b8a020c075408b86524a6c0164077864e01dc0164087927e0cb4016d495005901e622e9454805b028401687551502020403c408383d619dc15c803e80fb0a24009407b8102010a03cc21b015901b6841806e8007000c03640738006042a027c003009d0016001800480e3000c07d406f80062b3a035c00300e10196001834e80bf000c081405d8006278a02ac0031d6d01460018af6809b000c3af404780062aea021c00300f900b60018bc88037000c636400f8006003c02a842d2182000c009801b005a11b4026808b0202010c26f84d30249010e382851112620aac00580a48047000c028401b8006006c0f881fb008e1c14016878f001e11b4120808c8037000c3c781fb005a11b44a4801a801f000c38086fb0a56003c089804d10961c140458b83276e008c044802d0896010c193800b0155010eb0081c9013d008e38086fb0a56003c089801b8006387c016400f8e02003c09e8101009a1bec295808b00361e1cacb80bb1eaa22444ab8ba304a5006e00180550e02040402694b50f1e1bec295884b01161c140098033118a58241a389a28027000c021400f82020134a5a808b0e0a029400784530a2a0aac4f780130036008c044816712ae01dc5eb404d800611ac01640458006015201fc0b10b8a348a01ec1cb12d900e6001824b157e173c55d4031800600b2015c30b0409007e00f8f42804b12ac26588cc803f1bbc008cf2f0f9a06da001c637004a000c008801f154a06ca012c2b5004a109c0088aa50c6e000c00f81b2804b0094008803d0d82049ca0a86c7003e000c31b8031036618c4240801f000618dca4e802b00f20cac1698477055603d41b89476806300f436081270c621204363801f000618dc1ab811b023a527401580790faa0b4c23b833b055607d41b88030804b120400f875d0c6218dc00194150022141403c847701ea07d401e83cf00560b4c012949d0d82049c3638049055600040e7851d28ee0c14315807b00e5004612580e301fe092c01e801106c252540228bb3072e01246204011849600f401f8355292a004461f806f08f23ba401c403f807a03fc125835f009252545ed8799188100f6552803d0496038c01d403d803e000c31b8e2f0c72109c0b9402b803e109c03c89cf09010096001863701b23cb2008cc2300de039c008401f803e00ac0128479012e035a015c02b15fa00f2015c02b004a11e4a0a85a8807b009400f84792bc604c200fc025005611e4a0a803f0042009431c8479007200aca0a90c1007a356424e82cd003d00fe23480248057013401580250c1611e4a0a80030c6e239c01f873d2c1a02cc155403f804a182c01588e70d820134166803f06aa1d740018637049a006c4b882ab0dce1e7a026c02b007e0d540128479007a356406e8049059e40dc0418a85168100fe01e802508f200ac01f80a301ba01241678bd7206e58cc1cb81e90a7d00fe012860b00561d740018637059a0d5c01f88ca808b0ebc3f88785292a14fc9c5806e80571314012c0030bbe18dc1558025008a2a9401e84810056000c31b82cf01ba020431888e7084e580c202404581fe00f416880dd059e0204032879516c900ae05a802a804b12042138025085a1202012c03b004a038c125402b96b600ac0488b52807b000c31b89ef0bbe11e41449395001e1b9c4818127007a1b04272403da82a4302012c0030c6e017a00fcbe31ff6093200ec08b0a39004661f846700dd000e552800280130cf452e4003808a000c01284790012092ca4a8c4100de30fc0888a7f18450026004800300220d7c01284791d1218dc00e8341067e007c166804d01960d2401e825d1f32115c7c4404d88f20114078851c807b0bdc065401f8b7e049a00ece890c6e3d0c00e8017802e025412e82591e76115c79b401d8c720044012800306be11e401e4009800600441af802508f23a2402280b70c6e00740a48f430c72007c004803da69e16ec35680d08013005c04a829904ba037481b82d100121d14043401f9ace525413f401d8886004401280030486015c4a2835f067e0ce406f84791d12011431b961f007a007400f80e0803b090c05b801d01524d3c02685472ad100f631b824b1ace36244ed93d70221007635c8f4b0706007403582d0803f0afc00f40258006139200ec10701860e1c04e400d80020974006401180060044860801d01be017423c86390c6e00f401d802503624d3c02585bb068e01dc1b68327023d00f6008801d01be11e4860863911d616fc012c01d08f202dc01d8025292a30fc037806b184500967448637046a097401e401d8022430416982b90c6e00ec00e836d1751007631b80c480233a2400e90c11fda0a8c1448011004a) (ReplayFast.packedGroup 6 0x3d0c79a8007013e0aac23086b504e60af400486c70d92012426c801f0022275c005801b02be042406680748017009c00e4009805a008c0098005013e002418f90c8801300b40118005000e06f400982ab057a09d435a835f0122075c49a9495001226f4030805b07fa348a004c02d00e23cd47a1832b003e004419e800902420fac27a801c800f001479a80230026001c0248adb19524cc4028834301b5001e000802d000a3d0c01180ff055a004c03e805d0fda1ec400382a31d1215547ad916d045a16bc1dd800b005e00d4969803725a20c7c19287bb1e56097c1bf85870f49002e000802d000a3d0c009800705461554744916d1e6a008c20982ad00fa12d44fa800b001a06f402d84df01061c3a005c01305460d7c1788850800f0d7c01180af005a001479a801305561ad413882bb001a06f438780411cde008407740058046004c01688c51d12001402b80070d8e1364021806e800f008c009802d118a0354067805705820afc1af802b013a034c19c8341000e002c03884df00be009406340058002008c009802d118a3a2416082bf015e001436386c9009213644eb89fd09d200fca4a8312800b008c0578013118a0afc4fe80010476008c07f805d0fda1ec4130835f00e60afc0648013005a231474482c1000a251400b947d0066003c576804c802f000411d80ff00ba1fb43d8826104be0d7c19c80af0046004c4628e89016e0b0415f800500e20e6401c801702560136a4a8bed00d900860008f351e860cac38780a50041010e19584b115cd00fe26c8023015e01c415f82c1084e1f4c573804e807300e404093d70172168c0214039a7ae011c2d18abc80430e1422d89f4803b000477f8d471e4d005e07c80db09da0142006c00101f20154795400181da003400d8aa5000216a2006c001003a01da000c013003a2a94000802d001a1b1c195801b0e7a0074363832b003601241aa808d00062acc02580a70182239c05d92d101ee22a4055400d80020a24051800d00423a245528f4300a65154a538017014e1cf401c81190972048c50b8fa28043028c144803f1a6600b400e940906550036000802d000a0aac744801d154a003402b81450656002c0678057003a008c015800301a60afc086895709be0134386899b00bd00360068001005a00141558e8901460a2400e8aa500b2002c9a38021014257a411781f7029a145440e883728aa09741a44059805a0074097832a807f2a947a186b500f2014a015d50d00450006000800d00564af4184809b0556008c1b08381072e2314138810117de014c5528f4308ba1ad2000c01d0002097469f40338cfe016c01f4001803a2a94000831706163c12015c01d063200aa00ec01d0ca600cc02c401d806600741058033005a0c140064059803a47640809492806700cc744801c807b03e401d403380260a245528033063e4a3c184832100c6019c11c87ab10e60aac046800d002200e47a186b51a8e09bc39e8023057a09c41398aa5003a01641af833d007a26f4026800907d613d427c8d4e80b32a941aa9563012a353a01ec321154a018c00f801100460aec033831f015e00f41af82f5067603bc08280a509ee353a01ec3090d5e19c459c40338046007401e8aa521821da44628033138100f6011801d065a2a943b480332bc5008603283b6803b01f40098021007a0072006caa5001900f6016806300462a941ab83391e6a0c5c45a803902663514131828080732a9401c402180260074552831f0042008c190835f007a2b9c037403d827e2b04654956280432a9400e80631eb60c2418f82910f5221ac3d687ff06420ce47a180530022007c0518b7f04d2529c25e83b3036a2b9c08c873c803b004c011801d00b204cc07680211a8a09c41558099252100860168aa500762c1c18c8182803b02a4191830900462a9400e876905620afc010890b154a0ac404494a7078a02141558a6304a619dc03f803d021901fe28d95971081008655282b10eea008200ec023154a0ac412280a901121da417983230612024c00e807f021a10fc155401d954a008c3b482b1160e028c1a3824705820afc1788653064602b401480af026e0074455805b007e2bb41e240ad9b3222f2054c32d00361272049c0a3294d014e049825700a5024e55294d8807300e412e87be80b32a940168059062e2c1a047c4df07f2111c7254089954a3fda03fc32d011201da037c06f292201aa030c04909bd00e682e906b04ae3c4a013d4950241006e1ea80610036005418f80ed00260234864401b802a018419280ed004e050c02480230a3a02f4009808d03f252547a1801f02da006c01c406181da009c8608023118a004a020c8bb015e005418f8063008a004c011808d0556432415d82bd009213641aa88e70a2e13f4456401b80fe006a00fc01f1e69005605480148033022441e401581260054009802300320104038805707ce00a4216802d0556231415e8271022e0b9a00ac02300820064049842d015a1a3435e93510a064c1403080150312023a030c013085a0182056c02d0082004c2168093253604cc03040998546043417f837b02a501863b490c10a5200ca00cc01300c20064049406180920d82020c093293a5054016806101620264031805707a21c3c05680408133505407680b100c20262058d415005a0f9c27281010042))) (q (ReplayFast.packedGroup 3 0x11a002c045154a00240028309000e005c0058e890afe00140038309002a003426c80010faa12c475c806e801b10841ad84df0062117c00782a3121a0b4a005c427000a0024006842106120054005803108d6004400bc6c7003221b2008c001061200542bf800f0d921b041e1893d01e6031c2898165028d003e1ad883d09be023c750858d1a4500360008421000a0c2400a800303b2008c1ab8de506c2239ca4a86150afe02fc6fc8eb900d5002e0008d9f00162bc40a7824a801300141848015001201a4005c0011dfe412412d905c80130014003c30906ae0ce46f28309002a1f52002caa5008a004c011802d000a) (q (ReplayFast.packedGroup 2 0x14860808b160e00240468001061e012c01e800b001a058a000c029000a01dc00384d9096243040468e89010e000c2188009160e012409b80cf00be583400780011dcd001e0148006801f025c011400d834600b2005c309102d00060008bec80130afc0114007954a001407f803b00ba525405c855900f6) (ReplayFast.packedGroup 0 0x13008a10b400380290092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37354 : (runProg 6 (evenMask 217) (s37354,get4 s37354 0) p37354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h28 h32 h44 h46 h76 h82 h84 h88 h94 h96 h102 h104 h106 h108 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z6944,(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R Z4733 u76 76),(R (R Z7664 u28 28) u116 116),(R u79 Z750 79)⟩,⟨Z1808,(R Z5704 u112 112),Z1808,Z1808⟩,⟨(R u63 Z2815 63),Z6416,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u20 Z158 20),Z3842,(R Z7108 u28 28),(R u20 Z158 20)⟩,⟨Z1071,(R (R Z4975 u76 76) u112 112),(R Z7840 u116 116),Z1071⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5962 u82 82),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z3002,Z6568,Z3002,Z3002⟩⟩,⟨⟨Z354,Z4144,(R (R (R Z7234 u28 28) u46 46) u82 82),Z354⟩,⟨Z1283,(R Z5153 u112 112),Z1283,Z1283⟩,⟨Z2339,(R Z6087 u46 46),Z2339,Z2339⟩,⟨Z3215,Z6732,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R Z4478 u102 102),Z7375,(R u79 Z557 79)⟩,⟨(R u32 Z1501 32),Z5431,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2594,(R (R Z6219 u46 46) u82 82),Z2594,Z2594⟩,⟨Z3394,(R Z6837 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R Z6990 u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R Z4792 u106 106),(R Z7695 u94 94),(R u15 Z767 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5791 u102 102),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2880 u40 40),(R (R Z6452 u28 28) u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,Z7144,(R u1 Z213 1)⟩,⟨(R Z1102 u24 24),(R (R Z5028 u76 76) u102 102),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2105,Z5995,Z2105,Z2105⟩,⟨(R u127 Z3050 127),(R Z6616 u46 46),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4268,(R Z7255 u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1318,(R Z5187 u112 112),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6118,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6754 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4576 u112 112),Z7445,(R u79 Z648 79)⟩,⟨Z1519,(R Z5528 u112 112),Z1519,Z1519⟩,⟨Z2664,(R Z6250 u94 94),Z2664,Z2664⟩,⟨Z3464,(R Z6870 u46 46),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R Z7032 u46 46),(R u1 Z44 1)⟩,⟨Z934,Z4867,Z7739,Z934⟩,⟨Z1894,(R (R Z5813 u102 102) u112 112),Z1894,Z1894⟩,⟨(R u49 Z2921 49),(R Z6495 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z267,(R Z4016 u102 102),(R (R Z7176 u28 28) u82 82),Z267⟩,⟨(R u88 Z1162 88),Z5074,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6026,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u108 Z3107 108),Z6667,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z455,Z4312,(R (R Z7288 u46 46) u82 82),Z455⟩,⟨Z1376,(R Z5348 u112 112),Z1376,Z1376⟩,⟨(R u49 Z2518 49),(R Z6158 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R Z6776 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,Z4628,(R (R Z7585 u94 94) u116 116),Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5567 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),Z6286,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3539,(R Z6898 u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R Z7052 u82 82),(R u1 Z104 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R (R Z4912 u76 76) u102 102),(R (R Z7791 u46 46) u116 116),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5852 u106 106),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2965,(R Z6532 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z299 u102 102),(R Z4084 u76 76),(R Z7201 u82 82),(R Z299 u102 102)⟩,⟨Z1236,(R Z5106 u102 102),Z1236,Z1236⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),(R Z6055 u28 28),(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,⟨(R u127 Z3163 127),Z6712,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4408 u112 112),(R Z7333 u28 28),(R Z506 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5389 u102 102),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2540 113),(R (R Z6188 u28 28) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,Z6817,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),(R Z4680 u112 112),(R (R Z7634 u28 28) u94 94),(R u15 Z730 15)⟩,⟨(R Z1761 u102 102),(R Z5647 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2781,Z6326,Z2781,Z2781⟩,⟨Z3602,Z6917,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R Z6972 u28 28),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R (R Z4747 u76 76) u112 112),(R Z7676 u28 28),(R u79 Z754 79)⟩,⟨Z1812,(R (R Z5757 u102 102) u112 112),Z1812,Z1812⟩,⟨(R u127 Z2837 127),Z6426,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3849,(R Z7117 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1076,(R (R Z4987 u76 76) u112 112),(R (R Z7850 u46 46) u116 116),Z1076⟩,⟨(R (R u104 Z2081 104) u112 112),Z5968,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R Z3012 u106 106),Z6580,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4170,(R (R Z7239 u82 82) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1288,(R Z5160 u102 102),Z1288,Z1288⟩,⟨Z2343,(R Z6092 u116 116),Z2343,Z2343⟩,⟨(R Z3225 u94 94),(R Z6737 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4498 u112 112),(R (R Z7392 u46 46) u116 116),(R Z587 u44 44)⟩,⟨Z1505,(R Z5469 u112 112),Z1505,Z1505⟩,⟨(R u49 Z2610 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z6844 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R Z6998 u116 116),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4814,(R (R Z7709 u94 94) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1857 104),(R (R (R Z5798 u102 102) u106 106) u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6459 u28 28),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,Z7150,(R u65 Z227 65)⟩,⟨(R u88 Z1118 88),(R Z5035 u76 76),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2121,Z6000,Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z6622,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4280 u102 102),(R Z7263 u82 82),(R u1 Z414 1)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5192,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6130,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z6760 u46 46) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4593 u102 102) u106 106),Z7459,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5546,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2668,Z6256,Z2668,Z2668⟩,⟨Z3491,(R (R Z6878 u46 46) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7037 u82 82),(R u65 Z65 65)⟩,⟨Z962,(R Z4873 u102 102),(R Z7745 u116 116),Z962⟩,⟨Z1912,(R (R Z5819 u106 106) u112 112),Z1912,Z1912⟩,⟨(R u49 Z2930 49),(R Z6503 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z272,(R Z4034 u112 112),(R Z7180 u82 82),Z272⟩,⟨Z1181,(R Z5081 u106 106),Z1181,Z1181⟩,⟨(R u108 Z2217 108),Z6031,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3116 108),(R (R Z6692 u46 46) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z471,(R Z4336 u102 102),(R Z7292 u82 82),Z471⟩,⟨Z1383,(R Z5359 u112 112),Z1383,Z1383⟩,⟨(R u113 Z2527 113),Z6163,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R Z6782 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,Z4640,Z7591,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5581 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2761,Z6292,Z2761,Z2761⟩,⟨Z3557,(R Z6902 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R Z7064 u46 46),(R u65 Z118 65)⟩,⟨Z1044,(R Z4918 u76 76),(R Z7805 u116 116),Z1044⟩,⟨(R u104 Z2004 104),(R Z5864 u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2981,Z6540,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4096 u76 76) u106 106),(R Z7218 u82 82),(R u15 Z320 15)⟩,⟨Z1254,Z5114,Z1254,Z1254⟩,⟨Z2312,(R Z6060 u94 94),Z2312,Z2312⟩,⟨Z3175,Z6716,Z3175,Z3175⟩⟩,⟨⟨(R Z510 u106 106),Z4432,(R Z7343 u94 94),(R Z510 u106 106)⟩,⟨Z1464,(R Z5398 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2544 49),(R Z6195 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z6821 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z735 15),(R Z4696 u112 112),(R (R Z7641 u28 28) u94 94),(R u15 Z735 15)⟩,⟨Z1773,(R (R Z5676 u102 102) u112 112),Z1773,Z1773⟩,⟨Z2792,Z6342,Z2792,Z2792⟩,⟨Z3614,Z6922,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R (R Z6979 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4758,(R (R Z7684 u28 28) u46 46),(R u15 Z759 15)⟩,⟨Z1817,Z5774,Z1817,Z1817⟩,⟨(R u127 Z2847 127),(R Z6438 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3861,(R Z7126 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1084,(R (R Z5012 u76 76) u102 102),Z1084,Z1084⟩,⟨Z2086,(R Z5983 u28 28),Z2086,Z2086⟩,⟨(R Z3016 u106 106),(R Z6591 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4180,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1296,(R Z5164 u102 102),Z1296,Z1296⟩,⟨Z2384,Z6100,Z2384,Z2384⟩,⟨(R Z3229 u94 94),Z6742,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4510,Z7413,(R (R Z591 u28 28) u44 44)⟩,⟨Z1510,(R (R Z5490 u106 106) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2635 113),(R Z6230 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R Z6853 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,Z7010,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4822 u112 112),(R (R (R Z7727 u46 46) u94 94) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,(R (R Z5803 u102 102) u112 112),Z1873,Z1873⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6472 u28 28),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),Z3934,(R (R Z7167 u46 46) u116 116),(R u65 Z238 65)⟩,⟨Z1142,(R (R Z5041 u76 76) u106 106),Z1142,Z1142⟩,⟨(R Z2133 u106 106),(R Z6014 u46 46),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,Z6628,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z437 65),Z4292,(R (R Z7269 u82 82) u116 116),(R u65 Z437 65)⟩,⟨Z1355,Z5330,Z1355,Z1355⟩,⟨(R (R Z2477 u44 44) u46 46),Z6136,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3254 127),Z6764,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,(R Z4601 u102 102),(R Z7486 u116 116),Z676⟩,⟨(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R Z5554 u102 102),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32)⟩,⟨(R u49 Z2719 49),Z6264,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,(R Z6882 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3761,(R (R Z7042 u82 82) u94 94),(R Z87 u82 82)⟩,⟨(R Z966 u84 84),(R Z4890 u112 112),(R Z7756 u116 116),(R Z966 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5833 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),(R (R Z6519 u46 46) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z284,Z4046,(R (R Z7190 u28 28) u82 82),Z284⟩,⟨(R u88 Z1224 88),Z5088,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u108 Z2224 108),(R Z6036 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),(R Z6700 u46 46),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z478,(R Z4354 u112 112),(R Z7303 u46 46),Z478⟩,⟨Z1392,(R Z5378 u112 112),Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z6170 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6789 u46 46),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z719,(R Z4656 u106 106),(R Z7608 u46 46),Z719⟩,⟨Z1730,(R Z5589 u102 102),Z1730,Z1730⟩,⟨Z2768,(R Z6308 u94 94),Z2768,Z2768⟩,⟨Z3572,(R Z6907 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R Z7095 u28 28),(R u65 Z129 65)⟩,⟨Z1051,(R (R Z4943 u76 76) u102 102),(R Z7813 u46 46),Z1051⟩,⟨(R u104 Z2010 104),Z5872,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2987,(R Z6555 u46 46),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z335 79),(R Z4112 u76 76),(R (R Z7224 u82 82) u116 116),(R u79 Z335 79)⟩,⟨Z1262,Z5130,Z1262,Z1262⟩,⟨Z2321,Z6067,Z2321,Z2321⟩,⟨(R Z3198 u46 46),Z6722,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z517 15),Z4448,Z7353,(R u15 Z517 15)⟩,⟨Z1491,(R Z5408 u112 112),Z1491,Z1491⟩,⟨(R u49 Z2548 49),(R Z6200 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R Z6827 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),Z4708,(R Z7646 u28 28),(R u79 Z742 79)⟩,⟨Z1787,(R Z5683 u112 112),Z1787,Z1787⟩,⟨Z2801,Z6348,Z2801,Z2801⟩,⟨Z3618,Z6930,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R Z6984 u94 94),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4785,(R Z7688 u94 94),(R u15 Z763 15)⟩,⟨Z1828,(R Z5784 u112 112),Z1828,Z1828⟩,⟨Z2855,Z6444,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R Z7133 u46 46),(R u1 Z201 1)⟩,⟨Z1094,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1094,Z1094⟩,⟨Z2095,Z5990,Z2095,Z2095⟩,⟨(R u63 Z3025 63),Z6600,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4260,(R Z7249 u82 82),(R u104 Z394 104)⟩,⟨Z1306,(R Z5176 u106 106),Z1306,Z1306⟩,⟨(R (R Z2398 u102 102) u112 112),Z6106,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3238 63),(R Z6749 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4560,(R (R Z7440 u46 46) u94 94),(R u15 Z634 15)⟩,⟨(R u32 Z1514 32),Z5509,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u20 Z2654 20),Z6242,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3452,(R Z6859 u46 46),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7015,(R u1 Z40 1)⟩,⟨Z889,(R Z4845 u112 112),(R (R Z7731 u94 94) u116 116),Z889⟩,⟨Z1880,(R Z5808 u102 102),Z1880,Z1880⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6486 u28 28),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z256,Z4000,(R Z7171 u116 116),Z256⟩,⟨(R u88 Z1156 88),(R Z5050 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2145,(R Z6019 u116 116),Z2145,Z2145⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6662 u116 116),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4304,(R (R Z7280 u82 82) u116 116),(R u65 Z447 65)⟩,⟨Z1369,Z5337,Z1369,Z1369⟩,⟨(R u49 Z2510 49),Z6147,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z6770,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z688,(R Z4612 u102 102),(R (R Z7575 u28 28) u116 116),Z688⟩,⟨Z1659,(R Z5559 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2733 113),(R Z6280 u46 46),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,(R Z6889 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R Z7047 u82 82),(R u1 Z92 1)⟩,⟨(R u20 Z974 20),(R Z4900 u112 112),(R Z7766 u116 116),(R u20 Z974 20)⟩,⟨Z1931,(R (R Z5847 u106 106) u112 112),Z1931,Z1931⟩,⟨(R u113 Z2955 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4064 u76 76),(R Z7196 u82 82),(R Z295 u102 102)⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z5098 u112 112),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨(R u108 Z2276 108),Z6043,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3152 127),(R Z6706 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z484,Z4374,Z7324,Z484⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5385 u102 102),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2535 113),(R Z6182 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),Z6808,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4668 u106 106),(R (R Z7627 u46 46) u116 116),(R Z723 u94 94)⟩,⟨Z1737,(R Z5619 u102 102),Z1737,Z1737⟩,⟨Z2776,Z6314,Z2776,Z2776⟩,⟨Z3591,(R (R Z6913 u46 46) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3829,Z7099,(R u20 Z147 20)⟩,⟨Z1058,(R Z4967 u76 76),Z7817,Z1058⟩,⟨(R u104 Z2062 104),Z5955,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2991,(R Z6560 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z344 79),Z4134,(R (R Z7228 u28 28) u82 82),(R u79 Z344 79)⟩,⟨Z1268,Z5136,Z1268,Z1268⟩,⟨Z2329,Z6078,Z2329,Z2329⟩,⟨Z3208,(R Z6728 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R Z4456 u112 112),Z7361,(R u79 Z550 79)⟩,⟨(R Z1495 u94 94),Z5419,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2572 113),(R Z6210 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,(R Z6831 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),(R Z4718 u112 112),(R Z7651 u28 28),(R u79 Z746 79)⟩,⟨Z1796,(R Z5694 u112 112),Z1796,Z1796⟩,⟨(R Z2805 u102 102),Z6410,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3633,Z6936,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R Z6959 u28 28),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R Z4735 u76 76),(R Z7665 u28 28),(R u79 Z751 79)⟩,⟨Z1809,Z5706,Z1809,Z1809⟩,⟨(R u63 Z2821 63),Z6418,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z159,Z3845,(R Z7112 u28 28),Z159⟩,⟨Z1072,(R Z4976 u76 76),(R Z7841 u116 116),Z1072⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5963 u82 82),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z3004,Z6571,Z3004,Z3004⟩⟩,⟨⟨Z364,Z4152,(R (R (R Z7235 u28 28) u82 82) u116 116),Z364⟩,⟨Z1285,Z5156,Z1285,Z1285⟩,⟨Z2340,(R Z6088 u46 46),Z2340,Z2340⟩,⟨Z3217,Z6733,Z3217,Z3217⟩⟩,⟨⟨(R Z562 u76 76),Z4484,Z7376,(R Z562 u76 76)⟩,⟨(R u32 Z1502 32),(R Z5447 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2596 49),(R (R Z6220 u46 46) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,(R Z6838 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,Z6992,(R u65 Z28 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4795 u112 112),(R (R Z7702 u94 94) u116 116),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 Z1851 104),(R (R Z5792 u102 102) u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2881 u24 24),(R Z6454 u28 28),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,Z7146,(R u65 Z221 65)⟩,⟨(R u88 Z1105 88),(R (R Z5029 u76 76) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2107,Z5996,Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R Z6618 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z4274,(R Z7256 u82 82),Z406⟩,⟨Z1324,(R Z5188 u112 112),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6120,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6755 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4580,(R Z7449 u46 46),(R u79 Z656 79)⟩,⟨Z1520,Z5529,Z1520,Z1520⟩,⟨(R u20 Z2665 20),(R Z6252 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3465,(R Z6871 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R Z7034 u116 116),(R u1 Z45 1)⟩,⟨Z935,(R (R Z4869 u102 102) u106 106),Z7740,Z935⟩,⟨Z1896,(R Z5814 u102 102),Z1896,Z1896⟩,⟨(R u49 Z2926 49),(R Z6496 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z268,(R Z4024 u106 106),(R (R Z7177 u82 82) u94 94),Z268⟩,⟨(R u88 Z1165 88),Z5076,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2189,Z6027,Z2189,Z2189⟩,⟨(R u108 Z3109 108),Z6668,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z459,Z4320,(R (R Z7289 u46 46) u82 82),Z459⟩,⟨Z1377,(R Z5354 u102 102),Z1377,Z1377⟩,⟨(R u49 Z2524 49),(R Z6159 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z6777,Z3264,Z3264⟩⟩,⟨⟨Z704,(R Z4633 u112 112),(R Z7587 u94 94),Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5568 u106 106) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),Z6287,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,Z6899,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,Z7058,(R u65 Z115 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R Z4913 u76 76),(R Z7794 u116 116),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z1977,(R Z5853 u112 112),Z1977,Z1977⟩,⟨Z2975,Z6536,Z2975,Z2975⟩⟩,⟨⟨Z300,(R (R Z4086 u76 76) u102 102),(R (R Z7215 u28 28) u82 82),Z300⟩,⟨Z1239,(R Z5108 u106 106),Z1239,Z1239⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),(R Z6056 u28 28),(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,⟨(R u127 Z3164 127),Z6713,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4412,(R (R Z7339 u28 28) u46 46),(R (R Z507 u76 76) u106 106)⟩,⟨Z1447,(R Z5390 u106 106),Z1447,Z1447⟩,⟨Z2541,(R (R Z6190 u82 82) u94 94),Z2541,Z2541⟩,⟨Z3318,(R (R Z6818 u28 28) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4684,(R (R Z7637 u28 28) u94 94),(R u15 Z731 15)⟩,⟨(R Z1762 u106 106),(R Z5665 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2783,(R Z6334 u46 46),Z2783,Z2783⟩,⟨Z3603,Z6919,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z6974 u28 28),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),Z4754,(R Z7677 u28 28),(R u79 Z755 79)⟩,⟨Z1813,(R Z5758 u102 102),Z1813,Z1813⟩,⟨(R u127 Z2840 127),(R Z6434 u46 46),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z189 u76 76),Z3854,(R Z7120 u94 94),(R Z189 u76 76)⟩,⟨Z1081,(R (R Z4993 u76 76) u102 102),(R Z7851 u46 46),Z1081⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z5970,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z3013,(R Z6587 u46 46),Z3013,Z3013⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4174 u112 112),(R (R Z7240 u82 82) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1293,(R (R Z5161 u102 102) u112 112),Z1293,Z1293⟩,⟨Z2344,Z6094,Z2344,Z2344⟩,⟨(R Z3226 u94 94),Z6738,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4500 u112 112),(R Z7394 u46 46),(R (R Z588 u28 28) u44 44)⟩,⟨Z1507,(R (R Z5477 u102 102) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2632 113),(R Z6226 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z6845 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,Z7000,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4816,(R Z7710 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z1859 108),(R (R Z5800 u102 102) u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6460 u28 28),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,Z7151,(R u65 Z232 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5037 u76 76) u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2122,Z6006,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6623,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4282,(R Z7264 u82 82),(R u1 Z415 1)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5315,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6131,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z6761 u82 82) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4596 u102 102) u106 106),Z7467,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5547 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,Z6258,Z2700,Z2700⟩,⟨Z3493,(R Z6879 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7038 u82 82),(R u65 Z66 65)⟩,⟨Z963,(R Z4879 u112 112),Z7746,Z963⟩,⟨Z1913,(R Z5824 u112 112),Z1913,Z1913⟩,⟨(R u49 Z2932 49),(R Z6504 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z273,(R Z4036 u112 112),(R (R Z7184 u46 46) u82 82),Z273⟩,⟨(R u88 Z1211 88),(R Z5084 u112 112),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u108 Z2218 108),Z6032,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3119 u116 116),(R Z6695 u46 46),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z472,(R Z4344 u106 106),(R Z7296 u94 94),Z472⟩,⟨Z1388,Z5360,Z1388,Z1388⟩,⟨(R u113 Z2528 113),Z6164,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6783,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z712,Z4644,(R Z7593 u46 46),Z712⟩,⟨Z1712,(R Z5582 u112 112),Z1712,Z1712⟩,⟨Z2762,Z6298,Z2762,Z2762⟩,⟨Z3559,(R Z6904 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R Z7065 u116 116),(R u65 Z126 65)⟩,⟨Z1045,(R Z4920 u76 76),Z7806,Z1045⟩,⟨(R u104 Z2006 104),(R Z5869 u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2984,Z6547,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z328 79),(R Z4104 u76 76),(R Z7219 u82 82),(R u79 Z328 79)⟩,⟨Z1256,Z5115,Z1256,Z1256⟩,⟨Z2313,Z6062,Z2313,Z2313⟩,⟨Z3177,(R Z6719 u28 28),Z3177,Z3177⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4436 u102 102),(R (R Z7349 u46 46) u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1470 u31 31),(R (R Z5399 u106 106) u112 112),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2545 49),(R Z6196 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z6823 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z737 15),Z4700,(R (R Z7642 u28 28) u94 94),(R u15 Z737 15)⟩,⟨Z1774,(R Z5677 u102 102),Z1774,Z1774⟩,⟨Z2794,Z6343,Z2794,Z2794⟩,⟨Z3615,Z6924,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z6980 u28 28),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R Z4761 u106 106),(R (R Z7685 u28 28) u116 116),(R u15 Z760 15)⟩,⟨Z1818,(R Z5775 u112 112),Z1818,Z1818⟩,⟨(R u127 Z2849 127),(R Z6440 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3863,(R Z7127 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1085,(R (R Z5014 u76 76) u106 106),Z1085,Z1085⟩,⟨Z2087,(R Z5984 u28 28),Z2087,Z2087⟩,⟨(R Z3017 u106 106),Z6594,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u88 Z391 88),Z4184,(R (R Z7246 u82 82) u94 94),(R u88 Z391 88)⟩,⟨Z1297,(R Z5168 u112 112),Z1297,Z1297⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6102 u82 82),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3233 63),(R Z6745 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,Z4512,(R (R Z7423 u28 28) u94 94),Z618⟩,⟨(R u32 Z1511 32),(R Z5503 u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2636 113),(R Z6231 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,Z6854,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,(R Z7012 u46 46),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4823,(R (R Z7728 u46 46) u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1874,(R Z5804 u102 102),Z1874,Z1874⟩,⟨(R u104 Z2899 104),(R (R Z6482 u28 28) u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3976 u76 76),(R Z7168 u46 46),(R u65 Z239 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5042 u76 76),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2134 u106 106),(R Z6015 u46 46),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3093 u28 28),(R Z6658 u46 46),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z440 65),Z4296,(R Z7270 u82 82),(R u65 Z440 65)⟩,⟨Z1356,(R Z5331 u102 102),Z1356,Z1356⟩,⟨(R (R Z2478 u40 40) u46 46),Z6138,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3255 127),(R Z6767 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z682,(R Z4604 u102 102),(R Z7487 u116 116),Z682⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R (R Z5555 u102 102) u112 112),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u113 Z2727 113),Z6270,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,Z6883,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R Z7043 u82 82),Z88⟩,⟨(R Z967 u84 84),(R Z4894 u112 112),(R (R Z7763 u46 46) u116 116),(R Z967 u84 84)⟩,⟨(R Z1922 u102 102),(R Z5834 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),(R (R Z6520 u46 46) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z287,(R Z4052 u76 76),(R (R Z7191 u82 82) u94 94),Z287⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z5090,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R u108 Z2225 108),Z6038,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3137 63),(R Z6702 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z480,(R Z4356 u112 112),(R Z7304 u116 116),Z480⟩,⟨Z1393,(R Z5382 u102 102),Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R Z6172 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R Z6790 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4658 u106 106) u112 112),(R Z7609 u116 116),(R Z720 u94 94)⟩,⟨Z1734,(R Z5591 u106 106),Z1734,Z1734⟩,⟨Z2769,Z6310,Z2769,Z2769⟩,⟨Z3575,(R Z6908 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7096 u94 94),(R u65 Z130 65)⟩,⟨Z1052,(R (R Z4945 u76 76) u106 106),(R Z7814 u46 46),Z1052⟩,⟨(R u104 Z2013 104),Z5891,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2988,(R Z6556 u46 46),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z340 79),(R Z4116 u76 76),(R Z7225 u82 82),(R u79 Z340 79)⟩,⟨Z1264,(R Z5131 u106 106),Z1264,Z1264⟩,⟨Z2326,Z6068,Z2326,Z2326⟩,⟨(R Z3200 u46 46),Z6723,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z518 15),Z4450,Z7356,(R u15 Z518 15)⟩,⟨Z1492,(R Z5412 u112 112),Z1492,Z1492⟩,⟨(R u49 Z2549 49),(R Z6202 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3335,(R Z6828 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z743 79),(R Z4710 u112 112),(R (R Z7648 u28 28) u46 46),(R u79 Z743 79)⟩,⟨Z1788,Z5686,Z1788,Z1788⟩,⟨(R Z2802 u102 102),(R Z6402 u28 28),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3619,Z6931,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R Z6986 u94 94),(R u65 Z24 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4787,(R Z7689 u94 94),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1834,(R Z5785 u112 112),Z1834,Z1834⟩,⟨Z2859,Z6446,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R Z7134 u116 116),(R u1 Z206 1)⟩,⟨Z1095,(R (R Z5023 u76 76) u102 102),Z1095,Z1095⟩,⟨Z2096,Z5991,Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z6607,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4262,(R Z7251 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1307,(R Z5177 u106 106),Z1307,Z1307⟩,⟨(R (R Z2399 u102 102) u106 106),Z6108,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),(R Z6751 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4561 u106 106),(R (R Z7441 u94 94) u116 116),(R u79 Z645 79)⟩,⟨(R u32 Z1515 32),Z5522,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2655,Z6244,Z2655,Z2655⟩,⟨Z3456,(R Z6860 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R Z7023 u46 46),(R u1 Z41 1)⟩,⟨Z917,Z4848,(R Z7732 u94 94),Z917⟩,⟨Z1885,(R Z5810 u102 102),Z1885,Z1885⟩,⟨Z2912,(R Z6488 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z261,Z4002,Z7172,Z261⟩,⟨(R u88 Z1158 88),(R (R Z5051 u76 76) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2146,Z6022,Z2146,Z2146⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6663 u116 116),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4306,(R Z7281 u82 82),(R u65 Z449 65)⟩,⟨Z1370,Z5339,Z1370,Z1370⟩,⟨(R u49 Z2511 49),Z6148,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z6771,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4616 u102 102),(R Z7577 u28 28),(R Z693 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5561,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6282 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,(R Z6890 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R (R Z7049 u46 46) u82 82),(R u1 Z100 1)⟩,⟨(R u20 Z980 20),(R Z4905 u76 76),(R Z7767 u116 116),(R u20 Z980 20)⟩,⟨Z1934,(R (R Z5848 u106 106) u112 112),Z1934,Z1934⟩,⟨(R u113 Z2956 113),(R Z6526 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4068 u76 76),(R (R Z7198 u46 46) u82 82),(R Z296 u102 102)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5102,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),Z6050,(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨(R u127 Z3153 127),(R Z6707 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z485,Z4376,(R Z7328 u46 46),Z485⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5386 u102 102) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6184 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),Z6810,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4674,(R Z7629 u46 46),(R u15 Z726 15)⟩,⟨Z1754,(R (R Z5621 u102 102) u112 112),Z1754,Z1754⟩,⟨Z2777,Z6316,Z2777,Z2777⟩,⟨Z3596,(R (R Z6914 u82 82) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3830,(R Z7104 u116 116),(R u20 Z149 20)⟩,⟨Z1064,(R Z4969 u76 76),(R (R Z7837 u46 46) u116 116),Z1064⟩,⟨(R u104 Z2063 104),Z5956,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2992,Z6562,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z4138,(R (R Z7229 u28 28) u82 82),(R u79 Z346 79)⟩,⟨Z1273,Z5137,Z1273,Z1273⟩,⟨Z2330,Z6079,Z2330,Z2330⟩,⟨Z3209,Z6729,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),Z4460,(R Z7367 u116 116),(R u79 Z551 79)⟩,⟨(R Z1496 u94 94),Z5421,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2573 113),(R Z6211 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,(R Z6833 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),(R Z4720 u112 112),(R (R Z7657 u28 28) u116 116),(R u79 Z747 79)⟩,⟨Z1797,(R Z5698 u112 112),Z1797,Z1797⟩,⟨Z2806,Z6411,Z2806,Z2806⟩,⟨Z3635,Z6937,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z6963,(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R Z4737 u76 76),(R (R Z7674 u28 28) u46 46),(R u79 Z752 79)⟩,⟨Z1810,Z5707,Z1810,Z1810⟩,⟨(R u63 Z2826 63),Z6419,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u20 Z160 20),Z3847,(R (R Z7114 u28 28) u46 46),(R u20 Z160 20)⟩,⟨Z1074,(R Z4978 u76 76),Z7842,Z1074⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5964 u82 82),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3006,Z6572,Z3006,Z3006⟩⟩,⟨⟨(R Z375 u40 40),Z4160,(R (R Z7236 u28 28) u82 82),(R Z375 u40 40)⟩,⟨Z1286,(R (R Z5158 u102 102) u106 106),Z1286,Z1286⟩,⟨Z2341,(R Z6090 u116 116),Z2341,Z2341⟩,⟨Z3220,Z6735,Z3220,Z3220⟩⟩,⟨⟨Z567,Z4492,(R Z7385 u116 116),Z567⟩,⟨(R u32 Z1503 32),Z5452,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2597 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z6840,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,Z6993,(R u65 Z29 65)⟩,⟨(R u79 Z786 79),Z4798,(R Z7706 u94 94),(R u79 Z786 79)⟩,⟨(R u108 Z1853 108),(R (R Z5796 u102 102) u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6455 u28 28),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R Z7148 u46 46),(R u65 Z225 65)⟩,⟨(R u88 Z1106 88),(R Z5030 u76 76),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2108,Z5998,Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z6619 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4276,(R (R Z7261 u46 46) u82 82),(R u1 Z408 1)⟩,⟨Z1330,(R Z5189 u112 112),Z1330,Z1330⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6124 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6756 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4584,(R Z7450 u116 116),(R u79 Z657 79)⟩,⟨Z1525,Z5531,Z1525,Z1525⟩,⟨(R u20 Z2666 20),Z6254,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3467,Z6872,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R Z7035 u116 116),(R u65 Z62 65)⟩,⟨Z960,(R Z4870 u102 102),Z7742,Z960⟩,⟨Z1897,(R Z5815 u102 102),Z1897,Z1897⟩,⟨(R u49 Z2927 49),(R Z6499 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z270,Z4028,(R Z7178 u82 82),Z270⟩,⟨Z1168,Z5078,Z1168,Z1168⟩,⟨(R Z2212 u44 44),Z6028,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3110,Z6672,Z3110,Z3110⟩⟩,⟨⟨Z463,Z4324,(R (R Z7290 u82 82) u116 116),Z463⟩,⟨Z1381,Z5355,Z1381,Z1381⟩,⟨(R u113 Z2525 113),(R Z6160 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z6778,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,(R Z4634 u112 112),Z7588,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5569 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z6288,Z2750,Z2750⟩,⟨Z3543,Z6900,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,Z7060,(R u65 Z116 65)⟩,⟨Z1023,(R Z4916 u76 76),(R Z7795 u116 116),Z1023⟩,⟨(R Z2001 u40 40),(R Z5857 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2977,Z6538,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4088 u76 76) u102 102),(R (R Z7216 u82 82) u94 94),(R u15 Z308 15)⟩,⟨Z1242,(R Z5111 u112 112),Z1242,Z1242⟩,⟨(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u112 112),(R Z6058 u94 94),(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u112 112)⟩,⟨(R u127 Z3165 127),(R Z6714 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4419,(R (R Z7340 u28 28) u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨Z1452,(R Z5393 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R Z6819 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),Z4692,(R (R (R Z7639 u28 28) u46 46) u94 94),(R u15 Z732 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5668 u112 112),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2788,(R Z6336 u46 46),Z2788,Z2788⟩,⟨Z3604,(R Z6920 u28 28),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R Z6976 u28 28),(R u1 Z15 1)⟩,⟨(R u79 Z757 79),Z4755,(R (R (R Z7682 u28 28) u46 46) u116 116),(R u79 Z757 79)⟩,⟨Z1814,(R Z5759 u102 102),Z1814,Z1814⟩,⟨(R u127 Z2841 127),(R Z6435 u46 46),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3858,(R Z7122 u94 94),(R Z190 u84 84)⟩,⟨Z1082,(R (R Z4998 u76 76) u112 112),(R Z7852 u116 116),Z1082⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R Z3014 u106 106),(R Z6588 u46 46),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4176 u112 112),(R (R Z7242 u82 82) u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1294,(R Z5162 u102 102),Z1294,Z1294⟩,⟨Z2345,Z6095,Z2345,Z2345⟩,⟨(R Z3227 u94 94),Z6739,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4504,(R Z7395 u116 116),(R (R Z589 u28 28) u44 44)⟩,⟨Z1508,(R Z5478 u102 102),Z1508,Z1508⟩,⟨(R u113 Z2633 113),(R Z6227 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,Z6846,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,(R Z7006 u116 116),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4817 u102 102),(R (R Z7719 u46 46) u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5801 u102 102) u106 106),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u104 Z2888 104),(R Z6462 u28 28),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R Z7159 u46 46),(R u65 Z233 65)⟩,⟨Z1129,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1129,Z1129⟩,⟨(R Z2130 u106 106),Z6007,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z6624,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4284,(R Z7266 u82 82),(R u1 Z426 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5323 u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6132,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6762 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,(R Z4597 u102 102),(R Z7476 u116 116),Z669⟩,⟨(R u32 Z1622 32),Z5550,(R u32 Z1622 32),(R u32 Z1622 32)⟩,⟨(R u49 Z2706 49),Z6260,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,(R Z6880 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7040 u82 82),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R (R Z4885 u106 106) u112 112),Z7747,(R Z964 u84 84)⟩,⟨(R Z1918 u102 102),(R Z5828 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),(R Z6511 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z275,Z4040,(R Z7186 u82 82),Z275⟩,⟨(R u88 Z1212 88),Z5085,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u108 Z2219 108),(R Z6034 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3124,(R Z6696 u46 46),Z3124,Z3124⟩⟩,⟨⟨Z474,Z4348,Z7297,Z474⟩,⟨Z1389,Z5362,Z1389,Z1389⟩,⟨(R u113 Z2529 113),Z6166,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z6784,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,Z4648,(R Z7594 u116 116),Z715⟩,⟨Z1723,(R Z5583 u112 112),Z1723,Z1723⟩,⟨Z2765,Z6300,Z2765,Z2765⟩,⟨Z3560,(R (R Z6905 u28 28) u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,Z7066,(R u65 Z127 65)⟩,⟨Z1046,(R Z4938 u76 76),Z7807,Z1046⟩,⟨(R u104 Z2007 104),(R Z5870 u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2985,Z6548,Z2985,Z2985⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4106 u76 76) u112 112),(R Z7221 u82 82),(R u79 Z331 79)⟩,⟨Z1259,(R Z5120 u106 106),Z1259,Z1259⟩,⟨(R Z2318 u46 46),Z6063,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3182,(R Z6720 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z512,Z4440,(R (R Z7350 u94 94) u116 116),Z512⟩,⟨(R Z1471 u31 31),(R Z5400 u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2546 49),(R Z6198 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R (R Z6825 u28 28) u46 46),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z739 15),Z4704,(R Z7643 u28 28),(R u15 Z739 15)⟩,⟨Z1783,(R Z5678 u102 102),Z1783,Z1783⟩,⟨Z2797,Z6344,Z2797,Z2797⟩,⟨Z3616,(R Z6928 u46 46),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R Z6981 u28 28),(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4764 u112 112),(R (R Z7686 u28 28) u116 116),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1821,(R Z5779 u112 112),Z1821,Z1821⟩,⟨(R u127 Z2850 127),Z6442,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z194,Z3864,Z7128,Z194⟩,⟨Z1086,(R (R Z5017 u76 76) u112 112),Z1086,Z1086⟩,⟨Z2089,(R Z5986 u94 94),Z2089,Z2089⟩,⟨Z3018,Z6595,Z3018,Z3018⟩⟩,⟨⟨(R u104 Z392 104),Z4186,(R (R Z7247 u82 82) u94 94),(R u104 Z392 104)⟩,⟨Z1298,(R (R Z5174 u106 106) u112 112),Z1298,Z1298⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6103 u82 82),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3234 63),Z6746,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4553 u102 102),(R (R Z7431 u28 28) u116 116),(R u15 Z621 15)⟩,⟨(R u32 Z1512 32),(R Z5504 u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2645 u116 116),(R Z6232 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3436,Z6855,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3706,(R Z7013 u116 116),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4825,(R (R Z7729 u46 46) u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1875,(R Z5806 u102 102),Z1875,Z1875⟩,⟨(R u88 Z2900 88),(R (R Z6483 u28 28) u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z244,Z3980,(R Z7169 u46 46),Z244⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5043 u76 76) u112 112),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2135,(R Z6016 u46 46),Z2135,Z2135⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6659 u46 46),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4298 u112 112),(R Z7271 u82 82),(R u65 Z441 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5333 u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6139,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3256 127),(R Z6768 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z683,(R (R Z4606 u102 102) u112 112),(R (R Z7567 u28 28) u94 94),Z683⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z5556 u102 102),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u113 Z2731 113),Z6272,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3521,(R Z6884 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R Z7044 u82 82),(R u1 Z90 1)⟩,⟨Z969,(R Z4898 u112 112),(R Z7764 u46 46),Z969⟩,⟨Z1923,(R (R Z5839 u106 106) u112 112),Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z290,(R Z4058 u76 76),(R Z7192 u82 82),Z290⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),Z5094,(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2230,Z6040,Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R Z6703 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z482,Z4360,Z7305,Z482⟩,⟨Z1424,(R (R Z5383 u102 102) u106 106),Z1424,Z1424⟩,⟨(R u113 Z2533 113),(R Z6174 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6791,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4660 u106 106) u112 112),Z7610,(R Z721 u94 94)⟩,⟨Z1735,(R Z5594 u112 112),Z1735,Z1735⟩,⟨Z2773,Z6311,Z2773,Z2773⟩,⟨Z3578,(R Z6909 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3826,Z7097,Z139⟩,⟨Z1053,(R (R Z4948 u76 76) u112 112),(R Z7815 u116 116),Z1053⟩,⟨Z2016,Z5915,Z2016,Z2016⟩,⟨Z2989,(R Z6558 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z341 79),Z4126,(R Z7226 u82 82),(R u79 Z341 79)⟩,⟨Z1265,(R Z5134 u112 112),Z1265,Z1265⟩,⟨Z2327,Z6070,Z2327,Z2327⟩,⟨(R Z3201 u46 46),Z6725,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z519 15),Z4452,(R Z7359 u116 116),(R u15 Z519 15)⟩,⟨Z1493,(R Z5413 u112 112),Z1493,Z1493⟩,⟨(R u49 Z2550 49),(R Z6203 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3341,(R Z6829 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z744 79),(R Z4712 u112 112),(R (R Z7649 u28 28) u116 116),(R u79 Z744 79)⟩,⟨Z1789,(R (R Z5689 u106 106) u112 112),Z1789,Z1789⟩,⟨(R Z2803 u102 102),(R Z6404 u28 28),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3620,(R Z6934 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R (R Z6988 u46 46) u94 94),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),Z4789,(R (R Z7693 u46 46) u94 94),(R u15 Z765 15)⟩,⟨(R u104 Z1845 104),(R (R Z5789 u102 102) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2860,Z6448,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z207 1),Z3875,Z7135,(R u1 Z207 1)⟩,⟨Z1096,(R (R Z5024 u76 76) u102 102),Z1096,Z1096⟩,⟨Z2099,Z5992,Z2099,Z2099⟩,⟨(R u127 Z3045 127),Z6608,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4266,(R (R Z7253 u46 46) u82 82),(R u104 Z397 104)⟩,⟨Z1308,(R Z5179 u112 112),Z1308,Z1308⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6110,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R (R Z6752 u28 28) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4568,(R Z7442 u94 94),(R u79 Z646 79)⟩,⟨(R u32 Z1516 32),(R Z5523 u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u20 Z2656 20),(R Z6246 u28 28),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3458,Z6861,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7024 u116 116),(R u1 Z42 1)⟩,⟨(R u20 Z922 20),(R Z4859 u102 102),Z7733,(R u20 Z922 20)⟩,⟨Z1892,(R (R Z5811 u102 102) u112 112),Z1892,Z1892⟩,⟨(R u49 Z2917 49),(R Z6490 u28 28),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z262,Z4004,(R Z7173 u82 82),Z262⟩,⟨(R u88 Z1159 88),(R (R Z5052 u76 76) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2156,Z6023,Z2156,Z2156⟩,⟨(R u108 Z3100 108),(R Z6664 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4308,(R Z7282 u82 82),(R u65 Z450 65)⟩,⟨Z1371,Z5340,Z1371,Z1371⟩,⟨(R u49 Z2514 49),(R Z6155 u46 46),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z6773,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4618 u102 102),(R Z7578 u94 94),(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5562 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6283 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3528,Z6891,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R (R Z7050 u82 82) u116 116),(R u1 Z101 1)⟩,⟨(R u20 Z986 20),(R Z4909 u76 76),Z7768,(R u20 Z986 20)⟩,⟨Z1943,(R (R Z5849 u106 106) u112 112),Z1943,Z1943⟩,⟨(R u113 Z2958 113),(R Z6527 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4072 u76 76),(R (R Z7199 u82 82) u116 116),(R Z297 u102 102)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z5103,(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u106 106) 108) u112 112),Z6051,(R (R u108 (R (R Z2290 u76 76) u106 106) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u106 106) 108) u112 112)⟩,⟨(R u127 Z3154 127),(R Z6708 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z491,Z4384,(R Z7329 u116 116),Z491⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5387 u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),(R (R Z6186 u28 28) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),Z6812,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4676,(R Z7631 u116 116),(R u15 Z727 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5634 u106 106) u112 112),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2778,Z6318,Z2778,Z2778⟩,⟨Z3598,(R Z6915 u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z150,Z3831,Z7106,Z150⟩,⟨Z1065,(R (R Z4970 u76 76) u102 102),(R Z7838 u46 46),Z1065⟩,⟨(R u104 Z2066 104),Z5959,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2995,Z6563,Z2995,Z2995⟩⟩,⟨⟨Z349,Z4140,(R (R Z7230 u28 28) u82 82),Z349⟩,⟨Z1274,(R Z5148 u102 102),Z1274,Z1274⟩,⟨Z2331,Z6080,Z2331,Z2331⟩,⟨Z3211,Z6730,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z555 79),Z4466,Z7371,(R u79 Z555 79)⟩,⟨(R Z1497 u94 94),(R Z5427 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2575 113),(R Z6212 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R (R Z6835 u46 46) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),Z4724,(R Z7658 u28 28),(R u79 Z748 79)⟩,⟨Z1799,(R Z5702 u112 112),Z1799,Z1799⟩,⟨(R u63 Z2811 63),Z6412,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3637,(R Z6942 u46 46),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R (R Z6971 u28 28) u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),(R (R Z4742 u76 76) u102 102),(R (R Z7675 u28 28) u116 116),(R u79 Z753 79)⟩,⟨Z1811,(R (R Z5754 u102 102) u106 106),Z1811,Z1811⟩,⟨(R u127 Z2834 127),Z6420,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u20 Z161 20),Z3848,(R (R Z7115 u28 28) u116 116),(R u20 Z161 20)⟩,⟨Z1075,(R Z4979 u76 76),(R (R Z7849 u46 46) u116 116),Z1075⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5966,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z3009,Z6579,Z3009,Z3009⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4168,(R (R Z7237 u28 28) u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,(R Z5159 u102 102),Z1287,Z1287⟩,⟨Z2342,(R Z6091 u116 116),Z2342,Z2342⟩,⟨Z3224,(R Z6736 u28 28),Z3224,Z3224⟩⟩,⟨⟨(R Z586 u28 28),Z4496,Z7387,(R Z586 u28 28)⟩,⟨(R u32 Z1504 32),(R Z5464 u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2598 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,Z6842,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R Z6997 u46 46),(R u65 Z30 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4809 u112 112),(R (R Z7708 u46 46) u94 94),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5797 u102 102) u106 106),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6456 u28 28),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R Z7149 u116 116),(R u65 Z226 65)⟩,⟨Z1112,(R (R Z5032 u76 76) u112 112),Z1112,Z1112⟩,⟨Z2109,Z5999,Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R Z6620 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4278 u102 102),(R (R Z7262 u82 82) u116 116),(R u1 Z411 1)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5191,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6128 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6758 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4592 u102 102),(R Z7458 u116 116),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5544 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2667 20),Z6255,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3488,Z6873,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,Z7036,(R u65 Z63 65)⟩,⟨Z961,(R (R Z4872 u102 102) u112 112),(R Z7744 u46 46),Z961⟩,⟨Z1911,(R Z5816 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2929 49),(R Z6500 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z271,Z4032,(R Z7179 u82 82),Z271⟩,⟨Z1174,Z5080,Z1174,Z1174⟩,⟨(R Z2214 u44 44),Z6030,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3113 108),(R (R Z6691 u46 46) u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z470,Z4332,(R (R Z7291 u82 82) u116 116),Z470⟩,⟨Z1382,(R Z5356 u106 106),Z1382,Z1382⟩,⟨(R u113 Z2526 113),Z6162,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6781 u28 28),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R Z4636 u112 112),Z7589,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5571 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6290,Z2753,Z2753⟩,⟨Z3553,(R Z6901 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,Z7062,(R u65 Z117 65)⟩,⟨Z1025,(R (R Z4917 u76 76) u112 112),(R Z7804 u46 46),Z1025⟩,⟨(R Z2002 u40 40),(R Z5863 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2978,Z6539,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z309 15),(R Z4092 u76 76),(R Z7217 u82 82),(R u15 Z309 15)⟩,⟨Z1251,Z5112,Z1251,Z1251⟩,⟨Z2295,(R Z6059 u94 94),Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6715,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4424,(R Z7341 u28 28),(R (R Z509 u76 76) u106 106)⟩,⟨Z1456,Z5396,Z1456,Z1456⟩,⟨(R u49 Z2543 49),(R Z6194 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R Z6820 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z734 15),(R Z4694 u112 112),(R (R (R Z7640 u28 28) u94 94) u116 116),(R u15 Z734 15)⟩,⟨Z1770,Z5671,Z1770,Z1770⟩,⟨Z2790,(R Z6338 u116 116),Z2790,Z2790⟩,⟨Z3613,(R Z6921 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R (R Z6978 u28 28) u46 46),(R u1 Z18 1)⟩,⟨Z758,Z4756,(R (R Z7683 u28 28) u46 46),Z758⟩,⟨Z1815,(R (R Z5770 u106 106) u112 112),Z1815,Z1815⟩,⟨(R u127 Z2846 127),(R Z6436 u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3860,(R (R Z7125 u94 94) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1083,(R Z5001 u76 76),Z1083,Z1083⟩,⟨Z2084,(R Z5982 u28 28),Z2084,Z2084⟩,⟨(R Z3015 u106 106),(R Z6590 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z382 88),Z4178,(R (R (R Z7244 u46 46) u82 82) u94 94),(R u88 Z382 88)⟩,⟨Z1295,(R Z5163 u102 102),Z1295,Z1295⟩,⟨Z2347,Z6098,Z2347,Z2347⟩,⟨(R Z3228 u94 94),Z6740,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4508,(R Z7396 u116 116),(R (R Z590 u28 28) u44 44)⟩,⟨Z1509,(R Z5484 u112 112),Z1509,Z1509⟩,⟨(R u113 Z2634 113),(R Z6228 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,Z6847,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3701,Z7007,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4819 u106 106),(R (R Z7720 u94 94) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R Z5802 u102 102),Z1871,Z1871⟩,⟨(R u88 Z2889 88),(R Z6464 u28 28),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R Z7160 u116 116),(R u65 Z237 65)⟩,⟨Z1141,(R (R Z5039 u76 76) u106 106),Z1141,Z1141⟩,⟨(R Z2131 u106 106),Z6008,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z6626,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),Z4290,(R (R Z7268 u46 46) u82 82),(R u65 Z434 65)⟩,⟨Z1341,Z5328,Z1341,Z1341⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6135,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3253 127),(R Z6763 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R Z4600 u102 102),(R Z7484 u46 46),Z671⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R (R Z5552 u102 102) u106 106),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32)⟩,⟨(R u49 Z2707 49),Z6262,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R Z6881 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R (R Z7041 u28 28) u82 82),(R u65 Z70 65)⟩,⟨(R Z965 u84 84),(R Z4888 u106 106),(R Z7755 u46 46),(R Z965 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5832 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),(R Z6512 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z281,Z4044,(R Z7187 u82 82),Z281⟩,⟨(R u88 Z1218 88),Z5087,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2223 108),(R Z6035 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),(R Z6698 u46 46),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z475,Z4352,Z7299,Z475⟩,⟨Z1390,(R Z5373 u102 102),Z1390,Z1390⟩,⟨(R u113 Z2530 113),Z6168,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z6785,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4652 u106 106),Z7604,(R Z718 u94 94)⟩,⟨Z1729,Z5585,Z1729,Z1729⟩,⟨Z2767,(R Z6302 u28 28),Z2767,Z2767⟩,⟨Z3561,(R (R Z6906 u82 82) u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,Z7067,(R u65 Z128 65)⟩,⟨Z1048,(R Z4942 u76 76),(R (R Z7812 u46 46) u116 116),Z1048⟩,⟨(R u104 Z2009 104),(R Z5871 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2986,(R Z6554 u46 46),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4108 u76 76) u112 112),(R (R Z7223 u46 46) u82 82),(R u79 Z334 79)⟩,⟨Z1260,Z5128,Z1260,Z1260⟩,⟨(R Z2319 u46 46),Z6064,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3195,Z6721,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z513 15),(R Z4444 u106 106),(R Z7351 u94 94),(R u15 Z513 15)⟩,⟨Z1490,(R Z5404 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2547 49),(R Z6199 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R (R Z6826 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4706,(R Z7644 u28 28),(R (R u15 Z741 15) u31 31)⟩,⟨Z1786,(R Z5679 u102 102),Z1786,Z1786⟩,⟨(R Z2800 u102 102),Z6346,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3617,(R Z6929 u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z6982 u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),Z4767,(R Z7687 u28 28),(R u15 Z762 15)⟩,⟨Z1822,(R Z5783 u112 112),Z1822,Z1822⟩,⟨(R u127 Z2852 127),Z6443,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,Z7129,(R u1 Z200 1)⟩,⟨Z1093,(R Z5020 u76 76),Z1093,Z1093⟩,⟨Z2090,(R Z5988 u94 94),Z2090,Z2090⟩,⟨(R u63 Z3024 63),Z6596,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4258,(R Z7248 u82 82),(R u88 Z393 88)⟩,⟨Z1305,(R Z5175 u106 106),Z1305,Z1305⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6104 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3235 63),Z6747,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4556 u102 102),(R Z7432 u28 28),(R u15 Z622 15)⟩,⟨(R u32 Z1513 32),(R Z5505 u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2653,Z6234,Z2653,Z2653⟩,⟨Z3437,Z6857,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7014,(R u1 Z39 1)⟩,⟨(R u20 Z875 20),(R Z4834 u112 112),(R (R Z7730 u94 94) u116 116),(R u20 Z875 20)⟩,⟨Z1879,(R (R Z5807 u102 102) u112 112),Z1879,Z1879⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6484 u28 28) u116 116),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z247,Z3992,(R Z7170 u116 116),Z247⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5047 u76 76) u112 112),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2144,(R Z6018 u116 116),Z2144,Z2144⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6660 u46 46),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4300 u112 112),(R (R Z7279 u46 46) u82 82),(R u65 Z446 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5336 u112 112),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2509 49),Z6140,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z6769,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z685,(R (R Z4608 u102 102) u112 112),(R Z7568 u28 28),Z685⟩,⟨(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R Z5558 u102 102),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32)⟩,⟨(R u113 Z2732 113),(R Z6278 u46 46),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3522,Z6885,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R Z7045 u82 82),(R u1 Z91 1)⟩,⟨(R u20 Z973 20),(R Z4899 u112 112),(R Z7765 u46 46),(R u20 Z973 20)⟩,⟨Z1930,(R (R Z5843 u106 106) u112 112),Z1930,Z1930⟩,⟨(R u113 Z2953 113),(R (R Z6523 u94 94) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z294,(R Z4060 u76 76),(R Z7193 u82 82),Z294⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5095 u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2241,Z6042,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6704 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z483,Z4364,Z7322,Z483⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5384 u102 102),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6176 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6807 u94 94),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4664 u106 106),(R Z7620 u116 116),(R Z722 u94 94)⟩,⟨Z1736,(R Z5613 u112 112),Z1736,Z1736⟩,⟨Z2775,Z6312,Z2775,Z2775⟩,⟨Z3589,(R Z6911 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z7098,Z141⟩,⟨Z1057,(R (R Z4962 u76 76) u112 112),(R Z7816 u116 116),Z1057⟩,⟨Z2029,(R Z5943 u116 116),Z2029,Z2029⟩,⟨Z2990,(R Z6559 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z343 79),Z4132,(R (R (R Z7227 u28 28) u82 82) u94 94),(R u79 Z343 79)⟩,⟨Z1267,Z5135,Z1267,Z1267⟩,⟨Z2328,Z6071,Z2328,Z2328⟩,⟨(R Z3203 u46 46),(R Z6727 u46 46),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4454 u112 112),Z7360,(R u15 Z531 15)⟩,⟨(R Z1494 u94 94),(R Z5414 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2551 49),(R Z6204 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,(R Z6830 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),(R Z4716 u112 112),(R Z7650 u28 28),(R u79 Z745 79)⟩,⟨Z1791,(R Z5692 u106 106),Z1791,Z1791⟩,⟨(R Z2804 u102 102),(R Z6408 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3632,(R Z6935 u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,(R (R Z6989 u94 94) u116 116),(R u65 Z26 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4790 u102 102),(R (R Z7694 u94 94) u116 116),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u108 Z1846 108),(R Z5790 u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2870,(R (R Z6450 u28 28) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z211 1),Z3876,(R Z7142 u116 116),(R u1 Z211 1)⟩,⟨(R Z1100 u24 24),(R (R (R Z5025 u76 76) u102 102) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2104,Z5994,Z2104,Z2104⟩,⟨(R u127 Z3049 127),(R Z6615 u46 46),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4267,(R (R Z7254 u82 82) u116 116),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1317,(R Z5183 u112 112),Z1317,Z1317⟩,⟨Z2401,Z6112,Z2401,Z2401⟩,⟨(R u63 Z3242 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4572,Z7444,(R u79 Z647 79)⟩,⟨Z1518,(R Z5525 u106 106),Z1518,Z1518⟩,⟨(R u20 Z2657 20),(R Z6248 u28 28),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3460,Z6862,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R (R Z7031 u46 46) u116 116),(R u1 Z43 1)⟩,⟨(R u20 Z926 20),(R Z4864 u112 112),(R Z7738 u116 116),(R u20 Z926 20)⟩,⟨Z1893,(R (R Z5812 u102 102) u112 112),Z1893,Z1893⟩,⟨(R u49 Z2920 49),(R Z6492 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z263,Z4012,(R Z7175 u82 82),Z263⟩,⟨(R u88 Z1161 88),(R (R Z5053 u76 76) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2158 u44 44) u46 46),Z6024,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3101,Z6666,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),Z4310,(R (R (R Z7287 u46 46) u82 82) u116 116),(R u65 Z452 65)⟩,⟨Z1375,Z5346,Z1375,Z1375⟩,⟨(R u49 Z2515 49),(R Z6156 u46 46),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z6775 u46 46),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4624 u106 106),(R (R Z7584 u46 46) u94 94),(R Z695 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5566 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6284 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,Z6893,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,(R Z7051 u82 82),(R u1 Z103 1)⟩,⟨(R (R (R u20 Z991 20) u24 24) u28 28),(R Z4911 u76 76),(R Z7773 u116 116),(R (R (R u20 Z991 20) u24 24) u28 28)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5851 u106 106),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2961,(R Z6528 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R Z298 u102 102),(R Z4076 u76 76),(R Z7200 u82 82),(R Z298 u102 102)⟩,⟨Z1235,Z5105,Z1235,Z1235⟩,⟨(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112),(R Z6054 u28 28),(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112),(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112)⟩,⟨(R u127 Z3162 127),Z6710,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z502,Z4400,Z7330,Z502⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5388 u102 102),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2538 113),(R (R Z6187 u28 28) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6814 u46 46),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4678 u112 112),(R (R Z7633 u28 28) u94 94),(R u15 Z728 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5643 u112 112),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2779,Z6319,Z2779,Z2779⟩,⟨Z3601,(R Z6916 u82 82),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3832,(R (R Z7107 u28 28) u94 94),(R u20 Z155 20)⟩,⟨Z1070,(R (R Z4972 u76 76) u106 106),(R Z7839 u46 46),Z1070⟩,⟨(R u104 Z2075 104),Z5960,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2998,Z6566,Z2998,Z2998⟩⟩,⟨⟨Z353,Z4142,(R (R Z7232 u28 28) u82 82),Z353⟩,⟨Z1282,(R Z5150 u106 106),Z1282,Z1282⟩,⟨Z2338,(R Z6086 u46 46),Z2338,Z2338⟩,⟨Z3214,(R Z6731 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z556 79),Z4476,(R Z7374 u116 116),(R u79 Z556 79)⟩,⟨Z1499,Z5430,Z1499,Z1499⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6218 u46 46) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3392,(R (R Z6836 u94 94) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z749 79),Z4732,(R (R Z7663 u28 28) u46 46),(R u79 Z749 79)⟩,⟨Z1801,(R Z5703 u112 112),Z1801,Z1801⟩,⟨(R u63 Z2814 63),Z6414,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R Z6943 u116 116),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37354 ok37354)
