import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36128 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 828743699860488212) (lf 90117)) (node (lf 1826967) (lf 109960826650640) (lf 1826967) (lf 1826967)) (node (lf 178127595151426) (lf 819754091852234792) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846250155) (lf 122604942458892) (lf 16846250155) (lf 16846250155))) (node (node (lf 109960827576454) (lf 3309941) (lf 91267250454566) (lf 109960827576454)) (node (lf 15772115115) (lf 900822189719633936) (lf 15772115115) (lf 15772115115)) (node (lf 61028197556239) (lf 918836590242381870) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712130775) (lf 122607895085112) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 7516741656) (lf 1044936275599589432) (lf 10035172900632860393480)) (node (lf 7852204085) (lf 927837185984806936) (lf 7852204085) (lf 7852204085)) (node (lf 12765561280206010400794) (lf 963880283634581558) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1056887) (lf 5460866824533992112136) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252200188107194376) (lf 1116992774085738550) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136351858475188) (lf 109961632088092) (lf 136351858475188) (lf 136351858475188)) (node (lf 8929278100447367282850) (lf 13691846768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 1062924286635638792) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3293523) (lf 891794097865015316) (lf 1335435)) (node (lf 12953329821) (lf 7895909104260166680592) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 864793387331960872) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676941) (lf 1004423673115541524) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624369291) (lf 3383707) (lf 828755797709619242) (lf 13624369291)) (node (lf 11745452199) (lf 1117002668415320080) (lf 11745452199) (lf 11745452199)) (node (lf 63228026216531) (lf 7084369478396991160372) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445145505848) (lf 127556167467068) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013707411) (lf 1116982328255512604) (lf 108856349327420) (lf 12013707411)) (node (lf 65424767508519) (lf 927841584031383576) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 864793390553235514) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 747672308961034248) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 105564055928896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 918833290499489820) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274567) (lf 963883583645859918) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 765688906493804556) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 801731997163995174) (lf 9463472261)) (node (lf 56628003282983) (lf 1134986279256391696) (lf 56628003282983) (lf 56628003282983)) (node (lf 50033081278475) (lf 113263120072744) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211049) (lf 1004411579695415334) (lf 7584211049) (lf 7584211049))) (node (node (lf 112710479093899) (lf 783715955024183312) (lf 828760195756130354) (lf 112710479093899)) (node (lf 63225878470707) (lf 9298140877041540218896) (lf 63225878470707) (lf 63225878470707)) (node (lf 14765670548) (lf 112163609280564) (lf 14765670548) (lf 14765670548)) (node (lf 8255266875) (lf 129757338239044) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182836931262867980292) (lf 138549404860456) (lf 129749620555836) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 1116998268757737496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053652125) (lf 9298140900131284402234) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249050873) (lf 8560090965708674318344) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230805) (lf 117661435977814) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810909) (lf 900825489059872796) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642341) (lf 9298276019115222040654) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506479) (lf 76971720015884) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 909818389160493094) (lf 13355901063)) (node (lf 57727112241161) (lf 7896017190651223769104) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 1135020364117164072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1126035163082014898) (lf 1044940128319766570) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3154239495) (lf 95668450738200) (lf 1044932977064869938) (lf 3154239495)) (node (lf 8929061900174174208146) (lf 95660598951960) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116164759) (lf 9298122882434240004148) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366077) (lf 122609103437898) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 837768497676632116) (lf 129749620555844) (lf 5838921751)) (node (lf 35737953542185) (lf 113257214492696) (lf 35737953542185) (lf 35737953542185)) (node (lf 13060808272824844976194) (lf 1135019269169315904) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3293449) (lf 1062924286098374664) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 1135024766928781398) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 112160655933468) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449976939) (lf 891817738707189768) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 747678907909849108) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 81368424349716) (lf 155659)) (node (lf 1318945) (lf 981863889643962384) (lf 1318945) (lf 1318945)) (node (lf 1459221259480481796) (lf 112162266054696) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 860278798225293332) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1812045835) (lf 3424633) (lf 8707908129171172032550) (lf 1812045835)) (node (lf 1941675) (lf 900825488254566416) (lf 1941675) (lf 1941675)) (node (lf 131405532684431) (lf 112163609231406) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781975) (lf 1044940129259290680) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 138549404860440) (lf 8560181064089500958776) (lf 10805715085)) (node (lf 64325524299797) (lf 819754091852234776) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 963882482657837110) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 630578719186059272) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 109964250529850) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 981870486713860124) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 981897981886939214) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 666609718449569804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 81371645804564) (lf 7158066364012550996100)) (node (lf 1400995) (lf 783705503087001616) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 102262098051112) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211023) (lf 105013293514772) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944059559947) (lf 3506559) (lf 1044928579018129450) (lf 15944059559947)) (node (lf 16040452239) (lf 981896878617214992) (lf 16040452239) (lf 16040452239)) (node (lf 12470512453668770955282) (lf 9150404814656219037748) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 140754200477928) (lf 108864469516356) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12013756563) (lf 100066497314856) (lf 120952453627964) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 864793387331960856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 927851486883987514) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 8560036922513145774088) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537319477261) (lf 1135012670153392192) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126004372998078618) (lf 9297969746852769595420) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577798375) (lf 117661435297878) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 801717703512834060) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3514795) (lf 8117369124431514189862) (lf 1105927)) (node (lf 100617059360903) (lf 918829991159250960) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206509478091) (lf 136352864600104) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990771) (lf 122606687289382) (lf 1990771) (lf 1990771))) (node (node (lf 112709673787525) (lf 864780748316999696) (lf 990889780730888242) (lf 112709673787525)) (node (lf 11289920815357093109778) (lf 85764591550488) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1761367) (lf 109963243290676) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 1004418178912763974) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626117) (lf 864786796906020910) (lf 120954064437308) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 117661166649368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 112163609378880) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 828737102790721544) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 136353133650040) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658900736126696718364) (lf 864776897878818844) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 108807751488355205487820840) (lf 9298276023513268551766) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277107) (lf 76973599064076) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541666164743) (lf 3342701) (lf 1044926379994873894) (lf 22541666164743)) (node (lf 10920940896786378440712) (lf 9297969740255699828752) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 130306960629901) (lf 1135024762163740712) (lf 130306960629901) (lf 130306960629901)) (node (lf 13724936103172250681396) (lf 122607492431922) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13892722831) (lf 107214597963800) (lf 1062947376379822130) (lf 13892722831)) (node (lf 31339638579221) (lf 105557411561496) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 1135006070466281524) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419772) (lf 122609640308818) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642887) (lf 112163273736244) (lf 129750157590596) (lf 14429642887)) (node (lf 66524279119913) (lf 1135024762163740696) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 9298086860234290741312) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 1044909887320522760) (lf 3244301) (lf 3244301))) (node (node (lf 10551816850932691550222) (lf 136350381572208) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 11806492703664705568800) (lf 927827292662120476) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960523) (lf 1004423672310235144) (lf 7449960523) (lf 7449960523)) (node (lf 3350935) (lf 6789167512429386874900) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1044916484390223892) (lf 1204357)) (node (lf 270365) (lf 702640709391581200) (lf 270365) (lf 270365)) (node (lf 12027736546106338197510) (lf 837769590141796392) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441600868458) (lf 122605479100436) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5033517067) (lf 3187075) (lf 801734199945347114) (lf 5033517067)) (node (lf 1433647) (lf 8043645186436697161744) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 963882482120966190) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2039929) (lf 12818350140) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 1062950674377670712) (lf 3422724115)) (node (lf 12349513906) (lf 927840484519739416) (lf 12349513906) (lf 12349513906)) (node (lf 121510733373595) (lf 963870383332311094) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 6567707497755597504520) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 981886984287633466) (lf 10537361547) (lf 10537361547)) (node (lf 32439015923739) (lf 900815593455075356) (lf 32439015923739) (lf 32439015923739)) (node (lf 893029) (lf 981902379933450326) (lf 893029) (lf 893029)) (node (lf 3359007) (lf 747674507984289804) (lf 3359007) (lf 3359007)))) (node (node (node (lf 73733) (lf 3391835) (lf 6567806593440074252326) (lf 73733)) (node (lf 160532187643908) (lf 864770297587630096) (lf 160532187643908) (lf 160532187643908)) (node (lf 15570903238) (lf 112163071459368) (lf 15570903238) (lf 15570903238)) (node (lf 7449731119) (lf 860285396503117862) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206973497100812292) (lf 10939293736) (lf 1044928579018194986) (lf 1206973497100812292)) (node (lf 1581231) (lf 7896134284241535614992) (lf 1581231) (lf 1581231)) (node (lf 16309248211) (lf 918836590645035060) (lf 16309248211) (lf 16309248211)) (node (lf 1153058410315186360) (lf 115461539381316) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1220629) (lf 13423370280) (lf 108857557303356) (lf 1220629)) (node (lf 101717107957927) (lf 102262098051096) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 927853685907243066) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 765686707470549000) (lf 1056893) (lf 1056893))) (node (node (lf 51131384569869) (lf 117661167542358) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 819740901605031964) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 1135026966556016730) (lf 16040911015) (lf 16040911015)) (node (lf 3506473) (lf 828739301813977100) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 828753595465138214) (lf 4765048839)) (node (lf 1035927981531652258) (lf 783705507516235792) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314800843) (lf 119860458373160) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 122606687518758) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 963859940119330832) (lf 97862441009202) (lf 10537246853)) (node (lf 102816485367955) (lf 864776894657298456) (lf 102816485367955) (lf 102816485367955)) (node (lf 65426915254343) (lf 963882482523619380) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846250203) (lf 1062972120894373958) (lf 16846250203) (lf 16846250203))) (node (node (lf 810733704834072708) (lf 927837191689322542) (lf 108857557303364) (lf 810733704834072708)) (node (lf 31339772813337) (lf 138551887888408) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585337443753328672) (lf 109964048597056) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3252619) (lf 8707691939896383438856) (lf 3252619) (lf 3252619))) (node (node (lf 990879889489084564) (lf 113260637323342) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516151) (lf 927851484870721564) (lf 516151) (lf 516151)) (node (lf 136904835899593) (lf 127558314950719) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 76971720081420) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061028098481635332) (lf 3441009) (lf 945847186716393510) (lf 9740061028098481635332)) (node (lf 1342104577880973322) (lf 918834389205827600) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1062970472097464460) (lf 138546787516456) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 1004423675128807474) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 13423370264) (lf 1044936275599523896) (lf 13892706439)) (node (lf 64325524299827) (lf 117653515862040) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401625) (lf 900825490804703286) (lf 5973401625) (lf 5973401625)) (node (lf 139105067180253) (lf 12818743384) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 48932092846103) (lf 1116999922052169780) (lf 127551134302296) (lf 48932092846103)) (node (lf 66524816023577) (lf 136347495825432) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 981890279399964736) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 909801897425715208) (lf 3440913) (lf 3440913))) (node (node (lf 1564833) (lf 1135043458626453624) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 1116978477548830748) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 1004384090159480844) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 8560054943508725055508) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 909808493555908628) (lf 1204359)) (node (lf 4362346513) (lf 7084252365015470014480) (lf 4362346513) (lf 4362346513)) (node (lf 113812943986823) (lf 927841584031383592) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980484331) (lf 1004413777510744084) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624254603) (lf 3416479) (lf 7453313361573549899818) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 112163608985616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583948817) (lf 963865985285799982) (lf 7583948817) (lf 7583948817)) (node (lf 66527500640313) (lf 122609640030268) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570256915) (lf 963859940924637212) (lf 990893080876646456) (lf 5570256915)) (node (lf 12349513876) (lf 837769590141796376) (lf 12349513876) (lf 12349513876)) (node (lf 9224371956933029675210) (lf 900825491073138746) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 8559955857719852957704) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 927847087293972544) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 6715425576528734748700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906709733) (lf 119860190117978) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 8117315066942334484492) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 7453250308979743342630) (lf 4630618117)) (node (lf 160535408967684) (lf 963849490866176016) (lf 160535408967684) (lf 160535408967684)) (node (lf 127556839325832) (lf 105560632983592) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040911023) (lf 105014501015590) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 89619861536784) (lf 8560199070791429079082) (lf 86321394720907)) (node (lf 12886327440) (lf 963849492611383312) (lf 12886327440) (lf 12886327440)) (node (lf 8929206034056095482002) (lf 918839889179967540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615723) (lf 122610311200836) (lf 8389615723) (lf 8389615723))) (node (node (lf 15944596496389) (lf 119857706909736) (lf 1044946171204288572) (lf 15944596496389)) (node (lf 135802102669479) (lf 112163071459352) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 1135019268766662714) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 765686711228645384) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 136352865214584) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 7600896313666168111132) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266164902) (lf 963883577471844430) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 8707691942095406694412) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 8560118003799113007142) (lf 13355786375)) (node (lf 3825541159) (lf 7084360451406527102992) (lf 3825541159) (lf 3825541159)) (node (lf 8634058124478226456770) (lf 963883575726948392) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 122606955561002) (lf 16577880243) (lf 16577880243))) (node (node (lf 7526974222789667537028) (lf 1134996725959720976) (lf 891810590539431986) (lf 7526974222789667537028)) (node (lf 133603213631667) (lf 981870486713761816) (lf 133603213631667) (lf 133603213631667)) (node (lf 12617969311018801217558) (lf 7896134304032744914996) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2072701) (lf 1004423676739420234) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 1116988376039227438) (lf 115454627168324) (lf 3691192343)) (node (lf 66524816023607) (lf 13691125784) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 963882483328925760) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 909801896486076424) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 117658683834454) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 1135017067730141212) (lf 1564855) (lf 1564855)) (node (lf 1117020816129425608) (lf 105012487749640) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506487) (lf 909804098328018956) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79174032212100) (lf 3539313) (lf 1062940778772856870) (lf 79174032212100)) (node (lf 12550791339) (lf 819734304535265296) (lf 12550791339) (lf 12550791339)) (node (lf 5302214727) (lf 810743597954924590) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 122607492825138) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973581) (lf 117658683621400) (lf 909828284765208632) (lf 1140973581)) (node (lf 4094107701) (lf 138546786926616) (lf 4094107701) (lf 4094107701)) (node (lf 1794139) (lf 9150449851752004452406) (lf 1794139) (lf 1794139)) (node (lf 140754468946140) (lf 122610311397468) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 84626873552489231146975240) (lf 878307492667850806) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184567) (lf 810733698323644444) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 9298276011418640646208) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 74774576037896) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 810727101253746704) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 109962840096808) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 105012756250636) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 801722102096216084) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 8560117993903508357140) (lf 155653)) (node (lf 1564815) (lf 112159849906192) (lf 1564815) (lf 1564815)) (node (lf 178125514752004) (lf 837768490630152232) (lf 178125514752004) (lf 178125514752004)) (node (lf 15772246187) (lf 1004423672578670604) (lf 15772246187) (lf 15772246187))) (node (node (lf 109960827576452) (lf 3342709) (lf 8560280133385698639910) (lf 109960827576452)) (node (lf 15771984011) (lf 918836588229115920) (lf 15771984011) (lf 15771984011)) (node (lf 131405532717255) (lf 900825490267832366) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130743) (lf 1004411580903374904) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956877) (lf 13087146008) (lf 1062950674377506872) (lf 9731956877)) (node (lf 64325255864341) (lf 95665028186136) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696388745191374874) (lf 981894682144096310) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056879) (lf 6124949611188743929864) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 1269787) (lf 1269787)) (node (lf 136352328261814) (lf 112160655343644) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 136353133691000) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 666609714691473420) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597579) (lf 3342675) (lf 8560199058696801173524) (lf 1597579)) (node (lf 12953329809) (lf 8043483056850111528976) (lf 12953329809) (lf 12953329809)) (node (lf 118211393151111) (lf 109963645501480) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484301) (lf 1044957719029415956) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624500363) (lf 3408255) (lf 93463052255274) (lf 13624500363)) (node (lf 16040452267) (lf 1135017066924834832) (lf 16040452267) (lf 16040452267)) (node (lf 50033618214931) (lf 900819993112264756) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955257345633878072) (lf 127558314950716) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161191059) (lf 1116999920441557020) (lf 111055641018428) (lf 14161191059)) (node (lf 30239992635415) (lf 100063074762776) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 9150449853951027707962) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 747672309497905160) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 107215269527616) (lf 1286173) (lf 1286173)) (node (lf 138001260044443) (lf 8043591149838238384156) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274535) (lf 981897982155374670) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 765688907030675468) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 801731997700866086) (lf 10000343173)) (node (lf 30239724199943) (lf 6641611572038928285712) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 117661166649384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194665) (lf 1004413778718703654) (lf 7584194665) (lf 7584194665))) (node (node (lf 13758472331) (lf 810737552788455440) (lf 97861098766386) (lf 13758472331)) (node (lf 11289668611578937106450) (lf 1116971880479064080) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1720468) (lf 927851486481334324) (lf 1720468) (lf 1720468)) (node (lf 8255135803) (lf 12818743364) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516339626131) (lf 810743601377476654) (lf 7785349180) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 1135012667535654936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763637916) (lf 1116994970223247418) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050817) (lf 8707664918298619166728) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230797) (lf 119860459233370) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658630518499585720348) (lf 918839887569354780) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 62129454227497) (lf 9150566962934502342742) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522863) (lf 990868890009960460) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 945847186716327974) (lf 13356032135)) (node (lf 3825541129) (lf 8043591143241168617488) (lf 3825541129) (lf 3825541129)) (node (lf 130306960629963) (lf 981902372551442472) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727329415221) (lf 122606955954218) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5301985295) (lf 107214061027352) (lf 97864320221234) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 98959536488472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 981883682330198068) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329235005) (lf 1004423677276291154) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159251) (lf 864790095440904244) (lf 7785349188) (lf 12282159251)) (node (lf 35737953542169) (lf 1117005965339246616) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 7896134310629814681664) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 74774575808520) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 119857707090010) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 1117004868243882012) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255283307) (lf 1004411577682149384) (lf 8255283307) (lf 8255283307)) (node (lf 3522875) (lf 8560036929110215540756) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 9518817189505810874372) (lf 3260743) (lf 891794094777925652) (lf 9518817189505810874372)) (node (lf 2214830105) (lf 79172353589264) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 927840484519739432) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 1004393986301149204) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885787659) (lf 3449251) (lf 1044926380800540710) (lf 2885787659)) (node (lf 15906201741) (lf 918839886764048400) (lf 15906201741) (lf 15906201741)) (node (lf 1071978770998051014) (lf 981894681607225390) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 105015709433912) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 89620666974236) (lf 909828285704781880) (lf 10805715081)) (node (lf 7852171285) (lf 864790088797028376) (lf 7852171285) (lf 7852171285)) (node (lf 138003542139091) (lf 112162400763958) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889000144529899582) (lf 630578720528236552) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 6107144219) (lf 112162669617210) (lf 6107144219) (lf 6107144219)) (node (lf 67624059232307) (lf 85769423487004) (lf 67624059232307) (lf 67624059232307)) (node (lf 860261) (lf 113263120351310) (lf 860261) (lf 860261)) (node (lf 3391773) (lf 6272640659568023879692) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3490135) (lf 8707854076080038838292) (lf 1089541)) (node (lf 1466531) (lf 810727101253877776) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 1116994970222805032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 122605479559188) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559941) (lf 3539327) (lf 93466273480746) (lf 15944059559941)) (node (lf 96218744414351) (lf 112159850627088) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 9297978767246163886132) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315186360) (lf 122608834625604) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 102265520603176) (lf 127550328700988) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 109963645501464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369885) (lf 963880283903017018) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 8707610875103090622472) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 13691846819) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372998013082) (lf 7084369465202851627036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638257863) (lf 1117010369023246422) (lf 15638257863) (lf 15638257863)) (node (lf 3375401) (lf 801717704049704972) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 8707664934791293583398) (lf 2617319431)) (node (lf 127005875364007) (lf 7600842263873569800208) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455051) (lf 138551887888424) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679251) (lf 1004423674323501094) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 878307490117713936) (lf 1044932977064640562) (lf 10537279629)) (node (lf 102816619602099) (lf 783712100156669976) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 1117002670831239220) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 122608834773062) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312389) (lf 109962841055278) (lf 1062977062656868412) (lf 10537312389)) (node (lf 1515577) (lf 119860189937688) (lf 1515577) (lf 1515577)) (node (lf 761945) (lf 927851487286640704) (lf 761945) (lf 761945)) (node (lf 3187075) (lf 828737104132898824) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 138552156643452) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 9150449837458353291292) (lf 1564735) (lf 1564735)) (node (lf 13282160193960349040680) (lf 1135026961187209306) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309875) (lf 891789696731480076) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 1062940778772791334) (lf 22541666230281)) (node (lf 1400875) (lf 6863008529720864587792) (lf 1400875) (lf 1400875)) (node (lf 129757137707210) (lf 119854284357672) (lf 129757137707210) (lf 129757137707210)) (node (lf 13724918087124272316468) (lf 1004411580500721714) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222795) (lf 105564055535640) (lf 101159633649720) (lf 11745222795)) (node (lf 64325255864371) (lf 13422100504) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 9298276004821570879540) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658288700) (lf 122610311200856) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 963877534721294388) (lf 111058459754570) (lf 14429905047)) (node (lf 66524279119897) (lf 119854284357656) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 963875880890449984) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 1062924286098440200) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 136352529055856) (lf 1319067) (lf 1319067)) (node (lf 12953526433) (lf 963856089681149980) (lf 12953526433) (lf 12953526433)) (node (lf 7449960491) (lf 1044940126038065160) (lf 7449960491) (lf 7449960491)) (node (lf 3375425) (lf 765693304540315668) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1062930883168141332) (lf 1335429)) (node (lf 2214797329) (lf 6420169578360718196752) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 864791188308672552) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639378441399517284) (lf 105013293121556) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9597722763) (lf 3219847) (lf 828755793951522858) (lf 9597722763)) (node (lf 25841409253391) (lf 864770300809052176) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 112161863893038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077785) (lf 14965833788) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570207763) (lf 864780749122306076) (lf 101162855104568) (lf 5570207763)) (node (lf 101167217918100) (lf 963869282075574296) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003407855819) (lf 1116992771199991862) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 666607515668217864) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 102265521045562) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 918829991964557340) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 117661166862422) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 747674508521160716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 6789167522324991524902) (lf 4630585349)) (node (lf 160535408967720) (lf 109960826781712) (lf 160535408967720) (lf 160535408967720)) (node (lf 13490503816) (lf 927847081589604392) (lf 13490503816) (lf 13490503816)) (node (lf 16040943823) (lf 1004400584578973734) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206980094371930122) (lf 102265520676922) (lf 7453376411968333201450) (lf 1206980094371930122)) (node (lf 1433745) (lf 927820695592353808) (lf 1433745) (lf 1433745)) (node (lf 14698569875) (lf 837768494254080052) (lf 14698569875) (lf 14698569875)) (node (lf 140754200363192) (lf 122609640030276) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 15944596496403) (lf 13691543592) (lf 1044943972181000252) (lf 15944596496403)) (node (lf 101717107957911) (lf 1116994970222805016) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 963882482926272570) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 765686708007419912) (lf 8658067521) (lf 8658067521))) (node (node (lf 85835946946058649289785356) (lf 119860190797914) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 7084387479601361141788) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 136353133035632) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 7305739392490930634764) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 7305739406784581795878) (lf 9597689991)) (node (lf 1035923583015338118) (lf 9150368766067990708240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439435) (lf 13691125800) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 828755794152849450) (lf 7718199347) (lf 7718199347))) (node (node (lf 112710479093893) (lf 981874338628845584) (lf 1044932977064706098) (lf 112710479093893)) (node (lf 133603213615283) (lf 109961631989784) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106488855) (lf 112162266546228) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846250171) (lf 122608835002438) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 963865988708352046) (lf 108859436351556) (lf 1237015)) (node (lf 66524279136309) (lf 113263388508184) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 1117002671636545600) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 828737106011947016) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084556) (lf 1117005970372755534) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516143) (lf 963880281889751068) (lf 516143) (lf 516143)) (node (lf 1117020816129425608) (lf 1004393985495842824) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408183) (lf 1044912086343778316) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740061028098951421956) (lf 3457393) (lf 91265371242534) (lf 9740061028098951421956)) (node (lf 1342130966965370923) (lf 7600878292670588829712) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1062970472097464460) (lf 1135043453861691432) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121147479) (lf 1044940128856637490) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 13691543576) (lf 1062950674377441336) (lf 13892968591)) (node (lf 3557187605) (lf 119852807553048) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882073) (lf 918839889314185270) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224653533) (lf 14966227032) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 48929945329673) (lf 1135006073083625524) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279021593) (lf 138546787516440) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 9298140903429819285568) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 909801899304763400) (lf 3457297) (lf 3457297))) (node (node (lf 1826977) (lf 702640708586242064) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 1134992876326748188) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 1004393985764278284) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 765693308298412052) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335431) (lf 3162451) (lf 1044916484390289428) (lf 1335431)) (node (lf 270353) (lf 900805697044971536) (lf 270353) (lf 270353)) (node (lf 127008023060679) (lf 100063074762792) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726093) (lf 1004418175557320724) (lf 15906726093) (lf 15906726093))) (node (node (lf 11476787339) (lf 3506557) (lf 828755795830571050) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 927851484065415184) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 925713) (lf 1116988373153480750) (lf 925713) (lf 925713)) (node (lf 113643749955258445950943320) (lf 12818513980) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 8707908139066776682552) (lf 5570453523)) (node (lf 1499191) (lf 864791188308672536) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 918839889582620730) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 666607519426314248) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 927848738507571264) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 6862999529118679597084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15839592677) (lf 1135026966287581274) (lf 15839592677) (lf 15839592677)) (node (lf 3178789) (lf 8560036924712169029644) (lf 3178789) (lf 3178789)))) (node (node (node (lf 172037) (lf 3244381) (lf 8117333095634495160358) (lf 172037)) (node (lf 1368103) (lf 981863889644093456) (lf 1368103) (lf 1368103)) (node (lf 15570903176) (lf 1116998268757737512) (lf 15570903176) (lf 15570903176)) (node (lf 16040714415) (lf 122606687060006) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940491) (lf 107212047581200) (lf 909820591002435626) (lf 9731940491)) (node (lf 1466419) (lf 9150548910053085855760) (lf 1466419) (lf 1466419)) (node (lf 14832787605) (lf 864790092018352180) (lf 14832787605) (lf 14832787605)) (node (lf 8389615707) (lf 127556167467076) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004497941) (lf 10939662376) (lf 111058459639868) (lf 29139004497941)) (node (lf 135802102669463) (lf 927847081589604376) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353229) (lf 9298086856935755857978) (lf 16980353229) (lf 16980353229)) (node (lf 1056881) (lf 801715504489578504) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663780156267462668) (lf 138551888207996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738221977629) (lf 837755300114546716) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908841) (lf 9150548944137946316878) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 828739305035202572) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3260777) (lf 8707691956389057855526) (lf 11208351879)) (node (lf 2751782921) (lf 900818891184701456) (lf 2751782921) (lf 2751782921)) (node (lf 8043708269824413548682) (lf 981897974504865832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 1004411579963850794) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 89620666875928) (lf 909824989048946738) (lf 1171471)) (node (lf 6863008549520194945170) (lf 85769423388696) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713788950) (lf 927840486801653812) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68727732019293) (lf 1044946177043005514) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5838675991) (lf 1116999921649516590) (lf 1062964968028782660) (lf 5838675991)) (node (lf 31339772715033) (lf 136353133035544) (lf 31339772715033) (lf 31339772715033)) (node (lf 942183) (lf 981896881838440512) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 74772696760328) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 117660831318102) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 927853683893977116) (lf 1564847) (lf 1564847)) (node (lf 136355080093896) (lf 122604673794056) (lf 136355080093896) (lf 136355080093896)) (node (lf 3522871) (lf 6789149498030877360148) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900799099506311300) (lf 3424627) (lf 91267250290726) (lf 900799099506311300)) (node (lf 11745452171) (lf 9150404794865009737744) (lf 11745452171) (lf 11745452171)) (node (lf 5302214671) (lf 900819992709611566) (lf 5302214671) (lf 5302214671)) (node (lf 7986667575) (lf 105015708975160) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973577) (lf 117660831105048) (lf 945857082321043512) (lf 1140973577)) (node (lf 33538930286613) (lf 864786790262095896) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278219) (lf 9298023804341949300790) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606910172) (lf 1062977070374420584) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 84628054252200188107210772) (lf 112162401181750) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136902151184565) (lf 819740897712603164) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990851) (lf 113263389507662) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 8560280116893024223240) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 819734300642705424) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 112161863352360) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 122604942295052) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 8560090972305744085012) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 8707691946493453205524) (lf 548869)) (node (lf 1826959) (lf 927820693310210064) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 864790088797028392) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 1044957718492545036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3252619) (lf 8707854085975643488294) (lf 1138699)) (node (lf 8633913991695749628042) (lf 837748703044780048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 918839888777314350) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 909832140437930040) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956873) (lf 136350381572120) (lf 101162854940728) (lf 9731956873)) (node (lf 4094074901) (lf 1116988373152940056) (lf 4094074901) (lf 4094074901)) (node (lf 12765696388745191309338) (lf 109963377508406) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007735) (lf 6789032397843495747592) (lf 1007735) (lf 1007735))) (node (node (lf 1946378259) (lf 1135007172595253302) (lf 1946378259) (lf 1946378259)) (node (lf 136352328261812) (lf 927827290380107804) (lf 136352328261812) (lf 136352328261812)) (node (lf 7315726437) (lf 138552156946556) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 666609715228344332) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3359063) (lf 909808496374530068) (lf 1335443)) (node (lf 105563922071696) (lf 702640714223419408) (lf 105563922071696) (lf 105563922071696)) (node (lf 8486466157489772093634) (lf 112162668757032) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135037413930598604) (lf 1062972117538930708) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 909820588183748650) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 927853683088670736) (lf 11745419407) (lf 11745419407)) (node (lf 63228026183699) (lf 918834391621746740) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905775456441) (lf 129757338239036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 115454224400444) (lf 12013723795)) (node (lf 65424633258023) (lf 1116992771199516696) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369947) (lf 9298023806540972556346) (lf 8389369947) (lf 8389369947)) (node (lf 1958111) (lf 747672310840082440) (lf 1958111) (lf 1958111))) (node (node (lf 33537051025429) (lf 1116998271643877440) (lf 33537051025429) (lf 33537051025429)) (node (lf 855786745484361882) (lf 810733702350274588) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6912794663) (lf 113263388786766) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 7453250294686092181516) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 7453286337776762372134) (lf 10000375941)) (node (lf 56628540203047) (lf 6715398548333900709904) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519691862294538) (lf 119860189937704) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8657969261) (lf 945860936248999974) (lf 8657969261) (lf 8657969261))) (node (node (lf 86321394720901) (lf 819744752043212816) (lf 909824986230259762) (lf 86321394720901)) (node (lf 11289920815357227335731) (lf 1134986279256981520) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14765670548) (lf 963880283500363828) (lf 14765670548) (lf 14765670548)) (node (lf 16980599027) (lf 14966227012) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312403) (lf 819750800632234030) (lf 1044956066809086012) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 13691846680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 1135009369001164858) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 801715508247674888) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 13691543664) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658900736126696767540) (lf 7600923335263932383260) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 66528037642281) (lf 1117010363386036310) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 1044912086343712780) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 91265371176998) (lf 7305658333200028598407)) (node (lf 7046897705) (lf 810727105280507920) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 117655261069352) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867061) (lf 122607492366386) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956875) (lf 98966985670680) (lf 990889782341763122) (lf 9731956875)) (node (lf 1482805) (lf 100059182333976) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 9150566944242804670516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68726792364093) (lf 1044957723190165586) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642899) (lf 109964250480692) (lf 1062977062656868420) (lf 14429642899)) (node (lf 66524816023605) (lf 1135020364117164056) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 927847083871420480) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 945830694041976840) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 1117012567442522202) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 1135019266753396764) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 909832137216704520) (lf 7315742795) (lf 7315742795)) (node (lf 3277117) (lf 8707610881700160389140) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 909808493555843092) (lf 1106053)) (node (lf 2214830097) (lf 1116971880478343184) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 98963563118632) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 1004396185324437524) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3506553) (lf 801734196187250730) (lf 5033271307)) (node (lf 1941645) (lf 7600923328666862616592) (lf 1941645) (lf 1941645)) (node (lf 999912930287337614) (lf 109962840637486) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577650871) (lf 122607895478328) (lf 16577650871) (lf 16577650871))) (node (node (lf 720655664502898824) (lf 783715955829489692) (lf 945857082723811384) (lf 720655664502898824)) (node (lf 93091568025198314593337364) (lf 109963242799128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 1117004869988712502) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 8117197971152999383048) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 6107389979) (lf 6107389979)) (node (lf 33539064422427) (lf 1116978477548240924) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852630117) (lf 1117005970708299854) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 6567788564747913576460) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3211609) (lf 1044916485195890708) (lf 872488965)) (node (lf 3557105669) (lf 819734300642836496) (lf 3557105669) (lf 3557105669)) (node (lf 8486466157489704943750) (lf 1135009369000722472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960495) (lf 860280998456541222) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887580933094851559428) (lf 89619861889040) (lf 909820588183814186) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 1117004867438575632) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 7084387492795500675124) (lf 16309215443) (lf 16309215443)) (node (lf 140754200477880) (lf 111063492804676) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161436819) (lf 105564055535656) (lf 129749620391996) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 112162668757016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287716380) (lf 109963645943866) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067577) (lf 747672312719130632) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 113263120769102) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 900819991501651996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257831) (lf 1135024767532761174) (lf 15638257831) (lf 15638257831)) (node (lf 3424553) (lf 801717707270930444) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 801732000922091558) (lf 4764803079)) (node (lf 127005338427527) (lf 7895990169053459496976) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410282221707) (lf 113263388508200) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679219) (lf 1044957720237375526) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479126669) (lf 112161125957648) (lf 1062947375842558002) (lf 112710479126669)) (node (lf 100617462112403) (lf 819740897712504856) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426915254355) (lf 1135017069340753972) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846315739) (lf 1004423676470984774) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147990677) (lf 109962840268846) (lf 127551134302268) (lf 12147990677)) (node (lf 35737953558581) (lf 13422690328) (lf 35737953558581) (lf 35737953558581)) (node (lf 1056861) (lf 963880284305670208) (lf 1056861) (lf 1056861)) (node (lf 3219847) (lf 8117396129536604045320) (lf 3219847) (lf 3219847))) (node (node (lf 720662262378037388) (lf 138552156905596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 532543) (lf 9298023790048298139676) (lf 532543) (lf 532543)) (node (lf 13282196222757368004648) (lf 1135043453861691504) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 909804095509397516) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 91267250225190) (lf 9739988966106397196292)) (node (lf 32438747488267) (lf 7084369458605781860368) (lf 32438747488267) (lf 32438747488267)) (node (lf 120960038027404) (lf 1117012562409111592) (lf 120960038027404) (lf 120960038027404)) (node (lf 13724936101522781798452) (lf 105015306551346) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892706443) (lf 105557613084696) (lf 101160975827000) (lf 13892706443)) (node (lf 4094074931) (lf 13690535960) (lf 4094074931) (lf 4094074931)) (node (lf 9076798001593970114710) (lf 7084387493895012302902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 127558314950744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 963870385950048390) (lf 98966986162228) (lf 115456506265682) (lf 963870385950048390)) (node (lf 35737953443865) (lf 1117012562409111576) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 9150548936441364922432) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 74774575874056) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 138549404860528) (lf 1319063) (lf 1319063)) (node (lf 17248559289) (lf 9298122869240100470812) (lf 17248559289) (lf 17248559289)) (node (lf 8255266891) (lf 105012488208392) (lf 8255266891) (lf 8255266891)) (node (lf 3408193) (lf 765693305077186580) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 81371645575188) (lf 1597573)) (node (lf 4362346521) (lf 6641530507245635469328) (lf 4362346521) (lf 4362346521)) (node (lf 118211393167559) (lf 109963377033256) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441600868452) (lf 122605479165972) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10403029131) (lf 3375485) (lf 828755794488393770) (lf 10403029131)) (node (lf 61026049810471) (lf 9150449830861283524624) (lf 61026049810471) (lf 61026049810471)) (node (lf 925775) (lf 7896134300734210031662) (lf 925775) (lf 925775)) (node (lf 66528306077753) (lf 122608834625596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570224147) (lf 112161126055964) (lf 8560280143281303289912) (lf 5570224147)) (node (lf 101167217918100) (lf 98963563118616) (lf 101167217918100) (lf 101167217918100)) (node (lf 120410684874907) (lf 1135007169977909302) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 666607516205088776) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 1135009371618508858) (lf 14698127515) (lf 14698127515)) (node (lf 67623924883483) (lf 7600842270470639566876) (lf 67623924883483) (lf 67623924883483)) (node (lf 958565) (lf 1117010368754810966) (lf 958565) (lf 958565)) (node (lf 3440927) (lf 7453232280287582666764) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 765703200144965670) (lf 1409392645)) (node (lf 160535408869380) (lf 112159850037264) (lf 160535408869380) (lf 160535408869380)) (node (lf 127556839325832) (lf 963875879145439272) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943791) (lf 860288695038050342) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206980094170578948) (lf 105564055560256) (lf 7748542331546732412970) (lf 1206980094170578948)) (node (lf 12953444497) (lf 9150512881256066826256) (lf 12953444497) (lf 12953444497)) (node (lf 16309182611) (lf 9297996781644673400884) (lf 16309182611) (lf 16309182611)) (node (lf 2056315) (lf 12818513988) (lf 2056315) (lf 2056315))) (node (node (lf 29138736029715) (lf 113260637044776) (lf 108859436351548) (lf 29138736029715)) (node (lf 135802102669491) (lf 1135009369000722456) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766861) (lf 112162669199418) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034801) (lf 7453250292487068925960) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127537679366701088780) (lf 13423108208) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33539064504349) (lf 900822190524940316) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781927) (lf 138552156323952) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 828739303156154380) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 828753596807315494) (lf 10134560903)) (node (lf 1035927981061849222) (lf 9297942718657935556624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509461643) (lf 136353133035560) (lf 129206509461643) (lf 129206509461643)) (node (lf 111830139851395719213236274) (lf 860288695306485802) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13758472325) (lf 89619862257680) (lf 1062947375842623538) (lf 13758472325)) (node (lf 133602810945683) (lf 112160655245336) (lf 133602810945683) (lf 133602810945683)) (node (lf 47834326425623) (lf 1117004869854494772) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 1004418179181199434) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910035) (lf 981880387217866798) (lf 111056580591684) (lf 1677910035)) (node (lf 35737953558569) (lf 117661435084824) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 1135017070146060352) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 74771354583048) (lf 3285391) (lf 3285391))) (node (node (lf 990878240020267148) (lf 1135020366734786638) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581247) (lf 981894680399265820) (lf 1581247) (lf 1581247)) (node (lf 136355080093924) (lf 860280996443275272) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424567) (lf 1062926485121695756) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 990883183661187110) (lf 110510650499207)) (node (lf 1342130966160039946) (lf 7896026197850478526480) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 129757137707148) (lf 6862999539014284247086) (lf 129757137707148) (lf 129757137707148)) (node (lf 8121147447) (lf 1044957721042681906) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 13691805720) (lf 101162854875192) (lf 7600842263877932630150)) (node (lf 7852171315) (lf 7516520472) (lf 7852171315) (lf 7852171315)) (node (lf 8120901657) (lf 7600923349557583544374) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606910172) (lf 1044957723861254236) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 48932092846101) (lf 837769597188259894) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719541) (lf 1135043453861691416) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990891) (lf 1116998268758130752) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 945830694444744712) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 79167521751056) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 9298275991627431346204) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 860288693293219852) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 6789203541226405904404) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 1062930883168206868) (lf 1597575)) (node (lf 532513) (lf 918820095554453520) (lf 532513) (lf 532513)) (node (lf 118210990497927) (lf 1116992771199516712) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127590605) (lf 105013293285396) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 3539325) (lf 8560118005998136262698) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 963880281084444688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 184725470298128) (lf 1135002771931398190) (lf 184725470298128) (lf 184725470298128)) (node (lf 113643749955258445950812216) (lf 14965997628) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10134659219) (lf 981874339434151964) (lf 1044936276405190712) (lf 10134659219)) (node (lf 31339772796967) (lf 109963377033240) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 7600923351756606799930) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 6272640657369000624136) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 963875884313002048) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 7084360458003596869660) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 136352864600176) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 747674511742386188) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 8560054953404329705510) (lf 4630683653)) (node (lf 30239724216359) (lf 79172353720336) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1135012667535654952) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 105014501081126) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112709673787531) (lf 734172510832263184) (lf 828760191998033970) (lf 112709673787531)) (node (lf 32439284441139) (lf 9298122862643030704144) (lf 32439284441139) (lf 32439284441139)) (node (lf 1802450) (lf 9150449850652492824628) (lf 1802450) (lf 1802450)) (node (lf 8389615675) (lf 127558314950724) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182728842672787832836) (lf 7516741672) (lf 1044950569250865212) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 963875879145439256) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 9298122885732774887482) (lf 14832738461) (lf 14832738461)) (node (lf 8657969217) (lf 801715505026449416) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736230924) (lf 113263389204558) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311925) (lf 9150422815860589019164) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129454243881) (lf 1117005965339525198) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440943) (lf 76970377838604) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 828753598686363686) (lf 13355835527)) (node (lf 7046766631) (lf 918833289694183440) (lf 7046766631) (lf 7046766631)) (node (lf 8634004080183119200394) (lf 113257214492712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 909832139498405930) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 107212852920344) (lf 945853786067976242) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 1116978477548142616) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713690646) (lf 9150512901047276126260) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 70926889558077) (lf 1044957722653294666) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3691175955) (lf 1135002774548742190) (lf 120952453791812) (lf 3691175955)) (node (lf 66524279136297) (lf 138552156323864) (lf 66524279136297) (lf 66524279136297)) (node (lf 843843) (lf 112163071852608) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 990866690986704904) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 1117010366271782998) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 963882480913006620) (lf 1581121) (lf 1581121)) (node (lf 136355080077512) (lf 105012487815176) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359035) (lf 747678906030800916) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900799099506311300) (lf 3178869) (lf 8707773021182350671910) (lf 900799099506311300)) (node (lf 15772016811) (lf 9297978747454954586128) (lf 15772016811) (lf 15772016811)) (node (lf 7449731143) (lf 819750797209681966) (lf 7449731143) (lf 7449731143)) (node (lf 16712130803) (lf 122607895019576) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140957193) (lf 119859854393368) (lf 101160975892536) (lf 1140957193)) (node (lf 64325524332597) (lf 109962840096792) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626206978131) (lf 112163609296950) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105000063196) (lf 127558315049064) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 84628054252196339615170568) (lf 981884785264377910) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565532897460) (lf 837755296490520604) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990819) (lf 117661436018774) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 8707908112678497615880) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 837748699420622864) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 95665028186152) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 1004411577950584844) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 801722105317441556) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 828743703081713684) (lf 90119)) (node (lf 8191210140627507527822) (lf 963849490866044944) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 109963242799144) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 122604942688268) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 3375481) (lf 990883185271996454) (lf 1006739467)) (node (lf 1400973) (lf 9297996761853464100880) (lf 1400973) (lf 1400973)) (node (lf 131405532717199) (lf 9150449847353957941294) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880247) (lf 122607895248952) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940489) (lf 136352529055768) (lf 891813887195267128) (lf 9731940489)) (node (lf 7852236853) (lf 1135002771930857496) (lf 7852236853) (lf 7852236853)) (node (lf 12765696388194831515674) (lf 1135017069474971702) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007727) (lf 630578718649188360) (lf 1007727) (lf 1007727))) (node (node (lf 1946378251) (lf 864793393975787578) (lf 1946378251) (lf 1946378251)) (node (lf 1531963) (lf 963856087935942684) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 963883583377424462) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 8559955859918876213260) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3408215) (lf 990873288056700948) (lf 1597587)) (node (lf 1368227) (lf 9297861653864642740240) (lf 1368227) (lf 1368227)) (node (lf 7896134315035445444742) (lf 927843783054671912) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 81371645599764) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3473791) (lf 990885382684377130) (lf 1155085)) (node (lf 16040452263) (lf 963882480107700240) (lf 16040452263) (lf 16040452263)) (node (lf 12470512451469747699730) (lf 819754095744565300) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303956185273) (lf 14966227004) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 95668450738216) (lf 5906137148) (lf 14161207443)) (node (lf 65424633258007) (lf 1135007169977434136) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869853) (lf 112163609329722) (lf 6241869853) (lf 6241869853)) (node (lf 1958079) (lf 8117315064743311228936) (lf 1958079) (lf 1958079))) (node (node (lf 51129237069845) (lf 1116999922857476160) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126004372998078634) (lf 9150395794262824747036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040927463) (lf 1117005970976735310) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 765688910251900940) (lf 3162407) (lf 3162407)))) (node (node (node (lf 81373256810629) (lf 3490145) (lf 801731999043043366) (lf 81373256810629)) (node (lf 10847144912192706764806) (lf 900815592649768976) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 120410416455883) (lf 13422690344) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323242088) (lf 1004418176765280294) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940485) (lf 837759150552727568) (lf 97862440943666) (lf 9731940485)) (node (lf 11289920813158069854226) (lf 9298275985030361579536) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1802388) (lf 981894682009878580) (lf 1802388) (lf 1802388)) (node (lf 16980599019) (lf 1004413780866187334) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147925139) (lf 837765199141748782) (lf 1062970465587003452) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 113263120072728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 9298276008120105762874) (lf 1827031) (lf 1827031)) (node (lf 141304157634752) (lf 828737102253850632) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 121506840682645) (lf 136353133387896) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658900734477227950108) (lf 8043645193033766928412) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 13282196226605860044900) (lf 1135024762163953750) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227955) (lf 1062926485121630220) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1122313) (lf 3309933) (lf 990883183661121574) (lf 1122313)) (node (lf 7046766601) (lf 9150395787665754980368) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871693) (lf 1117010363385823272) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724936103172250681444) (lf 105015306387506) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956871) (lf 100066497314840) (lf 1044932977870307378) (lf 9731956871)) (node (lf 3825639475) (lf 102258474024984) (lf 3825639475) (lf 3825639475)) (node (lf 999917328870719638) (lf 1116991671688364084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658419804) (lf 1062972121699680338) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 112162266964020) (lf 127551134302276) (lf 12282159239)) (node (lf 31339638497305) (lf 117655261069336) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990885) (lf 9150512907644345892928) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 74772696825864) (lf 3195149) (lf 3195149))) (node (node (lf 516111) (lf 1135026963804553306) (lf 516111) (lf 516111)) (node (lf 11806492703664705601568) (lf 7896134290838605381660) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 122604674023432) (lf 7315742763) (lf 7315742763)) (node (lf 3309885) (lf 747678909788897300) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 81369766526996) (lf 1138821)) (node (lf 4362346525) (lf 1134986279256260624) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 1135006070465789992) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639371844329750628) (lf 1004400583371014164) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 2885804043) (lf 3539321) (lf 7453286339975785627690) (lf 2885804043)) (node (lf 15839084684) (lf 7896071233846752313360) (lf 15839084684) (lf 15839084684)) (node (lf 1071978770998050958) (lf 1135017068938100782) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9150697582724241866934) (lf 4563918908) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 819744752848519196) (lf 1044936275599753272) (lf 1204243)) (node (lf 101716973740181) (lf 112162266054680) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139083) (lf 927841586313281590) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 8559919828922833928200) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 963877535123947578) (lf 10537361555) (lf 10537361555)) (node (lf 67624059232299) (lf 1134992876326158364) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315693637) (lf 1135020369217814606) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 6789149493632830849036) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1062930883705405460) (lf 1409359877)) (node (lf 6778429481) (lf 837748699420753936) (lf 6778429481) (lf 6778429481)) (node (lf 128106595147913) (lf 109964048203816) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 1004396186532397094) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 89620667195420) (lf 93464394498090) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 1135019265948090384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 900822192135553076) (lf 14430134419) (lf 14430134419)) (node (lf 136905708339384) (lf 122609103093828) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7748434236364146507923) (lf 105557613084712) (lf 7785185340) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 927843783054671896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853197) (lf 1135017069743407162) (lf 14832853197) (lf 14832853197)) (node (lf 8658067569) (lf 6789167505832317108232) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569877) (lf 113263121031246) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 918834390011133980) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911047) (lf 119860458553434) (lf 16040911047) (lf 16040911047)) (node (lf 3457321) (lf 828739301277106188) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 828753594928267302) (lf 2617368583)) (node (lf 819750800901554310) (lf 8043564121643404345360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243915) (lf 117661435084840) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255332435) (lf 105014501474342) (lf 8255332435) (lf 8255332435))) (node (node (lf 13758505101) (lf 927831143100301328) (lf 97864319991858) (lf 13758505101)) (node (lf 133602945179827) (lf 837755296490422296) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587159) (lf 927853685504589876) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315707) (lf 1044943978019749958) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147925125) (lf 112161864310830) (lf 129750157590588) (lf 12147925125)) (node (lf 31339772813353) (lf 136352864600088) (lf 31339772813353) (lf 31339772813353)) (node (lf 1056857) (lf 981894682815184960) (lf 1056857) (lf 1056857)) (node (lf 3227907) (lf 8560117987306438590472) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 963883583041880142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 112163609083932) (lf 516155) (lf 516155)) (node (lf 136904835915977) (lf 122610311200831) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424565) (lf 945832893065232396) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061023700435124228) (lf 3408241) (lf 909818389160558630) (lf 9740061023700435124228)) (node (lf 58827831894059) (lf 900819990696345616) (lf 58827831894059) (lf 58827831894059)) (node (lf 129756131049612) (lf 136347495825448) (lf 129756131049612) (lf 129756131049612)) (node (lf 13724936103172250566708) (lf 122607492595762) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11745222791) (lf 107215269134360) (lf 990893079265771576) (lf 11745222791)) (node (lf 33538661834773) (lf 113254932480024) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901719) (lf 918836590779252790) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 129757338239064) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 48929945346069) (lf 1116991674574110772) (lf 1062970465587003480) (lf 48929945346069)) (node (lf 66524816023593) (lf 1135026961187029016) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 9298122889031309770816) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 891787498916200456) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 1135043456478969976) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 981870488190664732) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255266859) (lf 122604674252808) (lf 8255266859) (lf 8255266859)) (node (lf 3440961) (lf 7453250299084138692628) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 891794094777991188) (lf 1138823)) (node (lf 270361) (lf 6862891436130552741904) (lf 270361) (lf 270361)) (node (lf 127007486189767) (lf 112162400288808) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104127639757) (lf 1004411578487455764) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476770955) (lf 3391869) (lf 7305739408983605051434) (lf 11476770955)) (node (lf 61026049810447) (lf 9298023783451228373008) (lf 61026049810447) (lf 61026049810447)) (node (lf 647185) (lf 927837188266770478) (lf 647185) (lf 647185)) (node (lf 66528305946681) (lf 122609103093820) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3422773267) (lf 927831143905607708) (lf 8707854095871248138296) (lf 3422773267)) (node (lf 12148162708) (lf 1116991671687872536) (lf 12148162708) (lf 12148162708)) (node (lf 138003407790235) (lf 9298276005921082507318) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 8117233999950018412552) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 112163072270400) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 783712104586002460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827461) (lf 1135024767264325718) (lf 827461) (lf 827461)) (node (lf 3490079) (lf 747674509863337996) (lf 3490079) (lf 3490079)))) (node (node (node (lf 106501) (lf 3490139) (lf 765703200681836582) (lf 106501)) (node (lf 1315106070263562244) (lf 927820693310341136) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 127556839325832) (lf 981890277923356712) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040911055) (lf 1004403883113906214) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206980094371930116) (lf 13691543619) (lf 909820589123387434) (lf 1206980094371930116)) (node (lf 1581201) (lf 9298086833846011674640) (lf 1581201) (lf 1581201)) (node (lf 133605092909203) (lf 900825490670485556) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615731) (lf 14965997636) (lf 8389615731) (lf 8389615731))) (node (node (lf 29139004465171) (lf 117658683621416) (lf 111056580591676) (lf 29139004465171)) (node (lf 101717107859607) (lf 109964048203800) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733389981) (lf 1117004870257147962) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056889) (lf 8560054936911655288840) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280084) (lf 13422690371) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 918836589034422300) (lf 68723570860085) (lf 68723570860085)) (node (lf 15503777959) (lf 1135043459230433400) (lf 15503777959) (lf 15503777959)) (node (lf 3260715) (lf 8560117989505461846028) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 8117396146029278461990) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 6715425569931664982032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768011) (lf 138552156323880) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880275) (lf 105014769516586) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758603405) (lf 1116982327450206224) (lf 97864320057394) (lf 13758603405)) (node (lf 102816619585683) (lf 927827290380009496) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104419557713788998) (lf 1135019268364009524) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9298289549712696230074) (lf 122609103208522) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910023) (lf 95668451278894) (lf 1044946171204288580) (lf 1677910023)) (node (lf 35737953558553) (lf 119860458373144) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 927853686309896256) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 891787497708158984) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489035404) (lf 981902379597906006) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564859) (lf 109961632677916) (lf 1564859) (lf 1564859)) (node (lf 128108541542600) (lf 860285394489851912) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473719) (lf 76973599129612) (lf 3473719) (lf 3473719)))) (node (node (node (lf 110510650499205) (lf 3506545) (lf 1044926379994939430) (lf 110510650499205)) (node (lf 1342130966965346314) (lf 8043600150440423374864) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1695823) (lf 918833291707449390) (lf 1695823) (lf 1695823)) (node (lf 7986896951) (lf 105015306780722) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187857) (lf 113262784528408) (lf 891813885987291192) (lf 1187857)) (node (lf 64324987412501) (lf 136347495235608) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248486510616) (lf 864791191529979958) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 140754468946156) (lf 1062972122370768988) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 48932092846089) (lf 864791194952532022) (lf 48932092846089) (lf 48932092846089)) (node (lf 136901614297269) (lf 783712100156768284) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925315) (lf 1135012667536048192) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 1044909887320686600) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 783705503086870544) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 864786790262095912) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 122604942229516) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 801722101559345172) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 81371645640724) (lf 1204363)) (node (lf 10805813393) (lf 7600761199080276983824) (lf 10805813393) (lf 10805813393)) (node (lf 127007083520135) (lf 1135007169977434152) (lf 127007083520135) (lf 127007083520135)) (node (lf 16980484325) (lf 122605479329812) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 3359103) (lf 8707691958588081111082) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 109960827371536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 6863008549512073887796) (lf 1728595) (lf 1728595)) (node (lf 113643491687329514818043960) (lf 122610311200828) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10403094675) (lf 89620667564060) (lf 1062950674914705464) (lf 10403094675)) (node (lf 31339772698647) (lf 112162400288792) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 8043645209526441345082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 6789149491433807593480) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 981890282822516800) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 900818891990007836) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986815079) (lf 138551887888496) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 6789167508031340363788) (lf 3227941) (lf 3227941)))) (node (node (node (lf 565253) (lf 3375457) (lf 8707628905994274553894) (lf 565253)) (node (lf 25841275035655) (lf 1116971880478474256) (lf 25841275035655) (lf 25841275035655)) (node (lf 58829979639883) (lf 13691846696) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211053) (lf 122606687125542) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537246859) (lf 89619861667856) (lf 828760192534904882) (lf 10537246859)) (node (lf 32439284424723) (lf 981863891120898064) (lf 32439284424723) (lf 32439284424723)) (node (lf 14765670548) (lf 9298023803242437673012) (lf 14765670548) (lf 14765670548)) (node (lf 8255332411) (lf 129755190755396) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182836929063844724740) (lf 136350381572136) (lf 127550328864828) (lf 10182836929063844724740)) (node (lf 135801968418983) (lf 105560632983576) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353181) (lf 981886980865081402) (lf 16980353181) (lf 16980353181)) (node (lf 1056833) (lf 801715506368626696) (lf 1056833) (lf 1056833))) (node (node (lf 86322065875085) (lf 117661435715670) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 9297996768450533867548) (lf 68723839311901) (lf 68723839311901)) (node (lf 66527500754985) (lf 1135020364117442638) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457327) (lf 945832893065166860) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 91264028999718) (lf 11208417415)) (node (lf 57728185999399) (lf 7600869285471334072336) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058123378647646346) (lf 1117005965339246632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16309182643) (lf 1004423674591936554) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239499) (lf 10939072536) (lf 990889780731117618) (lf 3154239499)) (node (lf 8929043885775664726162) (lf 1134992876326060056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 963869283820683316) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 1062972121162809418) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175943) (lf 819754099167117364) (lf 127550328864836) (lf 3691175943)) (node (lf 66524279136281) (lf 963883575726948376) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 1117004870659801152) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 1044909887320457224) (lf 3227913) (lf 3227913))) (node (node (lf 516129) (lf 1135024764781297750) (lf 516129) (lf 516129)) (node (lf 70922862567481) (lf 981896879422521372) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925227) (lf 122604673859592) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 747678906567671828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109960357789828) (lf 3277173) (lf 1044926379995103270) (lf 109960357789828)) (node (lf 12550758539) (lf 7084387473004291375120) (lf 12550758539) (lf 12550758539)) (node (lf 5302181903) (lf 900822191732899886) (lf 5302181903) (lf 5302181903)) (node (lf 16712130791) (lf 105015709040696) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 10939662360) (lf 990893079265837112) (lf 2214731789)) (node (lf 3825639445) (lf 112161863352344) (lf 3825639445) (lf 3825639445)) (node (lf 12765696388745191374922) (lf 927851486615552054) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 140754468831452) (lf 129757338304620) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 84628054252200188107210760) (lf 100066497790006) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1116998273120780468) (lf 864776894657396764) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1597603) (lf 119860459274330) (lf 1597603) (lf 1597603)) (node (lf 3375385) (lf 1044909888126124040) (lf 3375385) (lf 3375385))) (node (node (lf 1564823) (lf 864770297587499024) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 1116988373152940072) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 1004418175020449804) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 828743699323617300) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p36128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22064008880a53f015c0318436a53b018c2db842c8d8b08ac36586c505c54a6e07780eb00514a662b8801d24154a5e39f8550a303066c8c0526da52e49b45758357182949b61b6926c959b0db41aa8acca52f2cdc678835b185d4a5610783b1252706240db5291833a039410345d98b321762947c1b70f1f1fdc3c75283843a4a0a7f0c6cb074d3e5e7f0906503563e5a78cc8431113222c4444f179e2e3c64574835915c93c661b8835f18253c5e1b9835d06de2c6a786cf5f1e1e06ac78c4f01a51e3c340d781b11e013c3678b81ab1e194a3e7898f07035a3d72946c05724f7010c03c4cf999f249ea945c3ff09854a260c880bf03994a1e2a38689083613aa942cb4107622cca941c73f0aa247fc1f3528187fa180c2c0527f8b5a175293ec571003a09521d4c3d7075133e667c836d06ae307267ccc3b06b633e293dcb2515ee0d545a05279802a007403c5277803201e293ac05704a949ce2da85b10e5149c613c83a6a4df1b2c1d44d379abe2f8c1d88d3687df1d0c1f7526d963a0d5459b4761907a1d82935c7410d8e48c42c085f30ded49a61a3816700fd499e11385ad04a1499606e829e87570f5c1d5526387ae1b2c1d552618326074a92fc72d0cca1baa92ec08b0bce02b48c79256a4b716242e652598c7218d42c05257811609da203c589080d49562f3808b247209dc8c7c8110ec932a68c7925524ae32841b88ca8a4af0d5c1af8cbca4ab463c58b8b0906b22c2a929c7170e1a1ac2928cdaf0a4a36d28cfc3f70be2467c927440580721012927c09104ed200641e8800a49b044c01d830b237e1de409f477b907a1dea925c8030efb1fa43be52498ada15bc36b52478aca159c36b51978b6e465a922c5990b5a1b1a921c71d0e32093415752418e861bea91fc897113221ba91ec73307c91bfe06b80cb017e1bfc02d8028a4770fcc202c58f080948e604591dca3b716348ed52378b22179c04591d5246b09d4919c8110f351dde3268111027e0b1c3e28776a4631b1c3a08728a45f0fec2a48547085948ae35286a70e5120562f880910b2a00dc40a91d1107a1e8a40ac3f70ed62054915522d812209d2915c443093202c23e2c8910f8948a6074810ca44f098c12d9050a44b16542c89168a44704b425c432d87a20cb2910c033080a01b490fc6b30ff547ee1e691faa43b00cc202521b87f60174079842c84a7089c03182a704a54866198919688b7026422d5217832a064422d52158a8e466c014818f040d2a9624d84951549484e1e6873b23fa480c3ddc7eb040722843dd41f183e2080c086521190821e2e44c878aa35b13d48d6520f8cea0792363c6c70d8a1602906c5fb0c79482e1138252a32f089c8cb520987aa0fba903c6c90a721bea902c18b0a09480e315823d053d123e2a480f3091d480604c845ea3ff1fcc423c849108d47f61e8835523f708741f441e587a208f4315829f03ca0cba8fcc6c3031a0e628fbc54507ae1b5439451f58b9e1aa20ebc65f025a0b7a0eac1d503d6075a8ebc56123ae184a8f9c2f7022205028f8c36d06b633ca8f7c58b046d47b62d28051082547ae04f85730ae215b41428197005147a612d91e7846a4796037875d8f3a1ace449875c8d5f1acc38786aea3c7471c3cf51e1904a22843bf51df84ce08d28eec02d10c703f405847518ffa190c3a888630c1d47363a587f88eb343f48e6875888030fcc20051db8dc2184a8ecc56123af217c448884ca3ab00dc11c51d38bca183a8e8c307047110261f98408a39f179c30751cd807e43f28e5c4050c2647263fe91c7910a218a8e1c3070dc219b23d9d1c30f651d563aa887f0cd91d6688985830eb208e418390ec8eb30fcc2c187a30eb2200420451c58d1a05ac1a2480f901e470e44887f8a383044c0a051bf8b2a0c2c11c51bd8d1a05ac27451bb842207a42a88791114220fa8dcc1410ef31e844358778a36f02c48dac4990c1d46ce40788910ec946c60ad867302fe1a848d7c785109222328d6c3d102b219d419786a10fa2228444340838d921472040c083001a02028d3c3fd234d18562d6833700be0952308c6150aaa18428d5d17502a146a62f28612a34f180c051845ca34b15642e55175823e0474103448f8c76123a37fc1bf038a02fc103811d22e91bf637e870d0dfd45d611380d9005206fc0e29174a3471524247480d907a2032402c891101d1d2e3a58804a343000c17891a0902322443d94807900e204240fc755103d215e2d084108e9b1d3442b51a18712193416447c98eaa1f22403c74d100d467e22187c70f714676407889110bd1ea644987a88f8f1d6440a47a791221e9a3dac7c7110a1ed23b9c8750ee5466e0b28169005146660b381630051465e0318254a32b1514223848e83cf079c0f186bd07361bb48c9c7dd114222521f3c3cd07cd4646187812105bd463e8c7919106d60d4c58d5191a31e33e41a88b40a31f0d941a68363164946360f681f503a536ae5ad84f11b55462e0c8819508bd45fe0c9819122fd46260f781f703a5461e1839118a3070cc41bf517ba2fa460c8bd51859f520bd47e4518386020b9c86751818e2a1c3413f83aaa2fb0be48be517ba2fa45ea8bfc121005215ec170517d860e0bb4860517ba17a0bd487a5179a1e2190c879517789362a628bac05f040d100e1f98402a2e700c401d80371e01) (ReplayFast.packedGroup 6 0x2e9c9ac8cbd041e33ac97687f30f1a1fa41df85230a5e33940c586bb036e140c098849f09854b7e36492dea6bb1064246535b9ec2096c8355359856e4d569aa8a66a6af1e2c0dc53558936339a9a9d19708714d4620a8430a69f14ec920534d906221029a5c3e703724d263c687f2a68f14ec23a5345a62a102290ac27924c51d4e062921482ab055c0aa82c70f921d4a991c18926454d0e0c7819100514c8e1dc9322a68306540e9533f831e05140e8533d8e1e1c5c37d533b8c264ce63b68868a66f188c37e53358d0a1ca2999c6590e514cc6318829ca65f088493052b18b9a1f1e3a6879c88e74ac423947978f8e1e5a996c60105094cae36983aaa65306241d881b8a5db0efc976530787724c1a993c71f055d4c960c493238d7a0e6a990c733263f0f9c98ec6ed10fe1fb298dc82909b91e663b68798a633065496f5317a55205fa069c0d30296073a430c74d10c14c563d28802a6274afc0bf5311a3320d1a987c6d50a414c360c281b6a617031c05d8028a61319ec0b084dca60f1af40c483cf0a561cc4108883f10821f743c5887f07360e640db81b90dda1bac8e5808b0bce1934088860f10be20443e2884d04ea0b1c33c862f10a14c1602280d8a6071e2c3c953018dda4bfe3c7889ca5fb0634361839aa5f714f425e52f9831a141297bc43d088e47f467252f5882e1602979c05724154bc62d6920aa5df056c0bf52ed8e660f9a975c1950a3d4ba62db842aa5cf07dc08652e5831614a4971c6bb0a094b8629d92c0a5bf111c28f52dda53a478c30952db8896029296cc447091d079e35e86ed03ce2254101829ca5af111c96ac19f0daa147a969c41509194b4620a8491259f1c7c27552cd841e4b2e39e83e6a5931dd43f952c78e7e0f9a962c61d0de94b0e90881b8a583188c067847490f31fd443c52bf8f0a1fca43bc84710ed4af615b8080a57718c414f52b98b5a49d295bc6bb0a054ad60a0800901694ace2a886ed254f21fc4205291819a073a938c05300aa081a934c7570f2d49962d592458b32175291ec1e910a948b62c992a2a443166493f521d8a46131a907c41509d547f635d9204a3eb1cc48f9c52b0aa147a6096865f05c147463c0817ea3971bac2c686ec8dff011437f51c387e6472a8dfc227254d46c61ec9268a35b0fcc910519f86ba483a8bfc03123d13c5e27991b099f316548e148ab86be46b2454c22b22fd229e2a29290880f00cc20348a58122467a451c3d324c922861ed927091333c5c67c4897844e4912449c3cd247922461f9921c911717c4916485787ea215a442c03b237d21d62ca91d090931cfc8fe483d807a47ca41bc67f23e91fde3a086f887d30f341f4429d87a60a72209c3f508250cbe1e8832e853f0f4c14f429987a60a62221c3f708850cae1e8832a86530f441944397879e0e5a14dc3d305350f961e683e487c70f341f143e1879a0f82253c3f9094d103e1fa840e88230fd420847958fee1e523fac7f70fe91f8e3fb87e28fb71fdc3ed47c38fee1f0a3c3c7f70f0d07a642481e88f1b21243c647e9909220da3bac8490ee91e16424878480171fa400547a58fd21e923b6c7e90ed91d8e3f487628f9b1fa43e64757907a1d5a3b5c83d0ed5208641e882090e721d443947bf90ea1efa3d7c8750f5d195644586548f9f222c3e74829911620a243fc899112d20c644c88308fbf22643ef4851914221423adc8a10eb520be450882e904b228441247dd91421f723e8c8a10fa121ae435887e8fcb21ac3f2483b910a20ea40cc8851031204e44288128ed322143b4482d912620b2426c89110991d2644887489037224440d470b914e1c2a44fc8ab0e1521ee451870a90ab22a43854853914a1c2a428c89f0e15195643d86548ac321442b0484f909e1582426c84d0ac11e6642a85608f2f214c2b041e98f2e07a23cac79903d11e463ca81e88eb71e440f4400b8eb6002a3abc75700151d4e3a9800a8e9f1d3c00547498e92002a958c47508bd4abe2c691d087330f3c1cc439b879e0e6a222c3f7088912a61fc84a8a52f087494b4fe187ae3f82041c54501050fbe1ea83eea4eb089c93a528184524a02937c3d724dd48662db9218a49f1cfc8fd52438be2493a077c0ef2485485e1fe921688b70ff422d52238cbe488a900c3fd24014a762c891d4a3f30f3c8fc51ed87ea47b2157c3db055d124e2a484928a33151428c446187fa118222cc3fd08b146461159190891b1524246448b8a92122a248c54909210d0e1ec8342868f0f641a3434987b20d221d6c3d707590e9e1eb83a6874b0f5c1d24255844e0952128c22704a1095e113825685b708ac16d42df84560b7a25cc3ff0971093e113824e88570fec21544ed8a8e13b2275c54709d513a62a384e886830f641a0434587b20d12171c22b05c50b7611582dc85c308ac170428584520a12216c3fb085910a61fd8428884b0fec212442787f6109a22ec3fd08b9117e1fe845e89cb151c27244e78a8e139a290c5450a4114762a2851c8a37151428d451f8a8a147a8c5c3fd231549f61fd929c8aff15fc93e51bd8a8e46f20ebc22b03ad47161ec91c48c2b089c30a52ad808649dc0a852ab82f64aa6421878191161e02953d19704aa16b421b42538b6e094a3c9c79303d11eb644587ac9057212441547d591161f52952c19303994a8e33592a18812)) (q (ReplayFast.packedGroup 6 0x490c2088edb08ee11726eacb9904ae37546eb4de18ada18926eacb991baa1a441ec83db27be09442ce8ec31bc2099c6f64de1807e37826eac69107b20f6c9ef8251285a16746ea8ddd1cce099c95894209bab00fc6ea8de1846e1e743a6925a9baf2e6412b943f1bca095ca188dd5807e0fcc1eb83d907b6099c127825127be50b4a1480170ada375c142864d1baa08e43cd874b109a17c46f04de5973237945cc8ea9287608da754c79d0e9a2e64a068ea90b4251042e65443863250e4188544187b20f5434a83831cfd50fe5cc825728023b0a6f2c2671bc950f623c8410a87700c46f2543987ae0f64a1bc12105c550d68d7817aa7d74fac600437f809a01c2173c69119520dfc73f425785ca095c1738e6728670bb474854278e921d9405642e785ca50cc17682e7286a00fc204942727be3762a1ad3df07b20f54a1a837d1d1150d61338dd8a867095c73993d704ce4f7c6eb542d87ae0f641ed942d049d50c601f942fa68a08daa16c01905c615bc128425787ae0f641ed82dd05b615bc00c8256a857022c0584de5a7be37726f0d40d07b20f6c127825127be012400b856d1bc2379422e847710ad50a6a0683d907b616742d0825700ae3782a13c03127a550961eb83db2847180c0518284a84300c417a91eea83f1f1c2e5541da82e4e8c5aa541b8be2110aa0ccb5b282b50546865417899213bc6d5541586ae0d7c6af481f903e202aa09c58b256247baa08cabb09e22832a07c0e303d150361ec83db281716dc0318256a8130f641ed9266a80f17dc9004e3d802e03625cccb9905ca38f4a02c597280146de3cd87a30f3e20143b591c7236e110a9ffc0310b2e4ffaa01c7a30ed602d2a00c03f27ff4d1411c53fd8a1248029fdc05908554fe604885f108894fde04680b4a7eb1a4c33553f387ae0f649f2c12d0cbe0b8a9f1c5f70c494f863aa87a08c1b471c3065373846249365ce80b09c9f000400182770f6a0b22722c7c3113d38e633a93b10e6a4dca65ac3b1196938d604580b497530e242f39256973b1da43cf4b9b973a2e6c1d98ba89c631a441bf4e2d807e100a704c5ab085532ae329811b094d2e661eb83d907aa38d45cc8e3103ae4ddc9f08e451c1232846008e4f249a0db49f14c9f90d61e825ccc3d907aa4f9471a8e3907b20f5465083d7193e1c7438a838907660ec47168cab17320a2437d8541194938d61ec83d506fa38d29f8c64d0cd54fbe2ca864d27db19ac9f3c8830f4a08e271ad3e707aa38d49f5d3eb06aa0d6c58553eb95c60d5c60253e987b20f541be53e7a7c238c41ec83d527cb0b9c9f1c37d1c694f861eb83d926ee38241858e4ea7bf0f641ed93dd80ae093a9ddc4f327754f6e1e786bd10a1362e6c58cb7076632ba6c5c3b7077a346254dcd8b0936125454d4d8b953e125c6c553d9973e33341dc8caea7af00fc9eac40127a74c5411a53d1896e13b2999c65d26654f3e35e86ec813b0274049846ea79b033410f81d2a79700c4131859506021d76038875d046d4f260cf86d50a394f1e3a086aca54f1cc495353c581ca039c01452c9a5920fa29e1c1890d7a0e629e0c68b0691107e20f85cf08614efe33d8161065d4ef629581b8a777056c33984daa7730aec18b530187724c029dbc7db1095372627a84f11b914ed68cc8029059a0d129d9c49517ad4b0e108818b0a4e4b0c2a853b186be056433a832ea75f05ac27653ad8a4a2b7a9d5c21702fd4ea69d38d9509ea2d229d3c4ef09e22d3a9d2c6730d394e8e27a8daa824f04ac0938206a74330a4638932517154e7e25584e4a73b2d742958ad4a73705340e64d3f8d7a1aec69f5399842a0ef4399836307c94dee1eb8193040d4c6e0c983aa81a714f4069937b005136f60b0867b26361fba55acab51586125c6de4ab58936125455a53978c7603cc24848819102199a96dc0ed25b54dae0b0936aa72b0304225846ca72705b4103539185ca4ddc8bd47df8fbe1fb29c7c7bb05394b1e10e92c6a5eb1b0c97c52c5955a126c6d945dd8a761b2422392df258a146423581f70962185c97a848c8bb7176c2b185dca42b064c90a538d84f20eaa9c5c4ab09d14e263c8878102f14e1e0258246a70b07840bc53838276082c0db53818d761bb29aad355036d4dfe2958be2a6fb058c1a0537b831e05140e7537983c60e629bbc12105b54dd60b584eaa54f154495386eaa6e71f6c44f5371857a43229b7c3ff07fa146a9b6c19303a14dae33d832ca6d300640a85363888e4d8a986d30d02fd4d9e1708344a6cb066410353638e1a1c4428f81f723454d8697f81b8a6b314bc96b53558f1a1f82980c1890d7a4c040dc530d8f021e4297bc1f70a3d339e25591bc99bb00e42048cd58162332e3b68802826f04dc9864b178e9a1fea533c1d52312074c9aa810c92e3035c930496f99ce126c533849519ba2c5c10f92f712e225bc66a8ccb019a48a40ea81d326ab010c03a9342a6274c4c1f452f799aa14f458b52c18da60a041d54ceb808649c40144ce5808632f69388078962f2c5c66a4ba79eba096c8334b17962e33ac67292c126a92c5e66a8ba726b232f410792ed0fe61e3467283bf0a564a0c9aa92f7014e041c0de8f5d02e62c5a97bd2f719ba125467352f7974e4d6465e820f25da1fcc3f4852b19ca4bdc2364ce599ca33529afc7810fde0fa2672c53b19aa) (q (ReplayFast.packedGroup 6 0xe42c484090ff2200c3b1874b1b7612f478c856f1dfa102c8da8e51086213d48ea8def04ce0dfa8eac04300ae01fa8dac4ef23d93bf62a3854928923b4a77ac5890ab6168c2d08e630072151c2a484090ffe21ac33386e31c7649f474a4e638a8e1524728927d1da536ee01c858907e63bd477084090ff2201477e884d0bca17c477f82891cc510fe2a38549087e36ec27894909e33151c2a2947e9dfb151c2a2855f0c924ac4a3f8ee89deb00e42c484090ffe21ac77a84bc9df704841704ef58b12151c2a283ff2446048c25c86490cce19ac3718ee585ea399276ec4810a8e151477c85871dba3ae47728ee307fe488c7388eeb0c9a1a4c776c2f525453b9624f84bc9dbb00e475c4ebd83623842751c58b23a939d61f984050ff220142f294510ffa471c401876d007216148da94569c47200c3b680b49c0b118ca3b4dd18d3636ae444885288b7119422d441180a21694208483d89ea36ea240c4811d7920ce3a7881328a1120601f84808ca3085c39b85511e321a82240c651090213d477646519dfa194432594990b2610243ff886b10061db4333866b106620f477d86e11d4520f677a8dab107a0f047514dab8e26151c3908eed0d5236aa41ec46908c638149fb8edc906715142a484fb0a521b7c76e8efb28ee119c2fb84611c0a021405a4651a9323bf42c984090ffe21ac3fc87c5100612046e885470a8a3b941ff92231cea19343288e2309763bb477a88330cce1b8c751483389ea1202328c64d0efa164c1f982f7107a0444336866b0416062c32882c9058e14a428183b902b220cc41c87d50fc61e549d8804f2649526624087130a8e1c842a28eed0d5213d42788dc2a557056c10b84f10e624aac2a8549786e63c5aa4ac059245d523ea4584bca91b15d425c54898a8a1524a42c0a30c061182a3ec13109851206776948f290a14f4a46852328fa374438987211d7a3bf4a4486a90b261aeca48873109de2b744838401031608443ff886b292a19ac1e094971dca130c26784cd026206dc3c4882f0eb621442408504a92f151c2a29223097639d417b8e22a92b151c2a284a10c9a3b949118e74a9231524a485493892a2d62a46d48d291d52462778b62a9131514a3e87130e423bb43549488a91f51f438987211dda1aa4a0b548da90a14ec2a48b65092a2dcaa42d4851de9522e2a3854528f152262778b6c96df1c6c38986f895b32b64293852b16dd4cc60719330905b20b43fd51fb8e7e47ec0718631271d521e2a38aa70a8e152424b8da0a69f188c9a7476981621da43a754858a963bb2a41c73d07c551f62a38b670a8e152424a8b5ea87b217440084009c03015c93e8043086201fa6ffd43d1c0238142c487130e42381c354869328fa0b946ff9481807e4a8a6ffc5470a8a19243258dff28ff048c25c547d92de0c1c6fb543d9be2381401e85890812200c3d28df7060a50f2a3dc33106f951e61ff92229bfb0adc1c24df39bfa49f46f954778a8a1524a3ac5f708b151ce02c84268ddf1cc437754718daa067c1d553b3877e0ee4594531f8e661aec98f53458b1e4d12328c6510d7a0b22974c06325d14eb69d98bd095b34eb456c546f962e172a12fc69904be1732973c1eb25cd51b627a9410a8d71dec410813f09e6129aa34c5ad2899519e150920aa56302349584f1185ea0c2c78854658c9e194c1cc51b7811a17948db54638b5610a2a30c7190a311f2e41087caa8bf0cc416d5453a3b2514a8e0c30903564702a2ec56f04a9516e2fb845ca8b3180c22f47c78f8e08d2a2bc08d016104661fc811901121d22a2ac5e528a7190c3075451811a1794221544f8b420134208540d8b42503242bc4a9103e215aa26c33104a9512e36586f6a70f168c9c353af8d1a4ebaa24c425085a016421d4f09806e00c4784544784fe066c1d2544182360bb4164943b0471393e727855704661e6c40887c52881393e1628e4f0f921e84118544580760e2408882770f6e20443e4879b0592155c11c5441858a0b0c2af800904ed50fe2cb943d807e08e2a1dc7c50f354d2e107934aa85f046c32984a8a85300241644d419a82149c5df486590d621929fec46527f9023e39c83e8809f023c027800a99df2ebc67983b119dd508614686f69d173a2c2cb85951d854f9e008801f01b14d1620491c90c1d3a2e74593f309853a6e0258dd69d17095c1eb83d928724ddc32482e5061e3a2c6fc8e7f04b208cc3d0886b1d223b0c1468cf91d7d3a2e1ec83d726ee0b9401f93e707b20f5c9bb830f05ca508474593451cf61a5c74d5345807e4d1443a4e8b807e095ca148e8aa8430f6401f83d726ee0b9412b942128530964a17542187b20f5c9bb830f05ca50e4324866b1d15501e34a866aa7bf119ca03407b8082041c03d52b189f611125ccc0fd2855095e12b8b9927be4ac475051e3a3c6183aa06c04d28794ac61ed83d51db5477632185ca9db7033c15c4ecf8ed6477275dc3891c9d3aa62d085ca900f201c2214ea187b639ce1ea81f105713986071921284af2e64a0482569bd715d41424de58116023472b94251d59375e0198409243e01ba6eac7b30811095e12b858b0b2e3aea12bcb9904ae37549ef8dd68f231f543c84dd7a81a3b3c75d8deb009a00fc1ec83db049e0944a1680170ada167473983d707b60a1473082391d421e6c1c488110e96) (ReplayFast.packedGroup 6 0x3b2e79f82ed1eb53b2631985809d8f1c648d14e838e221c6437a4e638e821aa272dc189076a1cdc10885270aa2210c41f884111121f743c586a323f20bdc0db4e498a8a4d92723c21f019a48a2721c22124112f9e5f3849517d538de0c58e3695632ac424a8ab89c8308440db4e37842206e2719c20f265138be32682c69be715145ea852b1b3537c601d91b9046d209641288869b2b01046ca4de385e60c147324d9580ae20360838078812f392404b87130e4216ec354880d1b29374e24a8d869b7704c42634883881610c204bc09708163a0a406ce510d263922203c2a107550a2e40687a2812f025c6e982670b16151c2a2828b1bc60ffc9118e331cc61de417a943085170fe43bc80971ba600c4203828b10051de62a385491b75156e01891b4827f1de409f428b8f4a46d204bce370ae615c42b685530a8e15242dd8e630b0e156c145927d00b23b2c71f8693110604c404b8e33007e3bb2441ce630ab6151c2a28df1098600f491192a305ee38ca04bc3f3000a37c46f980430242386401f80291c86102404b87f91dea38ba2adc5470a8a192c3268de3244638ca145ce630b0e38dc2b7856d0aa616ec2ad8883000a37c46f98f191c32378c76383f9109a17c42f28e5b05163b42441ce630616161c76593f511061e94720455b8b0e21f42ad830b23dd3906442855a9c6f39047198e471c6e52542a9858b04ca3aac01f8ecb0d323b9a720d4951c82015c100872105763b241a282549d93525472092750ab6398c17b8e630b0e39043268ec90f8a21f48f7d3f51d953a0e2dd84308ab739042dd80051be238346f945538b7616742d185a10aa6374ca4a8e410ab637c421891d49c8f5254741455b8b4616842a98dd30ab6167472082f305fe38cc7238e368aa7099c2a94dc38972130a2aec33105be0064a264553806215742a984071b85154e2a993d29c67151c2a48e328ab716842d1855b1d95477e13382369d930c6c1988e6b02220b1a2adc5a10b46398c2ad8dc29d073904723c0572899156e34985530ab6520209fc03b027d38ce735927d1c65378e2a385491c8e49f47644dd38a8e15246f1927d1ba538de2a385491d0649f471b4df38a8e15246f94eff8cda00fc950475d80961d72712c547162713bc27a8b129bff00141468dfe9c1b041c9464df1800a37c4706828d1c4938367068efe9c3315142a4809908c138362f285e71c3252247064eff890238542c5803f0ea13b8677f8ee11df145fe1b18efd82f63bbe95f83e49b97372c5f94dff9bfe37ea773c5bf24b53b863728ea69dbf192c3354edd803e054276ac04b22fd3af64018e018eda50aa6e5c5271b951d463a88408800b0014a448e011d2f029c1474e01806e12042c58e97100610247004e978a8a00142a485f708c2007c042800f1c0a00dc240876d0f4a02d475182e50346054475e8e209c03151400285490bee11840428e05006e12042c585471c2a3ae474b876b0f4608d48da825d1bbe380471f4e97806e02d40d88e929c17507c11a4b1782420542333c479082116fe58b8408887f1f141624005887e382c76e8e970e421c4c35486670bca00142408585097616fc1fb879b0f4620042048eb31d8a370c325884c8b7f12043338585000a08d412e85e507ee029c76a846f255e3b7c3258ee10b7e16f46d94ee18b0a514a76fc4bb1d313b562c28e6328aa11e442f880528a13a5e002866709023b8474b84bb1daa192c2c286e1255e0c1c9f0400580723abc01c86670bca001424085850976370c7598ec50c96475c3708e928ccf199c01c8ec08ccf3b7c04684bb1dce120477e8ec11dfe3bbc40187ff0b12192c349876d10d602d4335866707823a928dac58b23bd3bf62408ec10b12102276ec43f1c1612ec01b84810b163b747708ec5011a1024401876d0f4a02c411a80f704ba099c728928d1bdd3b7601b84810b163b7477e840910061e947518ee5860e3b9277ec4810b163b747578eb31b8639a41fb865305ea3a8c3cd884d0be20a2472c4edd89021c6c0fd948b02420a241d5858b006e3b743cd87a3100210247578ec51d66370c72c83f70c963bd62f8884c9dbb00dc2c582351d463b74132825d05ca3a34a2f8e509dbb00dc2c582351d46099412e82e5060e0b6c73e83311c75387e10e873f07d247fc94b4e1799961022705c4811c3202347058e150b1200e420487f9100a11e4a2884431dea3892705ce0b1c2912963a484a51099382e2408e17007216242a4854724fa382c76e84090ff61d3412e8e2b0b9a1a4c70f4ef58be20a24706443f887e131a76ec5470a92168c2d08e0b24fa385a743cedd0d2a1a4c7434edd9de61a647464d958a8e4e9c6ca4dc38a8e15242d185a11b7738fc93e8eaa8ec7015c19882a1049d10fe76e84810e261c8435487631d5e3b1475b86931b8638fc21f8dbb1d6d10fe2d186930b0e0fdc27d8eb31e3210fc324884f0e9a3b5e12e85cc9b873b1475b86930b0e0fdc2a385450a9249f475585a11b7613ec75983ff24463c64734843f0c92213443e82f50cd536ee2a385451b8613c45b647639dba12042c4803908121fe4401874b0f4a1d8c6dd86931dae09748f782f5291e39ba76bc4810a8e1524724927d08623b2c7248ed723aa50346f34dbb9dea36ea765c5470a92392493e8eca8ec712043b185a30b42398a3b1c4811de6)))) (q (q (ReplayFast.packedGroup 6 0x285aad6c5f30c492f1e2928bc6ab5717ccad4c61f0b01562eac58028aa9b0b2caa683a8ab4f126c6ae55a5ab4a0ef41df8a14ab4b289c1dd8a68ab47108c0325491841604eca4855a189de281a53ac67314e9567e2978dc2aa231c7ca888ec8ab3b048c25e559b8832019271ec00d1c7956661db8bb4ab2f179c8e1559582860732ac9c8ef06b223a2a7dc03729f5269e4d38357130556461da8d18ab1f0b2ca23558d859e0c42ac5c7270e4a0494a65558984fe0292ac3d1e90985561604f9560aa470feca91537fa6fe2f94ac1c3b3176d4dfea7083b11a7134ee1d88d3a9b6f4dfc6db55819342247c1d88992aaff1c6438886f909760c5aabec7190e2214c437c557b87662ed2a58d4b109ea13bc5b355798b5e10b2abbc7a7270d55d62598520aa470ff4a91957381d21232ab8c4951b4d55be0738064aadb01348f3c03123cd55ae25784e89a2319cc33a8d10aad30874108821715a1559e6668525198d5596a3c84c0aac71c9c39291aaaac317f4142555fa55e4ea2aaec0e702ce0192aaac5632aa90bbe17790c0aab735dc5e483b91a4142f687a8fff05ee42f2a9bcbcd0a4e35ca680c15b02b23402351d5010d452efe1d783bb077a2efa0dec3bb2a6e4d240de55599aba555e24a8d56aaab159431e4dd78b1e375a25ac7190e3e15ec33084b50051548e2b89522aaa717ec22e5551812a024c103554f859649bcaa6c1f50689552e1ff84bcaa9305aca7f8348aa8f53fc18b5193a3264f3aaa2c527031646ea908c52b24224ef2aa1c82b0fe550d6339815b286a1a82aa0c05502d954fe24a8b46aa7b12c40d0550d8a6654324bcc531034123be477835f12f15126a248430aa7708f49df55398b4e175aa9bc20f07760f92a9ac56f0aea18f2a99c36312dd54c60c493f4aa5f0d141a18167241554b6398813b2a5714aca5b552990861542a90c7190e3e0b64a908348aa4f12b4274469d8e5a1a72a92c1f501051a76108869caa4715dc31e52a9a5521542a90c1f50759547e20a84e48a3312c42238518aa3b01140a8551b85960ea2a8cc53d03a9545e113822b06851a761e0869ca96f082c2a8884310821e043c594b702f51a7629586650d3a1542a8ac5a70ba94d569e183b903124d52a89c03123ca156aa88c41529f13b2631b8ec8aa1f0b4c1d44efd86c63bf2a86c4b123dd3bf610a8efcaa17197c1a455098e321c7ca83c4ad0cc13bf609d83bb1df95416256950389d213940b48428aa030ffc1fd84e4a9ff08ac1ff865f0b0153f6167834489b719ec0b087190e3e20a43ea84daa9f7164411a47018cbe130a351d19b09d5136e26d936b093e0aec330469f8d461c0434f54f9895a1392a7bc4ad23791a764218841111221fc34e870524bd47868f093aaa9eb1aec0c586eb25ff4bfc0db54f38a7a11d2a78c53925d553be16591c4a9db05ac1a454eb8e221c7c35454e98a4606ea908d2110aa1539e2788c66a9cb016424654e385960c5a47dc21f11f5538629583bf23fd537e29f86f8a9bb0b2c93794db83ea0d2292dc15924b5137633984dca9b305640bd54c5a98a1dfaa6bc7d5065d53568ba816ca9a71c9c392871f06920e7410354d189ea354aa67c67506be1a82a66c4150c793bbe10a813b07763bbc0be54cb8252081a88cc6e50dc24462a64c0310ab601348f254c782d60d1a306c60d0f3d53163e8832ea987083ca60c3bf112552fe41887eca97b00dca158b9d046952ee0c59361270152e609d81789e23065c47d41d99e223c6c1798f44837706ec0ec81bc83031c6438886f682fb06040ed817ca96f07840db54b586165012a59d21f00c618ec8da54b196e213c46e24cdb99b6125c53254af968a35241b88d82946f28f424a8a36a95b0dcc59f54ab80be0952a54caf518720d5c60d54a7a3d20d22a52caeb02762e0290fc063241501ce90f80729acb125c6b254a382b6056468854a189ea3672a4fc52f095612f2a4ec72d0cca1a72a4dc00f002e01faa4cc1592479525602b8055069147268e4923aa92305ec0f081b2a52f048416f51ffa52e47fc9f05477831246ea05bc127097102ce05b80010165518e217805928c551be6d586a090e3222443842ad855a18f2a33c21f0399517e02c8428a8ab51bc2044e2f822238baa29c5670ac60cc4a26801905c51bfe11386fea883194ca20544585de51128e1c58f23854c963429324a80f161ca0351dd8b0a47729dec21127791dde17b8776a373169c8dc483b842220ea71bc5271c6d477e2c591dea81f00dc11a51c1806a4702a06c03908114fd61e9940ea4070f4c90148ab8e6e22aa9c3c261270d3c2601f8f08a7a31a149e853c387724f0a976c20f25d94b7e29a92dea63314dc98c440587e610129f0c73f07c5393604b8e4ca7a74f4c9f08995076224929f0c3b3077e24429e9c98713520ee448953a78b1222429bac08b0bce09d29b2c59308114ca6284845ea64b15f42bd919b005210742754a67843e299a958c44b01da1232957c68d26e94a8e2d385a90e514a862d69466a4b719d4196522384f251c28f7c1950a39109e0308426a37317cc2cc8580a36b16bc2144f3f80ba081a77ac49b1b013bb610f80e7040d3b9e1bb82509d13095c12e82591d113b4699982e091f71524074820691f308540bd483b8a4e154240ec8f911f61602296c52d107620724eec4f113b9) (ReplayFast.packedGroup 6 0x34d41d88be0984b30941d88c308e4b41ac12e914a85ab0b548da863b056e136cb1a86370c3e188c38f95fd1cc617cca4d838329be1c94b1c54dfaa9246f28dad4df2b8a1c7c16a95fd1cc6136c8da82b72abe0e0aae2c71f09b60b54afe8e63056e0e0c3118c3f05660a24b1a96252c7a35245e795818762349aabed5c524b15006009801b00fd4e4e893963d2c3d26d624a89b4a36b01648da42d5856e0b524d2c5a70c790b5626d861f134a54541bb842f0b4e17cc15995230c7a55cc31185f305aa0084392d57d08bd0b56074861f09b601dc03a87270e4a0b5400f80a12a22042c9c949a58e3e398c1c19401134955fe20a92aea8031c7c73186230be650042188623082a5072a00c71f1cc658fc957941c934b1c7c73183832ba20d2c21894df0e3e136c2f9861f0c4658fc31d963529ba0fec2918719134a3b24167957f0cc1269638f8e6305ca2694b11958122e3457c8b8859328015606b1d85c52b01269670f89a4ac7f16bcb13563da27e58ee12e9064ac7318dc9fd9572ac6f4afc1f0563580ae583ab19c1f50a3958b60508515034158867e981ab2035587e2cb9430ac37066c1d554b3a29a09748365421a0be09748955285a2ce097483d501b9fbe097480d4fd39f2609747e95083ac36314a780cf0104ce58047868f9b03563f8e12d8fe29e4f3c9c133825b2105136e38c87110dee136cb0f95fd250a508438f95d30566548c79482270b62553ca7e95aaa50b1c6438886f90a46537c15b871f09b657f473183830c46187c2f9961f28420acca9194b30c7a16bc95793a90e3e398c9428d48a967588411387190e3e18dca59962089b7136c0c0554f8b620942942ce1f25060d2c44c836d06de553c9428adcac4f0acc31e44db8e3e589c26d8e630b4e16ecaf683770696188c2f986072c3e0adca1095d3056618f4907962caa7f54fcaf1562dac5a58bab18c4f11ad558be59c84f11ab158b6313924f0fde1fc43ea88732bb636a42788b232a762c0a26dd62709b60d2caf64cf799ee0d6c59f44db8566548cb1386230c3e17cc15b94210e3e398c2d3863d2452574c104920f09b549ae832825b1eb5136e38f8e630b4e57b41bb87190e221be429187270e4a387c26d899724d5136e6ae873b1ab233cc2a884db108558ae827825b1e8d587e38c87112c3e1bdab14cc2f18920dc4575561fac3e188c61f54e7a9ce2bdc2778af0a9cf13d4a73561fac3e57b4b13c61f2a2a10eab0fc7190e22587c37b562585963f82b0fd61f2bfa1c7c73182b32c3e188c30f85f3056e0e0ca9182b728421c64388871f0df257d431b9621044e52cea59960f06623b24ab9801726521982b0fc34b056e508438c87110e3e587c2d386f70df217cc3118523056618f4ae9920f2c2a588ab0fc7190e221bdc38f8e632c3d588e70f8c30ac3f0acca91861f0be60adca10961f2c4218f42d78438ac43574c38f863707060d24167822b0b01587e1298438855b16c415651e58b1601348f24c1795da30c41ab8c169e57587c13182591e55587e7a8825b20b558767bb825d1e49586e24a8c4ca31f48e48c79374a113056c26c4f7dac36422412d8f7cac37099c12e8f2aac33413c13090f0aa7f21e4aed541baa7e2d326bdcd7b1b013dee048941a9e4f3c9c12e8f7a9f37096c7cd561784460fba82ec26304b64172781cf0304ba3c3a7a7cf4f0705585662784f115d9584e5768c5506e230c2b08c86b0ffe38b2a10c7190e225082b05c3191e9f0cc418b4f29ac223d3c13282591e513d3eb058f4eac23098c133825b20b1583e2d8920aac1b16c4153920aac17097478f5609806648b2b03c61f030157be12d95eeac0b193433656038ff220142225601ac023d7c12e8f20ac03096c1339068abff203c22155fd8b4e57ee2cc85d6abf33d2c12d9054abd70ec4af555f79a920db45a252018c664804ab955f5988e57ce24a8c40ab9f573c6c155f1989213d4575503d84ce096c81e55ef80964792af6c7110e3e1ab28f2c03123ca08daac5c483241901ce448803300e552f6115958aa6e7022c9b94f1580763c5299dc59729794c562f3808b267602c28efcf61229644b401993a7262a477aaf5c1892695269e10a820f15a523be47789a6abd3062c2938e409a97352c6a849af88f226baaf3c58b2979579638c871f0cc1578e39e83e8abc3165c9eb4d7b892a35eaac9c4eb27510d661ac8371163d23beac9837111dd33fe682849519fd537e38c871129bd352e24a8d4aabbf053418c487190e2191aaeec1f50149576e39e8646abb31c4438f86aaabaf111c24655d58e7a191c43c92caaba707b40fe810caba31c6438886f8ab9f13d45a244d78ce6135aae6c3fb0865572e067846eab9304b426155c784f24c6a97fc6bd03124bfaae2c27905a63f82abac6bb031614a428152ffa5fe1bb216ac7190e3e00a4ad582d5062e048c3305571a716150a6a3c1992ae92fd6ab88db2934f269c4834bbd97ea0ecc1df8bbc97eb2fd41d88d46a99b16bca6655c394fe2a5aae0c7270e4a17f414295850136081aadfc5310de956f63f6887f279d56ee54b83c114b1091e0288246ab7305340ea55af829a54628f9c72d09ea47ca53fd5af14320ee453f55b786d613d4a965193a3264c8a5e6c3b5076e2f32adac7bf0fad56ce35193a8ab63010406c41bd827606f2ad7c3b3077e)) (q (ReplayFast.packedGroup 6 0x46476183c7035207a442a83df0dba0f121e3c3c7015a0f0c36e821924790b0e12b8e7f04b20f5c1ec8c1080e301c41ed83d5022e00dc0188df91bba041c15c411790ea3b0a038c2e705ca095c3cd88110f8a0b0c73f811700e2157c16482c5001208f413842c3863a10fc00182c280e31e6c08b855500e1045e3e2881105ce0b9413b80091b9e0b22038c34b0f361f1440882e705ca095c1eb83cb07aa157c2f585ef05920b14004815d0222045c1928271052630840388ae7042a4e22038c3d507ae308412b83cb18521cf442a81e9042a01c2173c2e728660b9c12b83d927d239fc12c831d18010b9e1eb83d907aa399c7618e8b26ee0b7401b8e130c920c2c17393ec9ce300d40d580b49cbf16448f194fa9c970ee468d4e0d8b46172a701d4391d861924b494de987ae0f6418782da9b9f19347614865ab521bda307c5e70c2517b666584028bd305cc03644d38cd6219430740ff9d7203fc6f485971122200c3d2943f1df20c1c74f40ff8b2e00fc07f8e0d27a903fe2cb803f01fe15142698ed929124f7c72f8ef708121fe43fe874b238e473c24a854928c63b342088d951c95134e2a494631ce23b3207fcdcf0a8a152470180372bfe37a4b5f8e0d28c63b3475c859708123bac401876d2d8603dc07f80f92d8a3b64236808d08f2521c05a8e211b46134426985e90bda062c2a7923cad8b380c01b95ff1bd23ae42cb840910061db4b6180f70ffa471c2a485452912397cb62964f2d23005cb4856c581ee152477b8475154a473ab61c0b12856023472f94891db15b0678c84bcad7f3ae470180370b2e4f52affce032d7e3b64a448e5f011657fab5fce03011a57fe75c8ee3806e165c431c89110061db44314e7188f238b43fc874b100a104472585ad00ae482c7bd82a11cbd3886aff8e2c9c1b1204133825d1bd2025c77c8e711c1a0c2c9f686931dd5383671080051c1a380a738c64d0c9639c4a458ee2ad7b2bd45c5813b18195aee34084e4904f20c4413463987b618e439456b9843e032c0e956b78b561092b51c19d2d454d869b086eaad6b0de472156b3882a5a82b58c44708d55abe0cf86d50751227644e87f507cd06f61b181bcad5b16ac9fd56ab8d02483ab54c63708421242b53c463261d5996388870f2cc95a96388848aad4706640144457895653c49cf84e70e2e1a240fa919b0b02115c2904ec783ea07f47638520ad43139c27281fd0e3e1242b2bc21f24514c7698e83e4a61f595c2c052f78916123438c92f6a36f46dc94e46d1833e4c3a366c6cd0da21602b4fc0e909215a762d486850b015a6e150921ead330acc90f5697860e5012b4ad4eb2ccd46a642f91a8ad271a5c9f65691801e01e2b47c41508655a3602c8430ad17015c9505689812602648d1568785ca5012b42c25b2bc13a6e12d8e9a80e3096c01882350f461d840258070ad07194c1634e4f8f4a156a21fc259063a08c4727879b0abe10fab40d423234559fe1ec86830e51525e109806b292d51660519458acf7018cb3d4ff986160bd47fc567d961a01ac52d567b8b6e10a2b3cc68909d54fb62ca93ecacef2e040358ad2aceb196c32b872889db1a14394865b09d959ce2d68254ace32d1454c806b187d598640c87fc8a331b3428c52bb828a052c94d485781c64aea320c3bf2bd1044e39f821d07d21fbc44486730d42056cb3083710ce61cfc10e83cd092a190470f83e90fde1fac3c0882910a223e426e93bb0c9e13f4089804d10ad59861b89660acdf19fc33e8580ab531864ad4566d8e8a0dec721566b8ce613cc35056698d021aa2b33c6812ccb105490781fd0921598ea2b91b328a159869d592bfa57e493a26ec15b09e61372b2fc5cf0ba21b1ab2ec7410de9596e20a9396acb30dc492756578042117ab2ac68109d5594e1df934aaca30d8c777564f8bee1182b26c5b30e5139166c58e44ac97089c1575327a64e0d22722cd55075e34ba318c3d30c62391414f407d80fa014c02c849080bb1094215805d2345592602c807cac8f07bc0fb80cb28ce56540a493c4ac8b17fc22c56438e1a1c5c3564aa98d921bf429d8aa8a94f05ac95791bd243e529ab20c53f0df958e62d5842f0bad586e2cc856d0bea48ac2ea4b7d87662df2b09c3fb2c25585e5e28d1d077235a2ad9cb7f187a0ee4610558d87662fcaa93c73b0e6235daa91c5892819543613f961a855b17f415654fd8d0a549aa7cc68729f9496e1af925aa9e31a14a7c54c780664d92a5ec6cd2a1951ae36494f0a7a31a34a63521f8b6e487a99bc16527a112961fc84a48a83044ca35415582b2055226dc541266d0b560c084db05aa585cac696412bb2041ca00949b05ca03dc38f810502160acc14496352a460c641888043297a46c402c88992b6658e2b20c7190e2257f437b563f9b32149c5eb558d8e321c44ac686f6ac77096483956138b5e160288ad1151b652d6eb09963b16b6357ab1dc36f06e62ce2ad5c7370aa1563626d82d52bda187ca8a86230be601d4b0b82e501ee041c15982892c1a0c44a91822b086216bca6695ab2b1a2264a0e96389d7b3af42045639a0aa3ed4887909b006e09749b9511589ea2d6282bd05704ba44525adc36d16b52776008801900fd2416b1c89dd120958e627a84ef1039588e28681a085ab0b540c055c584d255263d687ee984b30945c151b59aba) (q (ReplayFast.packedGroup 6 0x11061f88441088a14f44b4444585f20c1c17683050a7a148c2bd8027003a008c00a83fb07fe23d429f89cd21c60b7c95593af138111061fe936f088213ecb8089c28883110400e801522ba38b440187a5287e0bb418290df204e22a4b5c927887e35a1c172844107e21e6c4b28239006e3f44083927887e325941fe91550afe0ffc8ac83fb22a20fc4222929920e61694426864b22c5111640288110afe0a4444590af05420a1c8398fd100a2169401b808d094a11124b2c59522c515fe2f285f10afe4582498c731242115fe14490ae89ab0b2c1a183410e2e3b62220d5cd088215fc4b284d5135e24c44dcc25b20fd26be133893092cb573449884d52c391106ae6893112ca110426a82651eed262601c8dd526e91356ae6904688830fec7b795cd07fe4ebc4d88f7509aa11047a5837506ee232c47889b9042a1ce49894965ab9a0fec1ff93af136211044b2898906ea0ddc46588f1137208540ad873907d21fbc3c0947d11f12626ae6896512620fec1fe910b220e57e494c96ef135d25961318930888357342208f671262099c823915e88835734220896513123b2c176893104ce411c89f4989ab9a11044c495e104ce098c12d9047221e0cc483f50478ad215c42eb4ecb8ad215c4af082670bae43824c4c57b004e0b7c4c4893104b615fc823498992ca0bb417a9142888357344b2857b004e110416f8eca88835c247a58597007e57344b28ecb2b9a0fec1ff93af13620ff47b88f751ede15ec01383f106620b84792838700a2262425184090ff21d2c3a4844108215c26ae6896506023de2916c2f524595c1e2cb8234ae0b203c20142478b4a091ab01c0910be2580ab81c7170ded268e1fd83fd2ae5232e46589a2933714f423648cb91960fec1fe84951335232e24d88caae03035c236499baae6266ab79c2b32de54c0e9ef9334936705641e89303270526261fe83ff13121b444d94f9b84ce3e6ab7fc1eb24115bf611083eeade70ac4b7956fb8e6a5be62e29496adef0b2c18856f58d025402b79d6ef1336268c24c88caade30ee49e756ef8c760fec1fe80f309254dbe0ca936eaddb0b2c0d453a58312084439b84ef1076210c41f884111121f743c591f9036e0ba417b93a4a76f085c8f993b724b532d61df8b9a977f2e6c5df8cb4add70dcc1b78b42a9df0ddca77514fa0260c2c8a756e9860e4cd2b73c6f30de21ca2b72c4f516195b8e23191a2acc3598424e56e19706538462b56df85960e12ac4c19b2b115b761d993ceadb714d423056d981421182b6bc5b30d024feab6ac5130989304e1b1835118255b4e6388af518ca5af495556d18be617d439456cf89ea05641af93aaad9b0dac60255b7878256dab65c41b29bf1a34a6f56c986020be48a156c78c42186c2c056c58de2131ab61c683278d5afe3a086b0ad6b146c23184c6ad27118c25e51938e6214ac8c9558d8a4e47faaadc4f529c13516aad958d17760efc6a2558d87625632b18d631167d5a0e24b8c5cac97521c09691bcac0f0594a64556b8d0255aa22ac0ed08a957fe3a28e6681d70f6c07580a1040d34961e08d24aafb2bb427a8c54aa1f0594274544b8e86512aa7bc42d0ada1182a76c5430a12130a6a3cd470a8553561fd841b29ee160225bc3fb0836059427484b70b0150a61c4942904ed115622a91a2a997118c9f14b61892e2d828f0c4ef06e6056c8f084dca9931a0427454bb84f20abaa56c7590baa443aa49c6e7247f48fc32354878d1a53b2a1cc4152d3d0dfe0bb837e84e309c493e54338bfe143c22f53df85ea0c1c1858ff6a66b4cd49eac2f3060a433a99ad01505da3ff23c8c1590f22496a966c3b125994ca60c483b903714b7629494ba9767099ca644b9b97362efc5e68bb29de3035c0e94e1d9c3a01c2736c2f52809387677883d707b25014172830b05ea38749bb8e6ca40f181c23851e38a8e4cd28e0d33305c546de2b386249ff3581cabe451b898e4ca42614199833212cc28d4ef9854a482a77bc3d102b21e52775d49316a53b660fa83a89d9b1ccc0c5852926953b0e343834706920b3c1c24ebf88c6123a75cc6cf2a1d3ad636592409d1718ac11e8e8b05353ac63df829a9d5b1d14b5a4e9f832a14e49038e91851a074a745d5b506551ebe3d787d69cff0dd49e84e6786f21a0c35843cb8b220f2a72bd3fb2d3d23d647a88f30051385e0be821526bd384e08d96829c071c7cb1a83469bf317dc22f4ccba9aa081a057cccb015d3796114828e9bbb11b4b2784749b9f3fe486b82f3203d30462cb858b22011b7601b8239173a02b22f7c599078e18922f5ce17016510fe1b794ac87bf2dc41b68d74879700dc8db43c78ada15942ea4321a26211e489b431f8ae615ac2ea42e78af215ac31242c38452592a138d1bd232d090e957921f27a108c61ec8163299606a6341834482330b341a04117a6860732038ce9105ce0b941eb83db00e2395ca118289050e3ab475f8df90bca164496e86e11d8501c676180710712399c745803707b20f5c9f28eb105ce0b9443a87a30ef64704709830f1cfe380c75a407185ce0f5c1ec80711cce4f947458eb1006e046418781171c263b0c3d1877b238104661ec83d700e2399c9f28eb11d1600dc6f282e705ca095c1e58e7f04b208c43cd87a30f4220443b587e504e209dc14a82930bde0b0c1218321063e) (ReplayFast.packedGroup 6 0x1cc411580250ad615cc11480130b7617544a788b912b2230c10b88cd1e6e181c14780a701ae22f40a8818b27be4d8279bd23f27013c0e4ae8cbf09363c0c79b852f11993cde2b582270ae63c9c2ea894f12b22e9a781c5230a5622f44668ef181ae3a5e1109340997f22fc24d893a996b148c29289391266065477849f18c0e3a5a4f5c3790f6927461138229133b096c81a495d8036004c03c4959845608a446183b70782231c4b288bc92af08ac1148cbe92ab15ac2b989531e8e0de42ea4953844e58024a8c53b0df9253e115837b0621252e2be822b0ad615e41138573290e252c1bb8904929708ac11394870afa15ac2bc85730f6a24124a4c01b0ad6089c2b980132cda17547a0432387260c8c192923c919f19c41a448c991d613c44ce42c39192231c1d888bc82f725240bd82c3119e05ec16188d5092e2742467c49b092a233a4a4c2b302f5251e82d825d223521e6aed8879290525167cd8f02928707f415742c381e618ec16149278a7a0534263490d832a3772470c25d1f890ffe035817c82f705ec1ff890d09b6253a460d14905ea43221ffc17b13ca251c4f8894912ae1cf4115820f11820ec418b831102620d2c1ff48c19286230409d88e0918305ec4f2894713e225244a183bb041e255c39e892707ff0f943f9878d252a148c0bd8f750df905ee4f8894912ba2304486817b1286409c3f987eb0f1a1f744a289550f0e251c9e183ff02620bdc4f5494593e225240c585290a4223820bdc95d118224341158945062e05ec188494593e225241158227069623841b88357128a2562460c22b11820d2c49383111285249e4f88927129123064ae8957196a250c4f889491ff2251c1d994831e6e3fe44a386bd13e225241d9873d0fde1fb43c0887f0dd21bb4332852312b214944aa894f032a035c9e681d5231a23044708131093215dc4a8894b2d56254a65ac22b196925163da8944a04f27c44a4939911c13fe6115822912c9249e1b089269bcb188c06b8de49eeb188c4a74f4180f2580279bc2290c0e0a3c06b894e9daf08ac2b585730baa432a65fcf3707123d0265ac14d062d27c615b88c10936255a4f5c22b266923f6836825b1ec51e1e0cf88fc87ff0efc295821107fe1904720894712aa060c47e417b8a560844098822902f6212c3c3894929821fcc3c683ff0c82251ca3889548f0f08441bd895923e623820bdc2110fea1e1ca61894906ea0dec4a2895911c2056427a817a93cb08ac1148fe08c6b18d415749e186ea390a4edc20b278614ac3f09355108e05d445d49d78e2e1c3cb7f83a893a700547fc49cfa5ce019c13449c982b21e043ea817b24b6270609893b8936318ecaa949a3802a1c5cb2f8e62904b59ac41284dc8aef13c42bb4983839625ae04c930492b7168c2c58ed6924719fc2dc491b877a2f92483c543098d240e1dc8cbe91fb08ac11486d507590836107820d119123e629586ec91ef166431248f1a006190c80248e98e8a390a46ec3bf2505232e341834691771cc42a848a98e2e1be2416c2152bc5207609d95e88da314ec262449383fa124a2bdc3b50a4e4e922bbc15b11f115c61b3837312dd15a6295928287ff0ee494943fd83d60eaa1f8c0d703a9005600a83f087f7501487f432d869e54ea00ac0152a950b261df8ecc804f194c1644023905a100a00ac02700460052013c015004e126c27888ba804f005427889a3092a23da00ac01507f6540438f83fd07fe139c0fe84932dea009c27a89d3092a27aa013c8f7092a240a00accb51236009c291832d119615a44f0853b002915a615d857b0ad215dc2b883bf115225ac40e813b27324d2436848a9877e0ffc261831102620d2c3689349298514861df938326924e62196c2b70a4226c2013c32d004e237427888a891c75a9490448a991ee22a447848dd939e26c4454c9a30a430fec93c8432804f0cb424a89db004713c4481401d8fe64bb200ac521004e0074011801511e9148627889c0865b0fec1fe83ff275e540427396f50ce21c3c38b871f02a607d40f681fd0a42124c45488e9065a1f643e887eb11ba241c4f289d311c6248c105818b27ea256cb7994c313e214ec4e448e3adea14f44e448dd87f60ffc9d796f52a021c3c27381ed1152009c00e8023002a13d447188dd0a7a23d2471c4f507f60ffc27381fd07fa540438f849311ee07d438b852111fa19c40a988e9065a1f443f587d90422062c9fa88e3011e5bca474c3fb07fe5bd49d788e909ea260a454c34b1151263e34186ac8da30ff41ff92951ede263c36889d69edf083c0c581b69db31aec39986ea9d9702342f882768f6702342f882770f6638b265ac53d13812efea0290d6939b1f7c9e149c3a496100a4d7c1fb0e511ed634183428593046c1c482c90f6a490a407c479281a203ca2849698b2616348b0496583260e92477c597281922a690488ee8aff0c1c1829028888332d45df43f187e211048938e2d10061e9445483ff22864bec2bf48a9a24e38b440187a5287e1fe43a583ff07f644c4013801d004615c400a88a922860c0444282f521da431ca2684bd0a7e419447a8523139a4aac8f648a9a28615fe0138015110a0544807444187e21104013801502a24a2a222c7312a8911061fe84450882455471688030f4a50fc183916a888b0ffc8ac8e2d10061e94a1f830722d9))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc46c817b03464f4c10686ef03c606240c38185130e24ac45992ed0a564a0c3f987eb0fda1e34101887f0f0e1c1c35c829f053a08f411f827712ea1ee44a58757045a25823c3c733045608a47ba86eb0c0e0a3c05381bb02621e1a377c8d9027e068c9e9820d04521bbc3f087f311364bb449689870f6e1af49e18731042214ac3c588f90dd621043038551051e1f2417a89628f9305ec113894b12ee08f4830906708ca265a377c8d9027e068c9e9820d0f1a1bbc3ee87eb112a4bb43dbc229130e1af439893bd13e223e2377c7e90f1a236409f81a327a608340bd82910ad615e411382290dde22d4496898727864c8c29593bd04da39048fe80a7006a04444cf828f057218944d080f7092a50ac4cc8765088e1d2411f90608ddf1e34115822925da1fb443f85550a564ef472080a702620a3c30386ef0f0f0c5c9ef89608aab14ac1f145078e5e3cda282c17b052208a476d828e87c74bb43f6887f0e66062411496dd13e24d2a106c8d9027e068c9e98995041a062446c89a9041e25040bd822907c61cfc941934b014e0a3c30389ed0c5657544dd85bb0b8a27bc48484f12d2a277a106c52713ce272c10683e393aa12544f6420d888e152c89b413f91b208ac1148787074e0e944ac86b50306064c09f89a9128226144f3892506aa08341f185270a090f8e41c87f5249d08360bd813f128225644c2823d11b226a41158229074a064c492878713ce0e1c1f1828f0aaa0eec293820d070e141c77b4555844e08a481a906b0a0f490c2c8881123510f8e1c3813f128225644c28229087a05ec11e88d9044e0a341f190351f223e6492143e3827e25044ac8985045608a41d28193124a0a3421e817b047a23644d4822707760f8c7c58ecb0ed61e8ca1f903687c704fc46c8387128225644c2828d087a05ec11e822724861ee43b583e31d963e721f1c387248620443cd87b70f9204fc4a08959130a0a340bd823d0456089c43a91a1006e3e3209fc22b04520e940c9818312b223640bd83e31d9a3c0c11e813f1226141c2aa828d045608a41d2819311b2244c21e83bd0f0e0e1c7fc8f951dee150cae588a5092e22f27cac227041a1b8484345558f0e155448e450791b208ac11483a503260f8c76689591e0604fc489817b0f0e247411e8183074e1ad41c38507087a15562928849297e4b8a283c22b044e08a42838f8d1f163e543db88110f921e6c7ce91a110e9141e48983bd02f62474115822704523e6401b90272072411404592570aaa18b4a2086dd0a0e228c3e18838a04f00dc11382292486023481b9403287d3fe6292891c9f331ee43b58ecb806e3fe275dc0391c6904fe0bd88d9045608a41d2819307c63b344ac8f03047a0e9c35a8787070e0efc1e0899f0a5204fc75d828f1d963e641e08227204e3e54408879b287e3e4a813c3bf078205ec01b8ff913421dac315872f0f463a8c43a94929f2b089c1148f8b24863e527fcc17b0522089c11482b901ee50ac058808d20713e6600a857d0ad615e42b996a69d9708a41df8787133e14a41e0817b04560e940c98ecd12b23c0c11e8387044e40ec7cc808b006e3fe43cd87a310221dac765925723fa18b441a87bf114602c27fcc227287e41d275dc28d041b1e1c1c38227045240fc8428ebb20fa490c408879b287e41e209fc78711b20efc4cf8529078225641158229074a064c7818607051e3bdc09f820d019e265a77bc2270452501481b4ebb802a15f42b585790ae63aea09fc0150bce08a4303828f014e1e1c1c3857d045615ac2bc82270ae6164409f9049208650fc3cd88112486411475dc465261d04fe3c388d9133e08ac11483a503060e9c35a838702f63aec28188390f1e06d4a22803b0222037c11c8ef7027d3aee3298ebb28813c0e4bb83bf121d3b3649683bf12150f8e46c817b1d9a0f8c11e8f029d9b08ac11483a503260e9c35a89590f0e25dc4be8ecd121d0f8e113895911b23c0c1f182e5069e0df48274f03845608a41d28193074e1ad43c3892d1272242c766c20f0a523b344f8932087c723641c38787045608a41d28193044e40d40c1817b1e06244c48e873306aa0f8c3f987eb0fd2080c42b8525114a4b8a781c227045240d411583a70d6a0e1c46c8f0320d614ac8338f75132e118c830905f248648cca1f4f75841e4c82781c52b11b21e1c1158229074a181c14780a703063c0c4cf87332ca53c0e46c822b04520e9c1d28607051e029c0fb871902f63b347818789040620bc42b91fd133210f48d14f03814e060c0dc820b11d5236615b88d893d70af4820495d8456089c4f549598456089c11483a7074a1c5ca6d495583da482246cc95511b2126c4f64955997e2574113895911aa086c7ba89e30f0e264c4aa831f12a63c0c37283b90a463df448f828d1d2d2556115894f11fe25b40358367076e3cec4aa82bd12fd3dd610d817b01ba08ac2b582270ae6149478185d5129e23fc4b6806b06ce3dd478f87b5047a25fa7bac96d11fe15cc2b585d502f60f4c115802500260de40ec897f026205440ac93891ff206344c94f038e6208ac113822912a63ca4781896d076e0f044c98965123d3c0e1a5894f06ea27a447f897f09ea2724a944959997e25740bd822709363c0c4698f7512a63ca44ac8375129e231446b88b91f3708f42e288aa9eeb149435d817b0c56) (ReplayFast.packedGroup 6 0x188c4578851219a19dc3cbc59123ad1d3e96387eb0fba05ec122823d027e0e6435f874f0c4624ca3a7c22b027e1b6486685911162475a2e1c17b047a170a191c17b047a24b2149c17b05260a541e98391057a167c19146ef843a086c1088913056e22f22cfc73f0e6e1cec4d089e9129e25b20dcc22b045204fc7f081b903060774311828f019e167c48888bd031a125c48e92df122d167e0c1822b045204fc7f081890316231c4c8849725be26320eec22b045204fc7f0898b031224520dcc6ef09f21bbc2cf817b07c606e496387f30f1a1fac39f829301be038406e81dd0366089c1f1817b052608ac8208297290e08a409f8fe107a60a4401285730026262c4df839310a219c4339952f138e0ddc0a888f312ce04ec7ee41b3844e08ac820813f0db208a4311828f20d6029c06785e70b2206cc4568613022200ec8e3874e83731bbc0bd82910f2e06e415c47b98a461bf20dcc6ef0456089c09f817b07a606e43118997043a4b1c3f981e902a60d041a4870f0e2e1a0c3dc85230df11ee6941894b070906e6377813f02f60f4c115856b044e15cc114828f014e041cb0085d50d061f241a486fd02a6148c3ad87890fd606e496389128f2f04fc10689328ddf006c009895d056e01e418f8953197d1bb611583108ac3149c90243e387c615842e1c93b056e126c45f456187c608ac114813f1fc20adc2b085bd9326126c46345618036004c03c817b0ad6089c2b982290b7a3c74798823d04ba09644ab8f2f0baa0de44a785608b7b05ec115856b044e15cc11489d1207a17544a7895d0ac208f481882bd118601ac4724561921e0ed44af43e387c613e627c899687c70f8c2b083b10b3f13e448a4561845208ac8468227206a05ec148856b0ae60ae427c893313a2097479890a9020e17547d086912156155601b850585ea4fba27cc20d027d0f8e1158229027e3f844c5820d8c4614120f3c52927050616339815b247904fe0c2813f11b205ec2aa81e7125a250449588750e66141435e893b0c0e18ac1f192ed041e08343f587ed2baa1f749ed887f0b3e1ba42c3879687c7250446c892d0dda0874990420d8a520f8a0f3c6ef0aaa061409f88d9041a068c9e987b907ee05ec28286071166261c4d086bd031218ac39788b509f214a4424938103ce170c2de889b112a17c43f487dd0a064f0c32984950ac2204c7bd48b581ee14ac108919325fe4c049fc80351c02205a459c5050c0e22ca3cbc3f70d7a4f0c99186e90c9a17c43cb93f891674bb43f6887f0e6608a447c852b0d761af44c98991092a229429790a68f73236409f820d03464f4c3778555030a10f40bd82271352083c28289ed0c0e18acaea85bb1376242424a89d52ae658f420a84f113bd08363778555030a10f4067820d13362492106c5550dde033c09f88d9041a4f4c3dc8987076e56bc4b147b9877a0ecc459420d8aaa1bbc0678185087a04fc46c85050c0e1ee435c820d130e264435d821d116a4c82106c6b90a0a181c10685bb08da148c42487332b7a4b1a424c17b1342267c3158506841b006c11380132c0201fc10687c9843a085c475420d8d7a141430387c913421cbc10693cf092a226c4cc88472ae622ec20a88c88f93141430393210a4611b23dcc8d90a0a181c0bd82271226244448f86bd0c5608743e493208aab155446c89968aab04fc46c817b05220ae4114856b0af2189414780cb11b24f4c4e5898b0aaa24520c2c13f030a1ee446c93d302f60a442b585790452212429182b901965ae414781950c4a22d41d983af2b5e25ca45ac9950a4a2642424c7b910ea23640bd8291057223649e9856b0af208a4065828f0c4a1ae44248995077a22cead7896090930ecc1d789e7109225ca43ac941076624aa424c73f043a0ecc36192f9107220bc3fa883f109215444a589848f7323649e9856b0af208a44d48987076e258c3dc828f2b5e189235cc1950a6e5ae20c2c185027e236435c89a91226261c43a820d82f60a442918525133e265c0ca820c90eb23644d487310d7a05ec14882290f720a3c30393cf11361fa497c899f032a14ccb5c82b88f73035c4cb46b9830a04fc35c8995124a21d43dc92c70fe221cc10e894102f608a414788b313da18ac303856b044e27b4a6595d504ba4182459c229051e181c4a0817b044e419c853829504ba576c4f64875a58e1fac10e894102f6089c11485231166029c147860710ea27b2459c73f02f60f4c115822704521ee48c68f911f423ea411e82950726261446788508f73035c4e546b991b2061496387f30fda1dd443f86b90dda1ee405388b301ae032c0bd802500360084009821d119a0374080806b11e922ce48a80cf117a126c48f47b991b2061496387ed10fe1ae4376817b044e08a414786070f72087448f88758c561f26aea85bb0a9658f23dcc8d9030a4b1c3f6887f0d721bb429187ef0f5a08ac113918d03aa1bbcb5c87b906820d24341814d07091ee60ca80f702f6089c3dc87c9047a3e4401b89cf20be162c2f547c98a4a25f23dcc36d06aa239a377c8d90f0d1bb60bd8291121632d410f82b88d731ccc0c2813f11b21ae437682290c0e0a3c37787b78f0e033c48a478782f60a4415c475784b64182377c2290c0e0a3c0bd829101960ae235cc8d902f60a4435d86bd132224440ca898b0a6e08369e682b8830b)) (q (ReplayFast.packedGroup 6 0x14bc28c42bf8c66115214bc1211bd105ee00a829102f64a6a14ad59f098d0a4e1dc92fe84df15f425a426d8a5253d2122c03726e50836900969e837b08540de41db878254b20c7c2672a25057e2b7950482bb099c8f2413f841647ca08dc3af179903860c7959481bf03c4acd40ad841a24cc09f80df02be076ca3580cb04de03dc0ae80e1034605ec2be822b004a089c114811b206a41047c8826d006e02b43b287c5048a521c14984b9063e418c70982f529650916106826f12f5046e0bd823f01be057c0658229051e181c09f81db28d609bc12280f702ba03840d1857d04560094113825904ba0a54a43829309720c7c76b913d21523f141fc811b04da00dca13429582f625dc4bf862b10f10a4e06f813f0456089c34183490a7e4632137c15d02f609bc136815f01ee038406f81a30456089c0658293047a41047c882bd0dba16548364293841a24ca137c24502be057407080df027e05ec1e9822b044e08a481a908d047a0c9418e892d1276520c0ed862b0e7a1faca3588510d8624e2122c2b702bf057c06f878702ba03840bd822b044e24ec4a4896d04de09144bf426f82be24ec3c380e101be006c11380131d5a0c7c7a0415f8936057406f813f0f0e08843a18e9f11a61b0c46a80e102f608ac11388bf1292057c46188c5048b08f44f5420d81be379409f40e181c2076c09f822901be032c1478623056e08ac7f0899713160ebc4b382d503ba271424a89bc83bb03a48d141db802a04fc11480df01960a3c311857d0ad615e42b9918b261e06ce29c96b8830b01ac08040e181c205761158229027e3f8406f84db1315038609f80df0f0e5bf41a5874304423a7c00d801302ba27844a78079063e136c0708185118a239c49481b3130106160bd862b07a6061445f893f1272237c06e87350cea06343618213293106160bd862b07a608f40c288d31172235c3618e38830b05ec11e862b11461efc4e3817b0c560f4c39a8675041a0e2c38540e18036004c03c817b07a6235449d89e311fe25fc4f480dd031a084c3c8838901c1057609f80df0f0e5bf41a5874304423a7c0bd83d30456089c0ee815d11aa24ec4f180dd031a06144bf94871d5a27644f488ff09e6056c109806b261906160bd822b044e06120aec787027e037c3a182211d3e07740bd822b044e057445f88d30d86057c4628185857a08f4183904c82bf037c09f817b0c565bf41a583d30456089ca438ead11a2235c45c84f30ce61cd42e2946e82bb037c09f878704421d0c74f81dd09b605740af8691063e25ec39a817b01ba18ac1e9822b0036089c009948700f2076c10981b3127224dc0c686c30309076e012801b0042004c47a415f938e037c09f874304423a7c0ae8ead12f5057600a817b01ba15f42b9856b0af24c3c09f80df2dfa0d2c15e81db12660af40bd83d30456089c114823d240640c482287bd0f8209bc136838d045e08b41fb87d503d20cac0af815d0cf219dc93441db82f6037409f80df2dfa0d2c0ed821311be08f490195b50651083633a820d02f61b0c1c78e8b1271083633a873502f618ac1e9889f0fb61f0c8cf893283bb04fc06f84db12cd06e61af89c9108506ce03585c512ad03860bd8227045208f40358f1c81bf06cc15b80e101be0f8c1158229027e3f840bd82270372126c46388bd119a22fc1c483b50c4608f4461904b129e190c46b88ab117106e637781b3056e038406f83e3045608a409f8fe102f60f4c4c9891f11aa0e341c483b501ba25b44a789e90f2223fa0d9c4f901be08ac114813f1fc206cc1478623122a0ec44c541b3845608a409f8fe101be1edc1d889930366126c16141b3845608a409f8fe1019e262a070c0e101be08ac114813f1fc206cc0dc899312fe26841da896d06ea1bb20dcc0e109f203840d980df045608a409f8fe1056e06e424d88c48373006c113801312ba01e418f849b118e22fc1da8f2906ea230a0d9c22b044e244c487891f12ba0adca43873b1216236c49088bd2df22462070c0df045608a409f8fe107ba038448f81b3051e126c48a80cf058506ce311891481c308ac114813f1fc2037c1d8897501c2188c4c540e1845608a409f8fe101be0ec41dd896112960a3c3dc899307ba08ac113849b1c3e0b0c1a581070f6a24ac18f8f2881bf06e406f80e1027e08344bd40e1856e231424d897e81bf1bbc1f1822b045204fc7f081dd12220a4c06f8987056e16f206fc22b045204fc7f0817b01be08f449540df845608a409f8fe102f64b1c12287f31316078c06e80e101be1e340d94293845608a409f8fe102f618ac4c941dd8dde0f8c0bd83d30456089c0ee904107220af4149862b052e0a5496387f303d2056447f42958036004c4d0896d056e253c49d831f00f2254a149c22b044e077482082bd07c60e4c1c8817b04de1bbc1e98293052a0a7c2cf87c10f7e07a4193870a852b04fc0bd80dd052a188c4cb82b711990a56113813f0db241ac2c8861310d21e94a1f905e852708ac11381dd20820afc16083e307260e440bd826d04de0f4c39f92c7048a1fcc3f580dd01c21e344288679052641ac2c886ef07c604fc36c91d7115e06cc45b4293844e04fc311828d1f2200dc45b8768848b4b1c3dd829e83bb0f8c0bd826f0dde04fc36c83d304560a5412282930b860c8c39f92c70fd61d3c0ee8189072a) (q (ReplayFast.packedGroup 6 0x48426282e505be0df42b782b104a2242648f95e0920b216c732830b1c220484172809701fe00146fb81cb2a39101e1989267080e4dda42ec85d1dd20c1c74c485d812e03fc24f84bb121d13162628e8d060e39f242dc2bb12711bee0069368898b0d2c262836706c20da439087130d5a1c4c0f9920916811316180825fabc23b12088c04503962c5a04bc523097a025c088948b22f5025e08886fb09023a1c29180971d1a3a0448286491215025e48481110df61204743896f0b16154c29182010a8e2414262856f0c9253e49d4885b04be025c94f825490b71bec240858b10ba216c400886b0802501c76249378a5614945d146fb8a46131c4a489371e3215bc39081110e261ab437d8523248a11aa4a4c9371e3215d470c86fb0a4611d449b8f190ade1c8408887130d5a491240fc5ab0859132e2658755103e32aa4a0cc0b092a303248cc91906ce0d8459b491995d60d8c61749098e42044438986ac8467010c0a841118222151c2a4927d046610cc2918111098e24142b7928d05664bca119c2330e26151c39089090d5225049d489189283148c38d87130a8a1be4ab349399dca39e41768ea6921304442d685d70a46159c482423392721b644a082330a8e1524088927d0a462414484856f248a10c24a0c5470a92044493e87130e421aa41bb92b9086624e436c82338a46131c0a68232927f16b42eb493b923a2d4249cc93b026224e249dc2e51276501470a493b9276148c5b781110e3607ec2a2814d061e2b641d48d41120a15bc2b38233128224fc7798eb71cde584411b49418a8e152493e837b06ea49d493f8436927f151c2788bed076235ba49dc2e5280a3a4a49cc5230a8e1514ab283169213148c4848ee0926f148c25e4931a91a1182496c547275124ae2a385492d6d24a615782b8924b0974af0491f9c76096c6ed4141807a270c0a04755899647b2262c523120a1924779890b1d6d08ce6f985270a4a2f62088c4c5022208cc2cc86fb0a46080439080cf056e1d541a489050ade19242ea869106fa0b94a028ec51bf6244601b93ec8eab148ca4744c5846604442cc921d098a1d542058523120a10cc2b785d6898b1bec29185450a92010c2628078921f15142a3890f28f2244470d47558eaa3b4c7558523097a522c7368e6a8eab08cc08886fb0a4615142a485ab245e131600b828d1bb908de2ca82f52c0908ce11985230df611d448285751c3108ce37d852308d504462408e4d0b16097411981310076044429184c52916243ca1882371d8a3b0473487a10dbe19343aa41119c9a0a3408842338902162c726825d04664f5c74942339bfe148c48f823327ae3b12119c30728623b0411987a10f3e21ac8e3866d8cda157c8ed41118902162c291825d124a3b146fd8005035a04c418584c51be2522c08849258902162c9eb4921944e149451148eb91d62f6248fc6e31dc124762788d969217164ca4048c7842a231a484c6df0dc63a9237dc5450df6242c48446fb923a1c6c38985230df607cc0fd8e90923b148c0fd85450a92245cb5c8aa524a1246674e83071de5245e4898be50a4a2f7a489c5270a5636c2488c30b1dd1243e6f18e2b05ea383a485c49517c2149c6d749098a8a15246d1852717b52416b6084c68223044473448ff8c961934759948b1cd123d628796d491d755ec5e048e7a7662b3c1d98ad091cb0ecc8ff48df86ea275caa683450e1a255246dc74512aa06a230ec6170c3a1f6a46cc0411979235e10b813b0a564e149c148d5a43e4aba469cd8d09ea2d1a41ec83d16c613bc5af483d89e220f2468cd8709e22d1a43ec64d0b1a1b842f3866d10fa20443e29428919f165c77f48cdac0638b2464d47105c515ce2b9816509cd230e34086ac8f4f156c3cd879d0f4e1d349c3831b1185231e0ad917e83cf062c0f348ad8a5222b2462c4ab09cd230e71885cc916f14dc0ca88b680c3018479f48bf8ba2173c2c046d5833e1b54a8d48bd896212f245cc6ff039d22de10f9290916b0b848bd48b381e200a22eed3630bb922c6255938b0a625492457c18b077e4adc456883902ea4a3a456c18b256e52fca614867a43e123cb3d457389ca4abc34282de80cb15cc2d685ab00ca00a2410c82110cd22ae35d852510a220fc45d489785f208ca413c5af2c99135e26b882709fd005600a96c690f30054ad44865802a2192366c0150d99115e00a845690eb0054b4e4869802a5a8a08bc015022d218600a92ba8ea700543a94849802a4d0a409c0152c8d203e00a965e8fb70054b3747c9802a4c423e1c0152a211ee600a8ec88f6f00545334791802a46e23c3c01527891da600a93b481a70054069474f802a49622eec0150bb91bfe00a8cea8ddf005498546ed802a1bfa363c015112d19e600a92308cef00543634613802a46622e1c015233500a600a80288b0300542c045bd8a7a25c22cfc683294d15ae589896e8a73118ca3a45198cb6142c25c44f98afa15ac2bc8573120912d643085c688ab00d4b31444180d63c7a012c22b044e0ddc3da4013804a006c010801311ea13c44df43f9936a26b21f1c25d20050e562c791ac87273e3c12e8fb6872307e44d7438f842224c21c6c58f101d0e2e1ee8440865703a4b7143278d9256fa0afc67d02bd0c9601f970686470ddcb76411982c6046218ec67d1cc50b0e39f95268583) (ReplayFast.packedGroup 6 0x372e48f84c2816f02dc33540d381ca034a5f7cdcb0a5614945f74df78b5659e26f9c72303fe13aa655c14700511f2e3e58caa9be31c5c6f84d738fb61aa25e3c52b178d347e6b993cf1a3d1d4e05c87529be318146614defa9422d326f4c94f0dad379e27881da997b005c65e4de58896468a6f1c0050855377e4b9824e9bb7087c0e74db1998619aa355c3770d5533ae1ed866b0d1a33aa6d1c68306ee5afa6c6c7411211307e1ab8c1e9b0f1de412a457383ae15ca6b7c5f50d9e16026a6d1e30d1216026a0c6d70cd53436369858099d70f6c413921a99cb11bc29b948499b31424a424535a90a14d423a4ccb9f6a1a4c7db482390460d7c6794cc38d161a1c2c04cbf8bfe19aa65ec01f02d932d6923866a9883233c8c84c0b815a19dc5b74bdf97be302c8a68697227d302e34a869922852fb63ed86aa97bf43d4878869321d92f365b787172d7d2e8e11d8257119e0cfc4a7858096df1d0437b4b5f8e7e06f25a3cf4f07092c4e1688028959f05b41034a67a1ea0c2c7ff4a238fb619e24f8cec3070527be2c4945493db54d43c849eb824200a24f4c1090206081a0f0c6bb1176210c41f8829105e13640f0850293cf062c35d936093c7014ca7249e18ef61e8a4efd6e512dd2766050820693af1f6c4eac2d50cf127460528028939f0a043024995932a4f923bdc0350ef61dac95a49cb824a05b22e9c8cb068e16a42e949c98b22165481749c78b86139a4e2c03728ad02f605e802893870e7414749bf8616450a4dec8cf05bd26ee04581f28e2b1c5439186ac936b0c1c17690dc935f023436e4555a2863f042aa90c6935b145c4d4c5ff08c1268611e873306aa267eae283e8933728cc24b8c408f170d5411e878a93331b3428f43a387460a124cbc6c9034102de36680b6932b4b54a3c49938f0e00a425c80bd132321a44c6c44d0149262e66484951985261e295852517a926160cd8981832e00a24bfc0a108bd237e2cc94ca90470d5c1b88d0c825f058c09747cd8f0e04323c5c2692a92493a03ed69f00f90e6e6238a332d3e57ca0aac8750d4504ce16588de809f1b0c10884f52b5620fc417920507ee062c28188410f161f7442187d5079e1cdc71b8e4107360e64a329383011a04e40998155195646ec411804f0f9a4ec4709497da50217e4237497b895614bc9e449778e9e25d60bd82ae92e7017c02d820692db07dc90b918b0c661242431c03310c50bde17b8e2e92cf010c39049638d961be24b0c4f50e6e533c8d796ce92bf027c103495d8b8a0dcc34f4959841e0d8ca5c495784424a92363c6c711ed255610388490e410186346816b294e592c01487870336081a002c00500c1254e0028cbc91b3001446c4827800a209a45cc005117103ae00280ea929f0014b68494b800a5b9a4a4c005199524e600291c08c73001431c4231800a08c2276c00509d924b60028ed092570014aa8491f800a59d2487c0052c352426002967e920b001477648ff800a4a8a467c0052665216e002937a824f001409346ff800a1bfa41ec00519c9203600292708ef3001493946ed800a1bb2394c005245519e600286788e4300148d54713800a45d2335c0050e51081e0028206816f0014b3a80b68caf1f6c3564553808220322a4c005037e46aa001c009000602c22a3c56f0cae4bcc1a444c58c86473a089c3710225001626280048a8b1d2c3fc840489a7015c9784005800a3ada12fd24d1d4507ce94e8037249903fe0ad93172b55025e2b785670bad001676288ff03e6001404b80ff0e261c842a4825f0d221aa4a318eab0a8a125423c8eaf2912381472c8ec10b1a179c26945458a9207cc38987210d52518c75586ad0d223b1447f80050a8a0ddc95c8e3f0822202c43585950cd5151600285470a922c442788cd884bf151c12f84952961101ea08946d2b41097e2a38549107907ce12f81f304c600142a281772c3e3b140f98263000a587c2ca93cb080e01343bc454583e6098c002961f1d6d116e32588ce83e707cc22d44818f3a1d34754445b88b61e8c75b8005287d116e6f380311002100c75b41f383e6097e2628dde83e7116c2a2800503e638944b74201856209420fdc4330b5617520f9c25f03e6001401881fb0902154c3498267282507ee42d85470a8a0c3c00294e704b607ec1ba8201280a38fa100c2b124cd07ee2a382010e4215241c181fb06912176150828e90b7130c04b80ff0976522c18b471b8ace17522a2c691000a00c422d84c511fe4fb222dc005280a3b120f9c7130e4207cc354892c83e707cc22d42059a9a13c459b41f3814e08142a381f301fa043454e84f11401116e42d871b098a11e46fd809701fe15142a4845b1d5d216e2a3854911a11d762788cc48e3724ac75584c5800a5012203c03104b61d7212fc005280a3a020fdd27d08650446a3c84c2800b241475380051de6216c73c885d098a1524762803f04be04446f794631da6100c3fc874b0eaa242c7284111920a3a9c00283051c56216c73c84c505ca1c6c0fd825b080e3942002c30510b639e471582e5012e03fc00281111c0d24161838e9d060e241442d8e650616384442e84c505ca025c07f85491212010ca318b171d2a072c6fb8e93006e100c3fc874b0eaa38ec485c05728d124261838e93060e216c73284c512160cc4484490b860e0c2c708885b1cca)))) (q (q (ReplayFast.packedGroup 6 0x4a4e16a95aca5231864661928f85aa252a60fcc1f19f54a2e1ce8deb05c547f62b685650aea25f221fd6910d450f7e1ef8af523fa30e21efc43f07bd4a062b685650bad49e63808294a4ef57dc61f52738d161a346618449085949c6217969ea4d35a3403c525b8ace54e27c2c03700763e1292cd0d30a0a459a92bc1931f5149363628b6ea4971c5c38686a8a46348c4a115243a8b25abca11523f8e3e1c6433087b88ef706ac3bd51cda39a1042918d6af290933662378cd908e91c6e2b7871a98332bbc60c8357186548be57383b315f148ae28c87289bd3087c0ea81cd03f2252c6f4521d8986131c14a84b90a6223da90bc3bf1a31305e8258c16917b14bc45e8014a2bb50148ae4be997d2125c5124a37946e5a0c24d8a3693c306ac4f052118f72124251acc53093628d2901cc3f1b0617146c0450b8a26142c236520197c212545ed51fd86e231ba5a7cb4f2c5147ee5f085c517c547d616583a923e71c5c73c51f197c236d41df8d5ca36f15d48db4aad94062ab42798aa6a3cb004493b51e39a6e46d42e28c24859b0c5c16682949ff7478c18282ed1ff5478e86582f32021418e2618317025a232425c4f9183da0732262c585098921f6178887c822f02b408b49e5885e3e42363c5f50d8d151e32f85468c1f164430749d393ca274a367c6cf20c5476e10891f492c71d0c4b148db86f2236a4c1c46513053ace32e8eb2a3af10bcb5651c182ca55aa3bcc23b0ef126ce10589b2a37317dcb5a48f98e6223e28d7d6cb255d17ae2c485ea822713cc08951ad8d1a529a487c5f3121d1ede05687b68ed3545c3b451ab9b4e13d45a941c98392070c46c4cf3990a30c411e8cf2a3530dcc54a51a1a38a092ca7f519b860a0c1c8035199a0f610448a95151a15e4554839880722a1464ea389478a31745ac2ba8294a2ff0a04a7f5175a7ca130a8b6c4c3098e14cc25c45118a2211ba8b5c46f08c244de2978474a09747c482550e1a92a3aa286fc36d1619433659b813b178143264ed8b84a14f0dc45bf508786de0db45b150859232301a83fc5430a1a130a3e4d5170f9141f638a8a22a0eb04a41034f9986da239c7cc506385a60e9a82ad4572672474a825cb3906aa2c7a1f2d38f07c941260568786a08f2e0462583bf185d3e862958d84985b4dfc7d04b7d985a2df267dccfb16853e661b68f991669307e60f8af8985b56cc1df83b118592df65c78b7d16fd411676b83a6a07f1ccc98e4f5ba69206ea0aed13f1eb60574898503d8a8612ec692c6cd0cc1240e4818cac8237046c692503ba8463ae494050318b8613a2813c3b11a5d400e8af91631fa2161c36e4ff9a9a22cda7e0c21716713efe6178c83047a33c27d4c09f05093e8668d8bc30772358228cc519098d3e765cf8cb7077e33327ccc3b11c2938c67188b449f2b4d342b04f9189a64f44b56404f8a4e013a6a6cd4d0cd53e363ed8e629f1725cc9054f75a80a449a6f4c1951bd13d3e10783e89e9708f482a4f41a43e10d279fd21f1e513cde364866a9e5f050c0a480289373587413389b89bd307e41c881931bd13c9610f80cd02193c7e9e680cd25cd3c76a028f549e33098c12c8f209e073c0c13282631ebd3c0e87882671e8d17ae01c85ea9da33b4477fc26504b241a277bcf1304b63f72030c3d900c1272e0fa89cb12920c5a779c25d20b53bb6a0291029dd3489c7a44ee59c0253c4014844f0b013b8688782671e953b6ea0290fc9c73098c12c8f249aa708ec128877984ae1de247ac66b123e23d471c48d591aa521a5a7cd53166e0dbc5a74ed785a60b641be4ed3930e2f642938d9a9da3413c12e90f09d9b02b40e981d500862122765ccc31cf13b267ae826722893b160fa80a50c2502be01c80af11dd3aae0fa8eab0cba0d22760c84912913ade6a48d8529c22f3a759c3a102520b8a757c3ab032e26f41d34e6b8b4639aa755c19d03361b5a754c3d90c2600a4103812906913a9e7de8fc908b63efa752d47128e925fe434897e8c63038c3184ea3862e4a941714e9f97022bac62581db180d33ee61e835b19f53a7639892b281a7033410f81f12ba64b9c086890501a53a6e06692e71bb516fe2c485bf0b8d3a6663484f115f12b3e4068ace9d2b10e4aaf49a7934e4c82749c017085938ee61f8e3b191113b627696790b0139ae2c48e6a9d1b15c4746836106d22d02746ce8d12dd38060b28e009d23414412e91009d1b0dcc1b78b0a9d175b846184e8787ae081a740c0291cfb1c4c09384c29cf30d1cb6f834893df00fc2d1825d13dd39be309838291c323847c84e6ba87a171a288c4610a2211d2734c0a110d21182732d661247539662cb8e9a9ca30dcc1b68bca9c9b1074014465189ea1942720c30f0691354e1b9836d1aa5201e2f8809108f2201c3334e3f8096096c6eb4e3b847a33f271cc5ff0dad38c62788d7c9c5f02b40144c4d9c3e32e25fdcc31189a47ec5fd4e2b92de13d45874e25813e00a2621caeb09e2310a70dd3a92abe59eca434e1995c62ba41b28af68a33146426141e18a4a078270ac8e715bd384646783169c1f1974188482396a22cdc56982c916950d66a0c882306b22ce2411c8232829381e0fe91a29c0b29843328abc9c0312bc27344b7a64a12dc99b4dff95d213c461a44b18962150a6fdc6d30d9e22fa686c7350d410eb61d686cf1a19) (ReplayFast.packedGroup 6 0x3840858105020e097c217924b00ee0ddc2cd8059015a0a3c66980290506027c3ed8acf040e106c26f85810cc233ae187870099a71c4c092831688a30c1c17690d684bf038412f837d0d0610bc354845100ee016408580ad020a0acc90f937f2302018414481070696334c26384c30a4647a49818349189a118c7624cd388a201dc12f837d01c2016408580ad020a0acc90f937f010a018408380f70d2210bc1a5896712aa068c3db83330a4614f46268cb50aaa4614b0a8cd1815e508265ac30705da3eb405790d684bf0384056842f04be30b630c929884bf114421780e100ee0ddc085810500b230b4187842f00ee0164082810b185a0b940a6807700b202b408581050e2600a4042842f24960a241d39197020e03dc348824516fa50147e9803704be4962122d405048930b692580ad062e0494014950d22e91146217969123ca016493d8c2d057211441be8cb50ade106c14a4cb58c36188405694d5289246e42474451954a1054228848e9237246c6b083c11785246e1dd891a989b2c3c66884f1189930b6144805924f603842178377232e0ae4a7583172496130c15793e503ee0eaa013d0d122b2455401390ae92ff430c7099124848b508485182451f790cee5de8bca85533e1411c40e1870a0e0c21780590696019c9d880e10552166c056833b020e0414085807705660a3c71288d512fe11bca11927329b925fe16a80ad062e04c438980290146077429ad41d21090cee1c280ad085e166c1c18059057201e493d8041051e09f44bf85810676105c29a846e92ff0b3c18b42a981c210bc9d8838300b20aa407b8107020a042c03b82b3015a0a3c712897f08de48c4a1180a30c263c44014497f870602b41478e2511aa0e14172834b12fe1c4c01480852b1e507461681a3280a400a4bfc11705ca4e3a483ce7d26810aa63a3842f01c24ec41c2838300b202b415c969100f249ec020828f04fa0a8c70882a9067611bc23a8cd3082e18f62cd8580867702b42cd8581082e2a92154c59b235d03869d88385070601641468289015a0aa4082810b00ee038431086230c36330c8d787471d52563c19d81f51d8a4b6c226842d2492209a19dc38319863b0c1a4961319d50386154810b015a0a24146842f27620e14172838300b2038430c861f2c4a330c8d7928f1d9a50749c991e322e1038615482b300ee042c08280ad05120a3421793b1070a0e0c02c87471bc20cec38f85f31d5218f42418ec501c20d24453830f120d0cee6f08077015a33ac46a944903ba17dc9f1897f062e081c1d287130dfe0cec2298cb499d70ccc0928335040e00a44a78eab0cd50aa614493b10706016415c82a90c42186c8d793b5015a0e0c661805924f647940fe927906910aa602c927b057202b414493b1070633ac30c861f198646bc15493b5855e4ece31d957885530ae4154894b098d33ae15c8289051a33ac157863b154933ae6f08747057207dc0f781fd055233ac90d81cd0e2e55c426353b1870a0e0c02c921f056649ecb0553a5a8b2123a712c333024a38941034501831614029ccc4170892160226cce1f0aa2210c3c088292756136459e4f9183ea3e429c7c9070daa30b6a0e8c2d27253bbe7188eeea667131c99984c29ddf35245e78d7b1dde5384b4f82d51b094e262558acea70f0964af05385917e0a0417153818c4625425b0d4b10936101a502ca0509362d829bfc6831d514dee366851c983352a424a8c18a6e70c14a1f52fb87b204949be4df18e3e37c2600c96f25f625bc600835f15c54dbe23b8410a6d32b1424b8dbea6c749243355075805204960929074a6c3137c2184d1786b6345a9a6c041037e07144a953438d9623fa1a6cae5069a2ba26edc1951bb54d066e582948a33146414a925b0e514bee1b992fa9bb714cc6ed4c1386ce304a99cc9f909e2298299bcb1509e2337a952d2a5266d1d763ae8b0ca66f2c3c1b68cb88a37130c263851b0a125232743c129024a3a1c16e533592de301c2e28cc8a667143425c5325a3d212f26d9ccbf08bd2c961a78b24983b15c41a88c1c96372d646d484f31b65114628d84c30aea114425c45ff86ce0d841a78b1a8a8f151c25c45fb8bf617fc39483c6a6472cec24a8b3ea63b1664afe96392d3d4aa613295e0a4e31abcaf69270a54b0d9c1b08b389e6f1d0c79b4cbf8bf632fa86fca2b09363032777cb451b0233045e7873b1ddd3696b1a969e99b71ee4b4f4cd3886253dca24850f104d2a965528aab092e3692667cccf092a334a52fccdb0936125452f495b843e4a920bec17d042e4aa23e3c95b0b161f1a842d5591dd61cfc70b4919a10a246486f8cb69d1b51cc9fd863703b938667468e19262f4c5c1b89532a62f5b3461d53139b1a0df26c3c9091b0d32462788c90992b13c424a8c94a623125459d84f11ac54c3e315953e8cf302b433c530d824608ca985c1212b910186030822b290d2816505849514094c06246848b272e07bc0fe95c0a5ff12c426152fb86ba2c2297cd1e50a7a08ca967c49b092a569454652bb9406126c5ac52b987b21a0c4a74a5d99a6126c52e4de18ac63782276d2cf09d92fb630f8bec9f0b00fc7c252b5a50223da959c74117d936c66f98d4c93a30f646d840e181c221244e852a386da0d54593529ba80a4404349910485170a2c8f6431d863a21e294cc61f1f19)) (q (ReplayFast.packedGroup 6 0x2774a4d9401034a1a0c1bb89070086259c37f91d50382064c99290e0920f018404081a506ee0a24a4d892328e246e4261957323d2241a491c061010206949578377293646e4261957328f2241e981898a834b0a2403080810566042c08389dd293650041a5806706fa4f741728907012e57f498e86a50e521ad449196bb0d46595424f804302a60c5c75188c90d8a593c26385232ad2352c92787ef28361e040bc8b95249e1fcc9d687e9077e06942818d9a9247020498e82e5021604144ee949b159e3acc4d683170262053404082b327ba0a24033956909b2081492787ef28361e0448dcd0102f1241e030808105664f741be82892936500492594eb1246241c34096bb0d46595402181f5062e0eac9f2490786fa01840408289021604144ee949b28020d2c0338acf120e0c3c0a683a7034222f47774907862e1c0499948a1902a352a22ec6cf03410c865be8d450b8a2ef2166d1410c8644fa0e4cd351aba0ecc6da40e1a80a0aa45ce8fd3203639c4046915704ba41ba05bc32109b1018603080e105720b3405b838506fa1a0c8f284310ba2173c22e828f23ca01042a98d9502f6525431a94ff097a130c0e486fa88bb1a9c34180ad04f209f4151892d117e372ca4a927a86434544716857f0ff244c4832832118990b3605b83851236038405685cf00c20ae49cb9691059a516c45e964e859b02dc1c2891b0ba2243c07080ad0b9e1604353806105724e5c14680ef059a107e93d8da10df50b36380930314bd03be23688f7101e1be205bc061016e03bc957838281df02dc07091e52d2202b403083770d025aec35196550572010c02093610ba2173c35380ef051e34ec18b40ef921e551a05bc0b707060b9407091e52d22018415c891b078e1c6c45080ef00820a1c20f82cd22da0362077c2b9272e5a444bc845d01de2ab44838499163525e6b48916a914302dc48d871b078e038415c838323ca0a2490e841fa3ca5a440568043251a0c3c309817b264d03bea0291551fa20f2c8b040b79c4a03848f29691015a0ae405b8741062e49ec07782250dfe268c37c88a112f103be0568da10dfa1be4144861f01de19da05bc0e10572389420f91e52d2202b403084310ba2173c35386a51d4e0c5c021817b1d52053425e9305044a0a3c15180b69d53173c2e89691015a3684982903d051e09f445f4e2581c201847124ea7929e23da712d1e5015a0c3c1bb870108624e148314da786ee493220fc41f061e03848f292789a774e1415188ce883f038418b8d3b00c2107c9a695ae956f4da424a849b156d107e15c927b00a64794b4880ad044a1bfc25e841f0862174435386a5016e1c643a788a12a7934ee03080e1062e34ec6d0c043038e07044a94d3b8572010c8f29691015a08944a9852f034210c46fd88a099ab33547164cb59f560bd47eb4535a2d20bd486a44d9a80a454208bc4951b41038603b8075021604140568d3b0a6a0e141be86831c4a3a9c1038613014614d41be8077015a042c08280751a760e143418e251d4e081c309808502a6136408380f700c20d2c033848d1b4e068c08b813129e6333c65a80e09d4f07d41a482a123d64bca6d3c0751a7604140858077015a14d41be8e2512ce4c0c030848d09b2041c2378cce99a71aa448f88be93974d7c0bc45358216041469d807700ea02b46698029013e081c03084d90696272c1c18e2502d60c5c051810708de04c4082848d00ce14d24e5c0ad19a600a404f820706ee272c0568029050653c445f84309a77136466bc107051d32560a68116960315b493a863489b30a2403b8075015a042c082810709b2045c38980290f6e212403080a5160210c2626c74b08212c0623185f70a7e23da26cc28900c213641c192af16012e56a0291212246417c40390a2960301dc03a80ad020a042c26c838519a60e0c08380610696019c48d9245078e1c6c2cc85a90b5a484490e8131061e0d247628b010a691b760d886dc9603264cb49491b80c210c2483cda71b4213cc5a94815877e34ea33cd02d1fe23e1c40a90228aab18ac3148b9489b30acc03080ad0862243c45f94f10d4a173c2e88077021604141a584d90c4a203c33c87f713aa558c29187012606313226cc0610862134c056890f117e53c432486a50d4e16ec03b80750216041473e80292ad21a4430381070696188c95889ed0cd6241c48f88cf0d6a37ec4b384bd05ca148c23184d90aaa2c0448d9135215644ec403906c96034c44b18491ba642244475344d9aad2351424a96171c3e54fc3158c951601097e48d8cb917420efc66b40e1aab23bac10a963702f1018612f842f01c2018415c924b09b2571c02c8079008249ec754837d0d063c44b4d828e9e23016403c80411f22561c1a44eab940613c455344d9885e0384754806100b201e4020825f057249eca75924b06fa2424395868306960a3c13c9587085e166c15c805900f2010414782a104fa46bc1a4930302a6016403c80410816297423a85232ad2019c261849f09b2334699c849b266d2fee12e907880c30acc90f810b1d520df402c807700c20414083842f01c253ac12f834b015a0a3c9bf826b1c4a0214051846f03ba2fec6689303199d334607b896703461edc2918c4d196a33448c24ea981c2097c02c83771d5249ec02c807900820ae48f2828f062e09e438082e29d53) (q (ReplayFast.packedGroup 6 0x9443bc86cb0476095c128824f1bbe1de400b8019132d42be6018b7907623012842c1f707493a4e9768c329d1b2a5c2958a188d37179c2f290a48607149c97a42eb8e6e1a6a174c2e906060bac7fb42e9a02a0ba4867495fa392184204dc09b12bd378e090892c97570d6c5d5442b8856378c00b81a0857f0afc7494d3d9d1a34f2676d119223e1b8c88b4b1996320db41ad8cec96332ca41aa8b189c8b0e7c722506582d24192837c21b1175383e7078e60a0cb03c4ad14f9dab4a56ec50c428b85163e7281eca3114220efc52050238bce4d12762c1fd1d893fd620d8d6f1a99339667284749fe33fc4237430985e20c247fa5003828a06fc0028028896712cc8f74ff981ae53ca4d7c21b042227ca1a9c353135e30027a6c06b1e993fc689b948496d32da42778b749abf357c27a8b389627543458983a69f0f44041338f489eef576492989091aa53c469f3951c9e0b0b8c9f2950e9ddf3ca461f4ee181a202fc3e4492b92560362761d22f15d13aa63da834c9d1b3a341b691a89d1b27fc1b78a0c9677421c59d4e61862250dc18c435386a6300272bc099050618122ffc0630f910d362ff834d27d538561dd83e48c1b183411a4bbd96fa2d0eaf090ea966b239c27a833a91cf239c70a8b4307622cd219dcbbd067533ee00c84f6983f33ec9518c1e9c8b180436b4425acf6109257ed6c915f938e62d58de29c4b4e5c54d4de99bd23c126f5c2591e4537a61338fb69ba7501488040c9a60e476a05ec0c90179369ea028ee89af338e4afc442799860d1a212d3d1084a109c2d9834681e718ec0794b099dc2099458440f381e60aba69ec9f5147e0dc45184d3b84962e8a69ac3ef03d6498a4b9c0170032588c00244f7802e06844b94023804613da2fcd52f24cd0ff62fc874524124ae41fe893899e316242c7911a99971c0445f4cab96de1c5c9e3466f824a0b8a334d21f0865155e33785570cd1140621e85009943053c6554c1d99963eea609c82f256d2c261318f7695cb14ec263435396122bdc1a98ae496130dac60e434d98260d322ffc5ff19422c2c1aa8b0899430db41ad8ca099471ee40ee4b2192e64bc258dc49516410d468cb94ab2ca90d3e58d8351069e0d9c58e4c4da37a465c27284e70b6a52aa60ac243049e487c12881692cf12e762d585d686a32bac1a88c14964b04a41d54b1b99462c341ad8c0695fb43b41839112955b049417049c384461d1490449af8ae20da459249a9ac4250823f3c7b909151dee3bd87e7078525e624d8a3e86432df46a283210b8a0cea284c4c30a12131a4adcb3509e234f248dcdfb074d0cee19d8d23077235e2145c28b1aaa0f045e0406180c20f641be82e5280a01c2486d24b16dd146e839825d22bd143e14a851a8393259c37f853d1219069623a846f0a1e26a203ecd851a920efc5e74061834a0e141c180610102042c08289dd293650041a581c90262010c18791d5005239bc870948700b23b0c9e0870f0e2e1c7c432807d00ce4ea46a5941b0586385a0e4c1a5070a0c5c1a58061034a0e0c1c2833506660204082810b040e0b3ca7182b3020e526c0e4828f28465584ae5851983ba35ea286cd391ac20ec45f241c9a9c6020408389dd2936072494784c68393181c17280f70e8e130c26391b90a1a148c0d081a31bd256bc31392930b06176c90181c9227226bc7e241c9a4060ca40e48ff9043a54fa194ce1f1a910a2e1de83bb17b106960d2806101020acc0858105020e2774a4d940105160df434183290086259c8ea861310b643841708deb051d0ca6145837d034a018404082b30216041408389dd2936130c28c84ab0b3e23544ad83288a33018404081a5020e2774a4d85190a363a34ab98d7a8a330a548c5851929d615bc72b47af9aee14946b843298666081c4e181a08517069403080810566042c08389dd293650041a5806706ee2c6c14580430dfe00a40fa80592caa3bbca4d940113ba010c01480590102041c098810b05662c6c9c08081020e0a3c1598475226e572c29194852d3e53ac2dd956900ce0b0c194820518860fa43f7878112362bf458e89a116a10ca670f817d166d0a2e0d2806113ba25e4030949b13ba0204083810b056606941bb8b1b020a0a2c26184c70a8641fc9c4428b80c206941bb869106960204ae5843d020e44dc261949b13ba042c1598b1b2ad20b94082940100ce0a3c18b8aad19b2180c15d870128f2203410396a9099201fc0a984df0b0200ac2c1859b0b760ca45ce83e10fde1fcc3d687e90516312c5c092e518890a2e134940504720a2c8904329985e33c47df82690f5e0ca25ced24f0fde1eb46268b9d280a08e47ea87a30ef64072626cc4b077e2e025cec269280a08e43cd87a10e9621ac8f691530dc219ba58dc14d16360a3a556caad051d2c6e0e68aada5160c5a4bccda7062d0696030808102160414a4d81a500b25b5c03f804312f246e42618e8d09be081c0c18aad1bc24ad4a2f94eb03b92ab602c807f0086130c040949b23723a3425684c72dae25e4159921f0512041c07b94010696188429e80152c721084556853d2ad2148c58d898b2836352c9d683e126924e0a58dc53d1f3a352c1dd93ac955b0b941bb82451a964eb41df8d071b1e312c6cf8e61191d25e630f96391cc5248e6e98d92920f362c7228ccc834b0184040810b020a) (ReplayFast.packedGroup 6 0x25ca9c872912965b1436484bd024612e4b2a81fd104f484454d44ed815a5ae40a58848863b02b430c861f08561f6c3a086910c461b6405b8289051a181c1a589a3106e1fdc18e88790a4614fc2dd864908663a848a18a230c4e13b415982b72ba62754a6690452ad20df41a4930b0e02054401588270b2630c4b0a9282904f46d4a9f87b399722f0c1da8d1a8b2723f42c98e9489db188c51a87b3051a0a2405b861f0c3210ac3a08837015a268c3fb853f10f210cc7508a230fb60dec1bb84ed19d6209c11282b922b225cc9d947b3851a0a2405b86d90c3e188c30c842b0e8220dc05689a30fee14c429f88790866450c7508a230f662a927f0c6fb08591ece3248691015a106420a80f30906122415c83eb06f239f452e816d0bda2554103800f005606841c387b3060e3a8c8408eab093636a42788b588f671ecc74ad05f04b63d523d9c5931f9244ec3d990aa9c830ebc5da4d4d816e21c2413cceb2a0d13b630c861f015a0f5c3678fe124c621e418781f5104e13b48314997846a57843cd912b20be55dc7aa4639a752557c21094de8b73188cae891291e6e105c245849101da37e208bc1171b5110ae05b88711c820adc54d8e411d2a0dd415883ed07d602dc43885db051a3a8430c86230c3e02b42dc853f0de2265c2158c3f13724ea4b508d4d095a1ee2215c6f10a7e14c414680b71d42186430f80ad051218e443c86cf19d60c5c0a384bb0856446c33045b9915256e4ae884bd098e44a44cb8f370b72048c48f842109713a5672082b7016e21c454d8e41056202dc43885db0c4647ac61f83811d2a330446489b8a3d70a3405b8ea11c8247ac378853f0a620ac41f683eb10e2186430f80ad0512487c31c887907022744a6f9521091239f421551eb85620fb445495d1097a131c4b18f370246247c25c91ad0701390605b88710bb6188c05691eb1c8237f41c182e522ae131c1878e1b23df480c8b84e41851a574c15986190c3e02b46fe838305aa330c8ab969f098e487c72051eb816e21c4056828905722a6c0799397232e092c19b92e929fa21e28c5d5e1231643928e4d19323d146a66a483bb179d462eaf08450a2ef57847de48a98e1e22a2013cf75280a009a739d1771b0103860708a10943f125450f46398b66209c31c8e72a2db3c242824a819dea2a02840d6971ef2096c8404ebba1be2d86a028b60910338b4176880321223eb43b68eba85e3439475182f122bd164e9b2859311012e762cc8b9c933703cc4cd41c7838e070410346c78b56486c2cc82a724fa450c8d184630d8d458e1828307203d457e79e825b20853c8e791825d1ed1456630f894b2bca584a438c43b24ca10ca409c73510e234320f8d5d303e24b9c10f8813040d09161228f1ca2af0f6430f9290a2ab02942e1515384b63cca8a8d2db0051450e8cb825313a144de47f9244a25302b430f86770df1439686182f5225d2ab632e931a8743081c1d08aaca04f184c1a44245a80a3acc1225019abc244ba4bfc239287625fa80bd54309b93b2676495e122513fb658e806b14dd266eb00899a9fbf409c6aa49ad8e1e26b27e6cf5d27fe44a27d1c30f28f53ace07e8fbc8a8f50b42a3497785a225da751cf6d04b641ea5b0cf6704b641ca4d6c7170e3e3532464d21f066210dcaaf90c691834394460454784a2377c7598778825704acb1640e194820ee451740b78ef6018415883eb2d22479405b90e107b202b414680e1008608cc41e86131b4249840ca84bd235a151a070c0b700c20de415891e50102038426985990e360f1c8d7921c81c3131c2619691237202dc03083790562479404090e10862487c07088c9129f4c0c52e48c987da0f64144828d066a1c048f4894f12ae51c425c85430c3e46ba070c431098e130c05686210c3614bca6a94792606437c2b580e12c79201e95e8060816f02dc3bdc2b700c1117622e84b8816f02dc89882e5015a0a2403080812d220f541f583ed05624f743bd804324f620f402c805308621664922890f0e3623fc0aa9211135a13623bdc06107d6479404080b70ef602b4144828d062e130c263870127ca418c75188c90a8621e493181f5250d1dee03082b127ba0f74b4891e5010202dc144828d0c42186c3bd44d996c213623bdc2e5062e130c8dc927929fe4f9420d8387172a50147d1880703561dea403cfdf1fda406440390169f473f347c98fcb100e3e8a898c37b00c1296e48788f692b7332424d8a5a81c30a34a0280e10b2a4a1205ace35016a1b8e04690a481df0f041da895a816f02041c0806107da0fac1ea91e5015a0a3405b86e3046649ec41e8da100b225b4218890f01dd1b8e05b8a5d0bdb130c0eb9302816f01841c083eb23ca0a241468623016e08cc93d92f90346498402c805526ee59542f68cd11eea457489886e3226b29a424d8ce8a26350148b145eda18e44c48c285ed0a9645222f6c03705ea423486185ed1c6944c62a590e5860e0bb487250c7a18e0c1c17690e2a18f450c17a90c6816f0e0403082b127ba02041f69691015a188430d87db051220dc35484c32372005421781d7095a02dc9818cd0a23f126c99c511b8e2e1c7c3918d4c9d0f3a1c16f5119a72e465c079511781e62a6a870c37500c143465d28ce9077232ca843cab714be4b3c1e08be89acf0dbc56e4b3ba10e359c1b98b3a932f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b448d90c705e203bc1838880804702b445f864908661a442c9802301690a4e056853d08da074c21096d8816b3dd452f8f1d082a58247599338804710cc05685ed0df6008c51b84770842237c8c59377070e578485188a52245008e2f68131015a22fc21985990d22181c935850713da207c55b8cd3119e13247fa84bd21ca461429188df0072100c22e802310061db405a820b0a9e125424b82931509141e2f68433015a11dc21088df08ba4ddc1c38507114a1d5c7ac4507933a3cc222ed0e5230a23bc01c9704884312f4236848319a50e2e05b815d056e03ac21d828d05120c7475083eb07da0ac41bd837907161084056845d0c42186c6b9445d9982492ca758eaf15020edc6c24421ac02196a1c5d1971bbe553c21a81f71465057614680b71d4203ac18e80ad0512181c0ae859914b6243c0f8842108ba0accae992e701a60e2c5ce80972a72175c145956f2caa1ca41bb90632322051c0a783a50f0e00a44c69248871755a435285bb015a0d2c45f838b0d9e33ac6a28317028e053c24a85072c2e20542aa953e8a0f037c8a8438b86fa0d2476b811b92062e6c1c5811a88bb02b405b80eb051a3a840ae81f105120ae40798a9b0572108405680b701d60a34750815d03e2243c18e8a5b0512173c21988bf117a1174493853d06fa462425e918d0cbe4c9a22ec0ad117e03cc352850719d6089418b8147029e25d438c95092af2198400b845d0009141e0799086884302b405b80eb051a3a840ae81f1063a296c2cc8607084203dcae980d30a0e2e74a9c965507365a7c394926b1a96506c35a86c70a5e142c25e46c79da6269c48e4507816e0a34750831d02ba296c056842101a603acae981f10b26243c35286a70b3216ec34886070b9e22fc45e86490d8e141a210c0b7015a03ac1468ea102ba07c4487831d14b61a942cc8289057203cc54d85cf084222fa2c9c8fd2031141eab494fd0c920d2c1be8349119e4c2ca7f8ed70e02189c0a884bd026200ac29185072da654fc1618dff16fe52dc5744507a4d6164c45096310e5e191c283886f10fe347a450d03f2a7e34fa210c6490d220ae40798a3711fa1084363c2e519d63c74b04916d21851086210853d06fa12f48c6950a884303cc52f843306fa23248d78fe10e01091624a849b151907c648786a70b3224fc21988bf243e094c31c8415123e1b1c25e415d81d60c7405b8289051a0574122842125ce02b421d899703e2492ca759047075625146a288eb0362125403e8f27065622824cbc9070dc7492c1d5442188761082122c15d051a0a2405b831d01d602b421d824505664b9c90f86e306fa553c0f8969f24960eac6a288eb1a96125440a46e386ee0cc41d28906848b02dc21d815d05120c7407582b924961b8c8cb82448dc70ddc19883a7120d09161598e2482bb181c1468289016e0c7407580ad13360ae4ae992e70dc60df417281f124960eac122956906fa53ac92582e501ee10ec90f82510ef25954b4f815d0ade1cac83193ad283604c448e854b09e20a4c69546e3aba610ec056834b06360ddc34186e32c020d246178aeb180e45dc62582bb043a0f8461f87ef0fe6034c3c087cf0f1a52945c088d7061a00b42ca89968dc70ddc90f83310dc52f966cf84951b1d1b8e07b843b29d65a7c4c590c71af61b8c231854b1d91266e05b843b01d60c740568289056653ac4cd8be506ee092c1248e07097a131c6a68123029600a473993951535381e7398ebf1535353621d80ad1cc622f47394be58572266c8cb82a51467124454d48ef91fa0bd48468f7b21891b8e8c290e50072461487288ef10061db4058942b0dc5240e1c5890317352326a438fe12605209e5f283b7176d19e61279267253d18e68cb94d524f9108688b82b881d70a3405b80eb215618e46a685db0c420c7433c82b70562209c54d865b2b5e02b431089b92752527c7698f2708c6232400a84210fcd232667594fd2a12381a33cc38301d702b4855861b0c42330c31c8375051a56bc1728d4d0bb60c7405b828901d603dc15995d325ce23241a48e79061e19e482382448cf32514b0083211a8a23ac78081ab08c619e2464c37505ca0cc490f83a52abe0574190917081d718e41ba8d4d05120ae488b863921560a34ad78375044a0ae418e874707b20b946a680ad05120cc419b824b2c160a9c1248015028e053c48f802901d6123c70d80268c7335342ed86390701209e056919704a2093c2b7805b104d18e66fe86388cb728cc24d8c468c7342ac30d86211a9a0c7405b83850562196c29e8a9b0696232431c89b91d3d232690f88c92abe4cd48b8465b851a42ac23683850562353418e80ad0512131c25e8a9b0246111c840865b0cbe0e9c8225081802a420425c50ab9a9a42141c190ab063a37849228d4d016e02b4146834b1ce60acc0f88d492276148c2a18ce72752387a89dc2e5098e0c3c46a93a923dd42ae6a68385210b0adc739508188424aba822c4bd235a197c9d490c72ace4572731c28b1da63b2269cc0ad088e48448429248993f18ac42a4c2d89362fba459c3c1076a34e2076c0ed116525ce64f855688570dec15c431d863a02b430c861f08561f6c05b828d1d4225ccae98c2d012e54e42eb8df70e52252cb6286c928fe12f2616c0ad185925ce14680b71d420c7405686190c3e10ac3ed8e63173a) (ReplayFast.packedGroup 6 0x1362234c52908d125f69c8833e91c7035ca8c48d7813e4a2a0d9c195036522be2b8931681e303c49ae42ab80b60aaa344c689150d12ce29984b290cb0f5479b47a7845627aa130c2610f4d12de2b384b68e9f0f0446b46ab8d061aaa362c56d12f9152629489e689b307ac2a44469842a22ba210c0ad10c909368d093d082bb0a24146815d0c42186c12680ad098e12f401188b30842053c18894ff0cbe2f7c93f95150b5216ac41384332d2237743e48bfe88430574011824d097a131c144828d015a10846b78afd08d2437a126c15d0a7a093423186210512008c36282e506322f7c25d85d524fe16a454385ab09b11b16362833f21be11a42b588e314b511a676d85711a6909360ae84630572123c01186210c36188c23480ad0a7a14bc3a38d7306320c44126874f17be1c6c7304d738d8a296e19f8a5e933b296c263482797762672210c421104e07b40fe81ff231a259c2194d6f8ad645ec32f91931df5353643585569a830cfc58b917a9a730cfc94b917a97d33b14213474f87b60b3c69c8cc309aa1d3c6a04bbb883228521ffc37307fd285e50b849b177525de0fa81fd22a9093605682b9051204840a7817b0c420b4c4bb9589002a09346504a1f97d2126c50f8be892ef0b4c4bb4d3f801e3b7269dc14b028a00a2592c2df164a0b72471d2d3082a07bc4714d39854e34ea556c121252e2ab416d4d35962a126c4fc404781aa011a695c0ed23452b869d280f2935f569c54546ed842e26ba0aec02302b91a1e2b786872a5d057637685b9029a0572376c3190b73008c2dc46c78476095c37645b994ba05742dc91b70d8e45ec77d819305124cac47b8bde94cf0c048a446c794ba0cfe19f919b14cd16e60118a5d0b721b1c0ae921522f64e448f48afd237a50724e9c70f2235274601c8e228d8f0574146845c8b730574b7e82b882bb0574158828913a64b1452e85b90bde008c6f08a3506d22fdc9798ed10d8e51c42a1891720ad16e64e98a5d146a0a240ae82b107aa1d0c30c861f00460fbc2dc917b03d607b43789263226e2fdc05691e513a20b6a4e9c02315c217bc4e94bffa8e239825fbcf3f086d2f7e218843b00b249ea570c15d07de07b41448d350c3e0c641588ae10e2e383c1a3927f251a3d02570c15d0e860f5489b89d38632053c934843a84a7498c171424b95c22ffc1b88bf682bb0ae4144802302ba0c64125917b15fa2a94079941d2afe075c626424b863229720aec2b904a6092c01189d3236e1d1c2f78bdf2446150c25e88b3261a12e41128437238a05749e84bdf9df62f7a4e9c24b13a52e8e13c8efa84a7092c12989d38c3e1b1695681fb83f610ea129c023236e4a5c8bd8a5c84970ae412986c500460c4416582cf02420b94056824b1bc21d1c0a7828913a61d6459a8b01a80a43aa4e9c74f174625d2125c25300460c441678121015a053c12546c59a7a126c1ef424b8c3e21e43a7824b051225d2129c2b91132008c188812105ca053c0bd8253236e17bc73082892446150c3628759253636dc1fd46c58c4a2c0421d4253829e008c1888121015a1b1414482530d9e274c5898879049a25d2129c6d906220b9473093e50e36094c94d92c49a3f461c877445b9ade0eaa19fc2ff05f20c0480a4253a22643f422d910c82bb0f64129833d067e0a940ae42e985d242f25efd17b02362f7c4b749d19c0627424dfc12505b515fe2bf89be8b7322a43a183d50b712ee6a6684e48b73574479b91290df22ee42dc964497732ee45524a878836139253fc5c11da9289eae18a7f150e0ec45134ce1a43649f41574937926e3382669c2b917a7123c552448b882e18dc2454bb9882e122a0c8c191014926fe4df900e95a72f4c2788ad2891b123c90f848c973703b45ccc7b923452a368c0802885570aac1274a81a61649e252dd30d097928560768490938b4024185912e934f0f5c16d499d805203b46f24245848a2a4a4cdc2cb23e60e9a4cbccfb2415263625e88b30971247e6e684991b8124767b682f51e79243e0e29002902719cc4094903a8464c02475cdfb0751237e2778cde91933cf42828f6c9167567426348a180d64782440ca1509362e92437c4bd23d2431a413c4df08411d5e639852b17191b1e45988268d6b0524760455583a649847d4454f817e0344014450b84ce578208fc0452a3a2c5c08f83a48a0f32bc65b83b1173d1236246848b01e2583a22ec53f03a9108694384ad00290e2e0eb84c2863b0ccc19a815d87420e4410340eb81d60572178d3d905e256645ec42f187820ed4697429391d63f7c90b8387077223aa0f8cd511b3e0efc5eb415d860e3dfc12d908a81d70c1c133825d1e5902d6a02912a804702b405b80eb051a3a841c581f1121e0c7452d86a50b3205741bc837b05620fb415b83eb05120d2c0118b9d012e54e42eb8729153602b495887e71a724a5c8dc40238d2202b42e78433117e22f43248293004602d486f8a5f082a0bc48b9842085e3437c34880ad05e2246c58b802b08434fb4201d4051d450bc6868911f1d7502d601180ad086616642f686fb016a27b440f8ab71fea0f041db8be9092a2ee205ac5ed086602b423b84150842148c46f80b52da6126c52083c1142102d605a9377162e0e1c0158307045e3a8c20088030eda0bc485d8fa71e7203f44e242f1914a3f645cc8f72816b)) (q (ReplayFast.packedGroup 6 0x27c0858105020e072436e87b5004211bc2cc80ad015e176c38d83c724424914a8a807700ea16a44a58023056e0a2429c8319067e3a1c5ca8981023502be0568107004211bc04f8727015e008c18c833f131502be0858107004211bc36e81c9013e1c9c082807700ea173c0578e7d0052008c15982892b12134c4e18319067e046c5ca40af8b32185c511861d13da0ad4030402190ea072404f8727290a1b1401080af09c211822bcc80f16dd138603a8077021604142618a811cfa14544c98acf11b60184159868688c31c9c43a86c5015e027c38d83c708c2007c14a40218af2008423040af815a02bcb2a805500ee17442e78ee4815f4abc3938875290a1ed423181c9013e042c08283c72db211841038085116e138457282b7078e041c07b80610e8e22640578911070e23d42d396269223244480090eb1f62425401a8930815f40148798fb9035602ba488c58f08021fe440188110eda09dc8498f9f1ce23fa213bc5e704ed22de04f84c290eb14bc3dac09f098d1b7604f87270216041c45b853d08da073c0508ddc83f33aa470c41cdabda54520e4c09f0216041c1ea81f900c2073436e409f820e072404f83d500c256bc36ece1d07ae0f641ea93810e2a226459a8e7a813f0adc04f46c5a9364a0423046b59f6226ec84a444f9fae1b847de444d87fa3eea057d103015e3ee204fc1c90e4e027c056810b020e0acc2698061020a1c4c02184d5089e176c1e38075005214e4a11844d051e166431189ed248a330c3a393628a73572c2cc828917d1113e02188cb0f6a1a0c30982cf236222fcaf696430ba2113c362861b0c09027e29c80ad00c2042c08287130392010c0988727020e2b3c04f926d00ea00a435a80a1033655a423693810a46307c1888c1905762c649aa8acd179212545e2409f8a721c9c36e80ad020e01840e482e5008604c40338edb013e00a403a8205163a506c10e92bf02f1027e34880ad2936027c2e7828f002a50143248fb11222441236ec0ad00c2072402185db0e3601d4014819b1cc114e605681070566134c03081c905ca010c393810501ee4f444e3828f0b32186c0aa8875010a005ca4d899109d613944bb8539095a22fc44c8b01280a3ec487f8ebf0db9271e1448cd908de028c4e341c980861c9c0858105020e02b474081c903f24fa40388eb32809072638981c89d03041ca4d8d3f0a7a1eda393d2b11e021dec082849100ee042c03a872724e20c7c7404f3786ce4eaa4e6c9cd25d93c064038105092257b42ed4edd843a3f0230ec7410c3a1ab2764c7f525953b060388df52676395275fc5950b2e441275dd0a11fd252d484a4eb385ca0cfc8bd8b170a7a4f3267fd41b1a960d5c67f4d07acca599c3e18c8f8ba259a2239c52308e6245a19cc33904a1071e70f8c388293323c11e8d068287087c0e981430292071a757d26f2d5e150a5cfcb9f196e56346634e4582262f7220ec41d1c893a7e82f95ef1ea939e610f92e7039916be2d7958a9cc735445eb8d990592367a585c217043a2c2a722c5c32add34064678e450cd52d260d58fd4963b34045a4816116393906180961e838f41240e34e2583ee5614b404d8f851649bc283c5071b1e0eec7204e2380963d1a70dd0bf220a0bd4667451784ca098c7b443918142145c1c84e078d962dba1d1c09f072218041d14de5a35233026f0d2111af537062cb922480c7089c031802888b702b422d4db7aaaa54e228bc51708bd19de05686770fed02d67fd80b48b0f161c8b3858d22c9161e2c2858722d1363eac88bc09ae70bb41838f4491bf237c4b74d6f84b241da4c6c543131935964d18b6e9a4b1c3cb814d1fa45235ea498c1ab24b91456050851512612ffe2ca91e697db02b475c9263258237842c04bd38dde043253ac67514e92f1e269866895b347dc19a96ae8b6716cc21649d194f627445294a27978e54da4e8c23d147d26f6895916721a642c443e9164895f007c25790308ae74abc2b9445188a24392122c245093635924d3c9a7137903d604980f489df13bc4b7472d92ee5952373c72d0dcd086610c92c9020126061d29447130113be2778a60917b051436344b18a8612c469246cf950e305a31cc81f086516e67898267202113de473806b144d051e011814687fb2744a06415d8e32147a0a3c15d0b720a2405686af0ba2173c18c83112bda1c540a6814f028e0ff430d80150cae22f436782cf0e8a089415c897509ee59ca1fec0ad0b721abc2e885cf2bda1c5452d8319028e590c188862507fa18e252dc619144518e635782b9015a17442e795ed17a617dc83e93e28b73057431c85b90c42186c4cec0ad12871d1432b46398c72057249bced1168518e605685b90c42186c15c862305121abcaf696430b9e22fc45e8639098e12f4256865f22f60e9c4a1899d02363f347ba8ad909e224da4a1d17b116602b40a5882714bd18e605684630a7a123c31c8433255a296a31ccce10c72250ca7e4a679a3e0be4533490992fa34e48bd83d7119d105e20b92108b7302b42dc8bed0e8a242430c861f0cad24262dc8bed0e8a46dcaf6964312122ffa5f6c5b9015a2fb4669c6190c3e300e3a0865697ff34e452e4bed8b721abc2e893e319a52a366018c0f0766301216bc2d715192a1e76288ca93d70cfc77d917a93cf18643798bec8d8b15d436244d983f2) (q (ReplayFast.packedGroup 6 0xac42ad80230f3643a440885e704e6433c3218c3907660f821bfc5bb00da0acc1bf90e9016e051c188917b0d5e4cd21bfc06d0566015c15090910522138486080790082010c7d68ffd05fe48da036c06d21ce0dfc2ae8f4525e6167429c858b016e4304867831122f6099444b8ae30f3a1d3460381470b9a0adc34888ae8abb0dfc03690e70aba156c3cd874b17661264a2745398c8643a21bfc06d21ce14e47a2837f0abb487c86c453980da439c29c90c104ca162c9798d950b3a3eb4a07879d0e9a17242a2c69921c514e603690e7243e43641bf8f4509c3015c03082b724f612069818bbe86ff162c13384810ab501b603682e5177d01b60368fad25e2006486b81550d8e1bea036c4d31e8a01b4978805f0b5a09441bf90e9248a0ddc0d4437f85ca4a743d1880109c101b6018853921d2151490f806d21b2430413194fb0f461d841bf90e28a8b14e487482910542463c848406d8a72029c147806d05724bc402d85ad0672185473b83eb07da2c841d195c121ae216c37d8155a6065012036c0a7044e019c15982b71bfa4bc4871806d011a022c86d90912846490c86792311c8e4b9c4758d8e80db0064024800d01ee029c01880b10ece1acc0aa806d043e05cc37d8ffc8a73029c2d680670b32175c0a392e71cee16b42cc85d709da098c86081470a72438c30a803105120acc84892f1285600340248019120a1d9c0a886b30bd23ff229cc0f7028d13b6af090d689c313842c790d689c3503486b44af895e0f041df8c04895f2de41de8b7e8613179c3a842ef86120bbc803445d8a7e1bf40d9c4e108ba188ca4d8081051a087c0d98df91af6278c25744e188ba188c739821f019614fc8c4810c895f14fc766445d828e032c29f87b688b31a8c2578e4c80cb0194146964088af0a1c494406580ca1664b2040658a7e11748c4918d0296051422b802109da005c03286770ba9115e29f84572c8222a401193c688af14fc8c480ad0bb6175438d8147268e105c552444d815a15e21fad16313890f862c8860c87973d0c79d86e11e890c7683682f5208108c618e8e8683a7159c2b1855c833b10f423741799c3e35420aac0210f9902be31c843a80570694237920d0cd50086010842f100e02bc010842f28c6475c211807f008600ac2ed8691012e042c08288c30e8a0c641a68e8702aa0cfca024155a20a141485f40af80420acc4f24021820a008411880af015a0554957819b02f2025c71887591bc105e60aa80af02f2066e1bc806082f302bc0aa8683004208c42dd8067033649c43568ccf21063bac39587451dba55641f487ef0f021eb4134823b068e054c0bc81310631066e0cd82b309a5066e057815500421a0c35687451dba1cac938823100ce0d1c0a9833f02623bac4e5955882ab0084056810b015e04140aa83cb03a60674718807700ea1c5473e8acf0052066c4be419d815e59540a9815505ca15cc340823103a60084056819d020e019c6e095ed118645f4b4f87451dd635ec70d8edd2ab201dc1f086a30fde02143c0817912b20c2c22641d382aa0b94057810b020a041c9f483f52d7659542b981f52606259c25d81d287eb055417293e907960084056810b020a38c403b80751cfa17b4aa0895487970554172810b020a38742bf90c70e26259c2b989bf2a82216a0aac021015e06741188105020e0554898831f051e469c1c6d4051f62440c1e590f8863f57b42484155804216ec0338c09194a0adc65c878b056631da057c31f0e3606741188021020a041c07b82b700c202bc908815522223ed487e91070b1e0e3401c940d2216200c8d3876d2856426a0aac71b020a0c7c05792112a2a138415b85db00ee0f1c01081070e8e50746d8815508ae1b5cb229588815f138415b8061020e0acc2ed80770462008408280670eb2185c3ac8583063e0f1c2dd80f71dba1d1ca0e91152afa505c6af8df30d464e7caf1873d010a1fbc3f887ad10e609a422c84912ae6189c05186470a8a179c29c8fb121ee441435a8037262a02c41fa80ae8a8b425c7cf90950a8a47b222cc9a508b219acac492468c2f1c7cb4f84608a7300fc20087f910061d2c3b691ed28563eca270c2b700c2041c2ed807500ee0c7c0ce8231004204142dd84e10eb2507470080291a4a357c76e91152bc61fc4439873d283a1b6423084e5092255cc3138e8305aa028c32384bb1c5615cc7c28ebb2b2e373a270c6d9063e1c6c07b921108c244447da90fd220e0e342c7803922164c548d3909a88c3445424a91aa833b08c40108105020e1664144819d0bb61c6c1e3831f248a01dc90885a908c2507422b815509d651d4aee446181ee008c7da90fd213600e4173c5971d7906760ce80ad0b32008c30c8c02833b042c01085990512041408382e7236e4ad49f1807700ea008c159872d09a62a1c38a8e7d00522b3c0c8819d131908c60108107069608c42cc828909c2118417392b527c601dc15b82b309a61b3a230c2b7004213842308683182d11861a593c68463008411884e085073bac1b6955884630084118868308c108c615984d3069600843568745182e027c08580ad0e2a041411888cb03ea01541a182cf19ae0c6402186ff00fe0a0c45f44e1856e2d6a230c2b7182d0ad612192fb0a12370a0e4c3d507b22262057c5a50cc61e6204fd2a518622bb41b18c088043) (ReplayFast.packedGroup 6 0x386444c834b00ea01dc08c80292b1e091c13a833b86760db41b98d2286772ccc1b78b2884eb091c03b834b05ee226470c811900ea02b4014827527a20f7c1e7833b0e6a17141b9836f2dd62cf435e86730686214443686470c0e2d6c991844b2b950d0e1b783730c4e18a43158b3b15f6123c413845315c10cee17b88991c3201dc1a5811900ea02b4014958f04ea041c0858343192a0cea1a1c24700423bfa19cc99116b5091e17b88991c3201dc1a5811900ea02b4014958f04ea091c6398c2b056630ec1ef872f15ee08541d983e70fd61f7435e834b1132041c082824b0c564f6c338834305760e5c4e691f904d62e3463681910d72114c5fa424780ee0d2c17b88991c32046403a80ad005209d49e883df020e042c082873506722ba461a8c3d0ce60accac7824b18420f4c31586bd27b62154436889510564eec26e824706b2191c5be86951d9a148c3734247881618ac1e9870b0f7e24bc44c831b0c1618245ad92b1186618c4998840d048e09ac3d48991109e128461b43598d7a1cd49ed886d112a191c34a86e886730bdc1ef873500ee0d2c44c8e19023201d4056802904ea4f441b88af10ce60cd657c8e1907be2264159958f04963b0c573862b27b61fac9634275815a0bdc13a862316b509d666b807706960bdc44c8e19023201d4014810701460a2413a42f78696008435742cf859e1a1a141c28321050b1e159921f058b0084218427588de2d6a024c007009209d4148920a84c31c5c3878779067106be3878335134d05de3a28379131d01ce1d78177076201cc59c4177965a01ce0bb83af06b201cc28680ad184a06bc67783830e8209841d88d271aca20dc30f8619028e1f6c4ea83db04ae08f464041af984a0d640bb83771a6e0b1417b83af07620b1c0bb834b06b201cc28684f5035e2a0c16a91b5092a044c69894391a6506be0358e17035e387a17bc3af2b020b166a480730a1a0d6416282d502ee0ddc8f191b51a6e0b1c1a5851505ee356228ac82508165a7caac42c5a36a0d640bb83771a6e309454596fb093235646ab868d02d6483c6a4417782ee14e416242c78e6a46d20bbc5151a6e0ebc105835900e614340568d250a8a46d439a8b5b23c60b1c29c817727a20d1c08c8d5902ce3c5c37780672ba505de28a854523c62d6c8da85391a6e1cd468d83cf02ee0acc6428c150c5635643398dab2cd514e629c83ae858f0ebc29c82c682ef346c039850d0dfa1b0c0bb4545875e151429cc3b10a7115162a28a8a8a7314e45418545893646d229cc2b30a2a478c61291b51a6e346c1b88739075e082c64083e90fde1fac3ea88890406467cb358cef048634ca28ac3af00e6143405682610762349c66984e1889a2f321d7c4e1143a2b5428a8bdd00e614341d78be309e20d6416a8bcf1c3a1d040568d651346187c30c8f8d0e52195a28ac0730a1a138450e83af17c60d648da82d5092a2f3cb338bda875f2f0c1d791b489c32f0c8da80730a1a138407b8bcf028e13b6226890c89c334dc1d7c3af15a9120624d8a1c875f0d64039850d0936287416a849b143a12545e78bdb287239121acc7b306b22edc1d78ba086b30ec41dd8cb085ef50e4aab42c799de0b141308d370cea0d64039850d0dfa148c8f18650858b0b140a38d48858b09845ad80730a1a09848f18b391786346c1da8cb905aa34dc8da8735092a355cb4f840b104a3524a1c8d5884c32f0c68d83b5197201cc28680ad04c22dbc3fb91b50c3e18643ed82c509362a2a162d157251e0f6c679825684c33524039850d015a268a0c7c0a704d60a3a0bbc5311ab501ce0399583178501ce1df8e4a809726b42724003a15a012c81c81771e6a01cc85c80032132098cb0f82f9214901ce03981771e6a3e942cb940d1c9e200a0bbc18f00424aa485c4073858a42e41308f350b2e012c81c80032132098c0bb8072858b098479a804b207203dc1598bb3243e42ca039c0f700e509860258d952071012e025802121720974af090ac80973cd412d804b217603dc5ff418f8ef64262001c5ad2176008479a8e5d05660adc9059267001a006402d831b0662423c326818f04c21e6c3e282f71c260b147f790b5070e429400186c70976042414687210dfa3b9c59a90b6800742ec159926706360cc484780211e6a3e9432680f7031e09843cd87a30f8a1dac00182c682ef05dc85b42618b2a00c411c818f860e429205bc5a30b160982036c06d209a120487380b71e8a012c2708fad01fa063a270c48121ce01b4826825d0b4602dc7a2828d0ab643a43ce874d23b902de05b803f21ad02de24090e700da413412e85a30b16382c24090e70c8643a405b917b016e4304036904d0902439c2d1825d0a8a504a240c06d209a12047a2825b09d9120686b848100860084036904d1cee38b43fc874b2bc2096427090c121c6436493d8667082247b43aa806123ca014c02a90db08ee132486e83eb0a2a081a270c021085e59221bfc42f010101ee02b807a80db01b4150909106fe439c2d682b307c243a42f3829121ae00fc716940523861fe44088273076e433a1f0c1472bf50dfe1f0837f1e8a099c03682b309c243a40a3831122f6301a270c37f1e8a01b415090910522156c3cd881105620f8413385e704e60e1c867831122f62a3422e90ae87c30dfc7a28267006201b415090910522)))) (q (q (ReplayFast.packedGroup 6 0x1864311859900020a24910871b02da092c21392e72d3e498c4be8e61199d092e00095d283ff065c05686190c46166400091290df216b4365824b0ade02b470781ff01d2105a125d5d3084d08c68a9903683ff25f466741978de6187c05686190046195c0cb86f1051a000475091370871065e01180ad02a205b62cc85ab039a491438a8a5a82a310ec000c77b000102965a4901c8107233c11840018002020c083802101ee02947db91011c5a200c3b6812f05124272097c037285502961638083020e00840528393024f57847d840a5814a03dc12e95e70002020c09382892129049e49280a580020b1c0418107004203dc7c7828900ef40cc04590590b16054203ad10920a6190c2c285a304ba507ca7d40018042041c04182c700023ec47db8fb90c8627bc7c740038bce47648e7400181060294163810b020a01d403b802101ee000c114812f000202140468029024e33c420488030eda02cc0cb871302da45e40d588f082db042c0828021000608a40978085005202340cb8713000203dc678840910061db405987fd238e1e9411a9405128e05b43084197a84a3a120b6c3c12179049e16380a500ee008403a81050216020c0018229025e02140148001220642fc880905100e21c4c093900121f6194c74882f329f6091c76d85410f4504be07b81912206440482881970b0a168c01b80b10ece1d3474885ca800703dc0018191220642fc84a9101098a217c4088ba921d5000e07b8001010a023404480870116395484e90331ca6000c84a909f0b12168c20485eb0c861d443fd8e650bbe178c2f080ad0e9a084423b8e690052171c103937d0e6e054c2e18d11247902961638083020e042c082807500ee008407b822b014a04bc17b816d010a00a40928df5011639520b6c16d032e06447db86431f71065e8818643220105b60b6819122064254880905121fa161c88284c50b461a4c25a419199e233720b6cfb71f1e3ec460e8e6a82a33374748824a825f02941638083020e042c082807500ee04bc0a8872303fe4fcc2744151a7a208ac09280292b120b6c172838c825f00840838083014a04bc23786af283904be7da910f2222442c73a90fc814b0b1411582c70106041c085810500ea01dc01080f702a20acc15b8289032e04940149589032202940fa816d03ba1c7c38887192bb2380c16d82e5025e4a3c37c412f825e2c020b6c16d27a216cc1a3416d8cde4f942b7865909d210b20a8c10b020a03dc010810701060b1403b807505ee065c115812500520284103833508c6021416382b3056e18843118ecd04ea116c2b7841b02da13540a882b484eb2ef41c982751d210cd6085810501ee0084083808300ee01d417b81970456049401480a10bee0b1c15b83350c4a11749318073126d0cd6010810b01060b1c162810501ee041c03b807505ee065c092822b0052028410385670eb21abca0e93d1082a138c7528f0485ef08aca1280a320e909d601c8cd484974404af39094848f00dc12e87c68393190c77941979d123b020c1c227024a0cf44ec8028825f0c846e940e3930a498a041c2b7020e042c082807500ee0bdc44c8e19015a091c11d812f0106038c0e4837303062cec1598c87243e215c3e092af1ada056c12581971795092e10595308393020c17b83df01c62d042e2873511da01dc03a81050216091c09783cf047602b470c889906960acc1678afb25e6487c31585630b3a105c59d92af10ae2cf410187bf0ce621b438586470d7a1b0435f879681c7020c03b80750216041c17b80ad1c320dbc1b680e315ba065e424939a8307041403a82472c1a5a6424840e381060dbc17b836d00ee01d4082810b0696072444c83df1c3202b4123812f0e7a0f3c96687f30fd61fa407180290c261da472486710d162db497986c310a218a45b18197091d038e17b83df00ee01d4082810b020e091c09792cd0fe61fa43f583b1041e0624041836f06da0724056873d070e0f3c0c18b6d114e054c0f4833905425a6c0519301160a038c59d41838fba0f3c44c86c323f24bf415d826b03063b140cbc43d0ac1060e44c81c90696081c1a280a10ce2123442886291675020e03b8075020a042c17b812f015a38641ef889903920d2c0418ae9032e2bc434691c502d61da415d8207114e060c4248af315921b0c1d892cd0fbe0e620cbc2b305ee020c57b867307be1cd4574807700ea04140858247025e08ec0568e1911320d2c167824b25e6158c2da84170ed22bbc19a885708ba080c56487eb2599020e03b8075020a042c17b8247025e0f3c11d80ad1c320f7c44c834b032e30ec39a82b3059e092c979921f0ac6105c61980e310ae1ef441492af186a13cc339815b277618c424f86bd0d8630f461b845d10d2020c5bf852328ed065e03b8075020a042c17b812f015a0f7c44c834b06e2085413a818310d221246368b8d0d860ec496687eb0fba0e6415d91c518ce056c0cb4275842a0dc4082810b05ee07241038153032f0bdc1ef873d00ee01d4082810b048e04bc11d80ad1c3222641a582b3059e092c9798563082e317c42b87c104064fd43f5818907ce2e341d9845d18e504be0978197185630841b88ae6832f02b470c889903922614103958f0c2504be0568e191132072419d82cb04ea00a43898127032e04ba13ace192b1e2262123c2f7015a) (ReplayFast.packedGroup 6 0x11dc03a408780423a4408383931d1200044ee949b2802042c07b80b30512021c23a81910dfe0704b43823283230f8c74840b39d2200e4173909c810f008474881070726000407b89471c5a2d146c08191280a200c31f8645010e022c15b82b30eda352464480b3042a38521f1d40507c60c1476843e387c63f6a318c73d1e9d18a690f8da48c3f015c8ea800124f518762b991c88c2f01841f589528713471c30642778712024413b460d8dc216343364079800201e2305d6771435182619b8dde8bdb535c3de4197815a150c4d1819716dd17ae10187d1233d17a605c81bf0c2627a214fc62b053d17861ad823d04d1177e1bb88ca83ff3d1c82781ff21ea096c5ff403b8b2200ea2ebc1f503da07f4092833324c60b6a2a0d607237a0b7a01dc03b110914de370855680771e8443587a300760c2c32585411dbd12de2ba84b6852f0a5c62040e3815a038a15ac5fd0569006e00d853687431c741d045cd800210ca26cc1f709b1172e000968e82db188c0b641af8e3e06ba2e4c05b1df116ce0008f248b4704a446b459d804202022c3c32323e9161617285ec8afb01144874579815a2c4a2aec21f0ea515161ee8f98896f15f425b45398e6222aa29bc00d1775145605688ea874319741d0450d815a246a27fc6bb0a4a13fa082c0d3020a01d48ca87192631142629b8ef089a3111c0ee44af887a4b92214cf192c550dbe24a8cf4836712bc61e8c0f07762e3a0b6c36f028e05b4214836f028e06cc15b80010c3e186414482b3015a3e341c283832c4a01cc21c921f29aa5804284442986de10a426845099862314c5768c550226313a268c147056e1344159828d03660004357850918622e0cabe8e1f21da06c47da45099e522c2460a941c89a3027c5ad8da3182d10a61b7816d028d10962e789d686df008c2128c3f210a35241468289085213446c185db06de42746e98fb72202022c1dd822f07f913460118425210a26ac30f86190e824acc03285d7012e01cc6f29443268510a601189ab0c3e18642dd92b3240510968428429084a1342271c13b118d134693b967109a110968428d491b021cf422e8bcf041e0f9c3f888731356187c30c8607084a4aca214d0851a9211745e7820f0c0e138c15994af240610a2271c28d210a2a64a578faf01fa13460408f46885335246c0930f191110966c085bb0c8e18ac1598c88811336142928d7e80eb0004268880700ea1094957407588520acc9ee8001056e506c27188071af6033c26884c9004203dc6a5836d249e1fac10187f3042a0f341c98e910a1200e44a3819100ea48ec043808901161fe40f4874b02b247b414c8c7a88530acc9ee8001056e352ca0d84e306da526c4038d7b019e008407b8059085215b41c9916b0a133a446bd862317ca3b441de83bf0bd6374a271c0012be913462688001056e506c6a5836d2be9134615b806100020adc6a5802100ce506c10a892309a24afc97744d18d5e4ea2250c5d10d5d11f62918471122d118e500849b169910b624d8d50879f0f3c39e87331b690f3e6ae872f1ac10e5e530930914ad0e360d582f3a03e5784179902d072e0f3c78d42f3a03e5784a02826704ca097478d90071fce0bcc184d3dd06624c0a179d01f08c60bcc817858f06123e2420487f910220e32184c309072e3c6c1e7842c861340b480f846305e640bc2c7828706123fca231c03f203d0f6e1989242879f096c1318fe707b6401a179d01f08c60bcc1e744639e36008c8038263085b578480f412f9ef646cc097441b84ce156c1d7c79d0e9a0eba1edc41b0b5a0944198806d094240bc14483db085a3fca20dce29054e0a847f983db070e106c036842d871240521edce2907b640bc2cc847d054e118c216447da44216b4afd82270b760d2c1288ee706620de41449303123632cc6568b0b261e31d21edc5ad0c0e11f4128833107b6407a25ac5ad096912862d682510662128225acbc70bad128680f860707b727241cb8f1b00620f6c40187a5202a5ba4a1f447d8c0e0e5c78d8e2905220a84153842d1fe6179c01889c904e620443cd823905ca118c0e9930288c716b411385d50bae37ec394442d85423fcc15382911c52106c2168f8905423fcc2d683971e360acc1f09255205d10b61cb8f1b00624c0c146902f1392179c11c923304e5106e198946928a6006449c840d8d4e49fa1edc409203d0f3e1cb902d2bc209944039006875f162c32191a51cbd0e5e010837f072e11dc80f8597007e40849cb84d3081247347f34397a03e165c01f946320420e5c812847908121fe43a588050cce3dec7f3968b1fe50e6666c91a6872f407ca319021280a0e64814803f0b2e10243fc874b072e40bc1d78fe723da1344208847d0eaa16943fe91c707e60f3c7f9850929090f3e71385e70c1e473c426872f0d6e214c32a82bb26050ebe80f890b02a90e661cb902f203e00fc2cb84090ff220441cc8fe709a6015c95082911fe64dd46ca8f88872f407c01083971fce008c1ccd387200d0e5e2cc8147127d0e36150829126ea3fca1acc6bb0a4a3a721a1d0a717190ce619c8d1716e90ce61b9835d164d0cd6370823685ef0a1c99782b105090bce0008146858f33b487a90ef0dbe43ca162c2651d210ad615189a484eb3044af08f491daa41420ffce23209d05b6146802303fe1d040cb95d1015a)) (q (ReplayFast.packedGroup 6 0x2b522f5c28117062f840958bdd0bd62874b7d8ad48bd72f842f5828102562f743398691170647ec686888f0fea1c742f5882d15a917ae56a8715050104ae0958bce89030dcc33a96cf02b208f4a62412b97c21204095871128724802095cb832402596c5c994390e32189c07492d3082a0a0456a84f5042e2f8439a80010d2247ec1b9812b2b56148c15b8bc30e4254fc30386f4825703a456a8be1050220fc42585eb0fea2ebcb2c816b275e2f0c1119229040e08340cf812a85032f8c1408ad509e22f745e789150e251c7615b8bc28e27341c900428195aa1c8c1a5871d178648045e78e1f0e2628745f189150e522f74340957f2cce5994354837d05aa174414047298e460d2c38e8bc317c220b43f787811c3e148c6dd85768e472f84394849b0e462872394cad5179e2f8c48a84f117ba128490086898f86599a140c523122e0a0425586890d991c8e38e8bc315aa1c8c5d78357179e00045c1843b0566499c7a58b928e3b1c4c38e47238e462f8c5f0920109362f3c50e800117060acc393921f1af11c9eaf6969e8e472b542788bdd179e55fc9004721842a0dc4af187f3108e13d424a8551122e044c5e78bdb17ba105425596a08e3b0adc50e471586e62e0a389c49b17c117fe00b85fe8e170dd48d646ff982a3ca237cc3930d9a18e2372c6df0dca44ba379c0311e291bc6490852b0a4e2b0214fc2030fba4de414f42759e5209d216bc019099108ae11582d68abb040c2ae46e9a4a61fda373c90712ca0a2a36ec08326051b5e3dc8a148d9f08f464545ed8bda228a360c6c111cd1b166508a8106251b062a28baa8d7f33dc1b6835516451ae68c182a7079d1adeaf08f488d6b127caba4469893e11a2359c29f0f7618c22f4c13b02a90b1674882c51add01c603885e88baf01c42eb460980e21822212c0710849185e03886168cdf01c4337418380e2060a015c0710055012e038804a828701c40a1408380e2020a34cc071137d107e038841e8d2b01c47c5468d80e248aa345c07112551a1e03889968afb01c42be466d80e2378a335c0711d4d199e0388da08cbb01c471c465580e233ea31cc0711b65049603881248abb01c42ae45fb80e217ea2fcc071197d16e60388d868b4b01c470845a380e2372a2c9c0711bbd162e03889e8800b01c4002455b80e223622a0c0711171148603887208a0b01c44a444c980e224e2262c071125912260388904890f01c447f440d80e2233a1fbc07110790f96038880c879f01c4394439d80e21c4a1c9c0710cd5081e0388206856b051c147429784664ab400089dc85034e2c25596328453487cb07969e8413307c1dc8b1916f906beb4895b08337082ca6c409b80e20a2404d81af03020c3c15a85fd0c4e1a9c244819b026209ac114834b052e08240f581ed07d63e8c15c88fb162e34fcab08ed7117e0a2c2c98413073a0e4c2978523097615041e78c4305010f3e935820512762b4c44987330fe61e340db8f6f03c60f94645439d851632246c28b45198235241e78bcf0dbe0f940f18520852f0c3c04d81af056a1a9c244819b073a120c2438433052e025c8c841af80e21a9c18787291bc61b2c0d7429786660cc4a6995c0835f01c41878121035e0a5c6f18ad91a010e76038809b061e1a9c244819b050e04840d785fd056a48a415c837903ae46442d1809701e210345dc8948813701c41878121035e08a425f83f70666026c26284890bb61c6c1e38efb073e0e7433586ff040e10344d244c5861e37f41f6871b17460ae225fc3eb0709122603882790546378a0cdc0710042018493d819b07d6168c4064413a6b65784896440d891210ca1fbc71b23210fce340938a87c7056c39f84f11df90f5623284be86134e645cc4155a01201461ea901302aa40441f98f832a461ff48e384c51fd6200c3d283e31e260144af0929d04ca0a841848ffe87e7055480883d52026190c2c78e2d0ffa471c8e782871fd50dfe2c78dd5111505561ea901307c63c4c02884d30522015c9508feb02aa36547c141558b1e2622028cfdd06fe402c2d283d52026163c1f98e2d0ff21ff43a591c7082211dc333900d00a2469c7f585e70c1e2134a02866305e501461bf900b1fba38b43fc874b0b4a014420984c9150205521bfcfdd07aa404c1bf901107b3190c4f7437f87c63c4c1ec837e87c70f8c03385b92bc10f8e03395e104c63bdc7ff85ad02aa5014198946905ca094400c81d3054e10344d343d987aa404c07b90090b1e00fc15b82b307b23c4c1f1900b176655b480882631dee3ffc933833105e62d1c7fb86910a090f8e1ec8f130566402407b921f1cb23f721ecd00900421dec80892a91ffd0f561ea901107b23c4c2ad87a310024e9c80443d9a0120f54808858b051a3e0c1448feb0116337407b814701010f561ea828d1f050f5e15392f087ab40242cc802305123ffc7f5808b0b2e218c7898021028e24fc9c38fdc8727011423a42e789a2111ca304281abc2449a12bc3d3193d08d613c828113490726056828701aa26020e0c3f7011a20ca038c1c100e20f641eb897d280907060e0807103920f5403041c99bb25a5c6f641c180e25a1412b41918b2e00fc11a87a310021012085c2e5255902cea048b20810f16b42fc4077820e008407b8e910726021c059828904ba01da059c039004203dc4a381c91cca) (q (ReplayFast.packedGroup 6 0x161e05680c1008a07140e5933f0f0e03b40a68a5f015a0304049857d008a07140e5933f01da06fc2ad87510866161c4b88d7a8ea302b406080930afa07140e5814d037e156c3a884df0a9623023a8c3810866557a26fcead09bd1ce6219875c818307140df814d015a011410380c10e71137e04d8aac81833ab40e281bf040e156c0e584bd0ea202e40608cbd09be10cc7394751838a06fc103855b03964cfc05680450afa170c21982b70ea20adc25e8a33012e12e43b395d71ce51d9e1588db68ea307140df855b08661ea454d4739870202fc30946f39be2409a369d12b20be02dc7aa44c1932a1302088c111062d1a6637083c88d0b216c34c466f8e1e482232bc44b08dd182636989ce83cf0f040f345f98b22473a17dc1f50c110bbe17d82ee872317e41c844178ac6105a25bc685096d18de39e87388bff00342ff4631807e1bca2c4c1072d21006e00c801a89b3011426c44b18ade12c22c3c2e510dd1536099899a8a8304cc2c344258ba2109228fc5890ea11076006841c83f30d2c0fc41438286519a236c4a10cad114e0568980882f15bc20b435785ca34e21a0ce1911320b2c1a042e7888e1232160c66f062d06660568a9b088e0664310846a8333111c0cc82c1173603542364089811200142918357088e134417392f70e3218dc255851f27f6033c9734357800a148c03a8be50a564eb40a68e9a81134e04002c0891ce6114c3648b45056e3524002836306ae52bc660854119f9001673985230112114c0028bcf056e35246c08b450d9235ec2a6854b0c621fbc414876705aa5a7c20587770262130424f84ab211235f23bbc0891ce6152c0028b45179e0adc6a48d810c621fbc3c08577033635f46738cfc8ecf360431887f30f1a1fbc3c08cc11bca594409d88c72922019c6be80a70a3b12ac28e454185aa3632259c52b0255114e0028fa1179d001673989ab1af603a40448523032a1d9c22980052d3e1c6425980cb0a8100162918d7b011239cc0748767135600123b3d1a30e324baa002c21f032a00146bd84531a76032c6ed4541843e1504b2b4089811235fc293845d025519a6146914a88f719a43b3847b056e28fc24d8c6e8ecf31bc4bc92e118a91d5e06793468bbb14ec2ee46e38a4a22ea334c669189231540a38ff88cd331bc24a8c4918be31540008e46899b029c0cec19d25c911ee6378c7318762e341df8757093628fc94195f129ce12542e58c5e85b303741588bfc83cb59f4603419f908e476c3f4878d041657a40c592e502de11ec0f4403596b22034416939d101e2ce45ae812b077e2d1477592ed0fda21fc3f9878d0fd6126c501872f11e605945aa819f165a1af44e695eb2de24a54375863f006a1ddc33d93da833f0794587880d105a4e744078b3916ba04ac1df928311e62d6424d8a031dd62d140b2941d16aa000497687ef0faa0acc57f8aed013e18ac1968b1f05b219a40cf42d9901a20b49ce880f16722d7409583bf25064bb43fa83cd16b21cbc5ab87670d76133444f419fad5e0b640cf92c1117e58020f2c80d105a4e744078b3916ba04ac1df928311e62d6424d8a031dd62d140b2941d16aa4bb43f582030fde1f5457686e306462c7c82593bf26d619ec0f2823b05762bfcb578ae08dc700040fa95d325823ae414388bf0dc5059600080e925a205940b48312905b3bac95d821f01d2032c41643e587ca01e2416c10d00022d12412c681116120360b6880f101a2d6c59c8b590dfa148c0c084951c3e2d145a9941d28724aea406c80d1689203e15b92ba901b05b44798d648fe329c424d8d0a8fbf35ecb4f8e72835f041c0d7405185fe0be402847cd851e0ad42ec45fd8bfa18041e747cb8cb628d425091fd0cad1bde3f495748237046c13c828e81431bdca76409d813a028410344d58d060b2c26a954d0566021c92947c78d061f223e2d3a90d811eee399889d1db11ede90f954f09211ed60118ed08f6749b45a1468fa262438434747a9a9d612423cec07515351e6622487e68ed31da4550407f83a649fa03cc07900fd1e5e79495f08f27098c180cf6306023c723c5c2b1050a0ad23bcd23f1a551da624d8d9c8c8f1cec2a888770c8d1c5e465834c85fb1c3c38b871f2636131217dc2fd05f60bca360cafd1db50eb6033843a841308243608b7c8233177c0b3811906271bbcae9425582e61ada08ec6150b5a017c12a8779023a0cf418992f105660ac4950876903ea089c1d6831312b50eb62e884c72d860eb43b5853d14b91de630a805f0ed216b412a816b067a047418985bb0ad652b23b5c11b1601047602f92f1044e07b40fe8615023a16b412a833d0ed60acc1f0829125421da4a029095220648dc7d8476b808a153c18885208ed316b402f8255067a18548bd476796722d744568b56864f1d0419347398e721ccc6e6455b820e156a28ed2e70a391b7617286dd067d1d8624d8db4824b0c6418b812506660b8a3acd21f1e4d1d4e182830705e50ebe1d794fa8e5b4c4c1c2472b85ca22d2394d39712051c8eb0a8e8a8e431f2c70946558caa095238ec71d2001022e0458ee28e3b3ffcb4b82f28e2b08849b6432f847a228c384832e8c9b193401f922c8e270adc0a346f5808a0e74031400781fa1644a0791e70f46001c76745eb8e82268c14686f485034d5c3c9412b82562f7414085eb09e6) (ReplayFast.packedGroup 6 0x13d4472852307e228d209cc02f027230340a688e3146904e6110802f027230a42de8a3482732bd4088847b01ce31c433284f5005e28f410d86bd076e4a9c2928c530a1231aa088c0e718e2067c1298c3902222e2c29e850901ae59b4110932f231a46246358c0d1d5a30a4342852518360edc9b8411184a630e43a2819f01ce31c401780ad0cb628dc38981b302720f0460682ef06f657b408884a108da006c650857501da1e6209cc02f146e067c1298c390cb61c4c0d98c6b0316039c638852b034628f40e787e102ee306c09c837b15ea303416c89b28273094c61c802f0cb61c4c51b8745033e039c05684a108da57b4b21857508921814195813884a7067c0738c71005e196c51b81471ff206cc5c58c6b04970efc00ec01d039f1e343f484cd1c6d06e60fc824a833f00bc51a413984d64e82017c02f0371039609c91cb20a900be0728b8b005e039c63883bf0ad1039e9c08c5281cb314c05680cd0a7a03942d98c4681cb087c0fb80e501ce34ec0e7402f95ea13d423d8af504a600bc36084f118ca1a040cf425387ba2bd41a594a90d06067e9e3819f18e106e615b8c38833f311c060819f0a56314c7fc8b8a833f311c056819f09e2319406081652106033ca7981a7817e11d20cfc3dd0d824a0c1b194a90766303426a8c2880df082c09f84f5037100be623802f18ca0d2c92787f300de172c62e80c107ba01841e68af5015a034c1258b8b18e20efca4f819f18d501be0568d07210500be017834b249e1fbc3c083dd00c22bd412984f10aee387c09896bd0a463a6c629402f8696493c3f787810fd62bd40ad83dd00c208541e680f709e215dc70f92ef026200bc291804d00de314c3af8e9b10322e2c24e81a708fe1d6a129c34b15ea023c23d83771836493c2788dbc811f085480b808e831f063c14e4209801a005c12487c883f303040a341cda75a33fc1cd8d4b17ca0efcb1541979cc20b72086c2e513d503060a88023021a03042d49245021a03040e680ad0b321f6c33e86830c3617dc1ab81dd199d043605687110be6169c2369244818305b42cc81f929960774159810d019e073400092e72ba60adc2cc828910e22f1c2e780c11196116c4be8da7128104360b6859903f2532c0ee81cd00020adc05682890c4a46dc33585f50e8e065c10f80cb1cf2574c973810d0912039469d4197832e351ca38872b199d07e60fc861b0bee07740e68ccf15fa152c53341f9800205b447b80cf25ce3c7c15982b7039a166414484c70df612bc97883a522f607e43b541cd8b32000414481cd0c3202b421283190622048438d9221051a574c973842704a5073614682090c3607342cc8311095f173425e85ab29fd082600082b325ce574c2cc82890bde46dc5f68e61178e232a0e6c0ad0b32532c15b82e500020a2418881cd056607742198871178e16ac08c828d2ba64b9c0a1845b27ca532410486c11602239c6a284f1092a358c40a8be6841300041048f191831122e3a087430e221c343968e190d8215ac4ef896f091613d4360448b962a1254b328b1086d716b415c82a10f990d7e13282631e1d0c26184921085df1a043a2837b0d59066e1af819a85d30bbc174435986d611ea168c3850d81074611081951d2e01c40e8419d87da0182070c147146e06cc070849b147503860ce8a37028e3fe424d8a1112a22904168846f087a112497288390fd21e3c3f180e114560f0440e89f481c3290435d8a110e760d640708a2f2bd227049e14359815a0ac40998a29145a095c338867b0cea28e423d951f2d5612b445f936085a3051c7fc8a110a4e2544520818b04221cec05680a7018603541ac8a2b09160384168843d08ca4b9441c878f1b7606d2168c0f100523284168831689171aec0c593bd0f1220bc2b09575087a127c0788ca109850d6605386bb031602b41e0854925864ef4332878908f620bc2b089f5087a13c40788a39238200a20cec49b27020672107d2ed297e4b920d9c52f2d6106760a38ff9033a10f45188a11041e28dc22381b31475092e29d89a32cb906ce5188a11148240f49728ec91071067651881471ff22844237846b014e14ec2978a41059228ea05fc523056e02fc5c58af518720f3429d8c7125da0efc3f9928309e214bc6238c6518d6067c24540bf892a14ec39d80cf05660adcab480f70a4614bc2c3824b091612bc0ce80bf16fe2e245648b77170e0f3431584f1022614e4941847b0cf62df40d9832316f5067661e8e9915f231a49418e1f02262df40d98c1f064611ea05fc0e9019e0004973852f056e55a429180bf077e2df40d980ad1bfe30dc75c84170aa200540ce883e817f14bc29180bf1bfe30dc2a88359107e181c0cec82f033902fe2978523258e4a0c3f987e9017e11bc21e92e515e613c463144af98c22e1462c8c3315de13c446e448b819e092c00082b7087615f4a7e8df718c22e1449a8c5b091600543f9846f0fd212ba2c3cc4b170231148238c2f03164d2c98f92c70fe61e343f48f6f08aa4b922bec0e904964b42245cc611d262e1215fc47b09ea0afa195c48b0f7218242c042bf91320e0c36040ed8ada0afa060c7171c3102fe000832b10e2008caf64071818205341be8045038a02b40df8071017e184c1038861057103060e281cb267e02b40df80450ab6030404980ed0f0e15f42c384391535))))) (q (q (q (ReplayFast.packedGroup 6 0xde41bd8585004617441f5844d0b9e084c31990df03ee07f41e78609226a156cb5586cd0986127c52e88e30fce102c69a86ed01e22984531933903c103c60358f1d09364342068c02706f20dec13b858500460ac433c83eb098e11343a2838b01e2437c94480d701a204e425b8cd116c103c697f80d50186119407885a30e0209ba1c5c5750e8a26942d142f3804e0de42c2828704ee02b42fe88bf004e0e2c7c282f28717008c6e042f38c921a44a0293ed05520bcc89789e11fad09de1bd8379004e0e2c15b837b004e100498184c709864a042ce80230d2207946e0828f27fa09dc1e5c631047109de3cd87a1102221ac1e58f811ec601b479c82771ee50f2e9f883cb0aad100615b859d06f6009c3488287260645cc0f2940511910f5e6bc8f2b12761b8420140ef80e25472013c02706f60c4409080ef050e05dc1bd831107ae025c3a2920903d60b8cb2183aa87af1d1490481eb015a11b42ba92c102ee0b8a077c02706f6270c3a2920903d60c4409095ed02ee132496080ad081a22fcb21848707c22dbc1d582b124ce0b9446180ad01de1f2ca02922686e310a462140ef8102196c6bc8f2b127603bc3708f191e8d03bea028f6c804f009c3a288e9118648240f781ed0df60adc07782b1255a4bc446583d706e2547422081230e7212f4af6881f1306468a1ebc1f912b50dc60138745056e03bc056828f14ba47f4236895a804f0adc0778023004e3fe452e402780460adc07784010562009c14785fd0d4a1d1452e8d3f050a11d48b584bb12b602b42e88515247e0e8a013c0712a3a0a1c09191c11166260c668802681df03bc3a280ad080223a490486fb03d607b41eb82b125824bc423688cb06e10f5e9bb866d07ae232a200c12109be5474087c02301eb026c14740ef815a45ec22888db00461a946e090c7056e0ac41f5926708261134239804509b201c4788951d050e030c29084590c2e145437d810f024622cc07a8401130611dc3fc8805103613344da80ef0c96194c03644cd91de5782077c9b501de129c50b84f1076e2b7a239c41322f6008c22685d107d60ac415b86a5015a0a3c2fe88bf099a34fc3c58dfb2d5e11cc33084bb1181133605694f3029605142aa94bd154a516425d87788827236c8bd82b124ce0adc01186910b3a196c73984631ff245ec011845112a200fc266831d11fa104c26a84fb1fda01ac11e8a4689f745ec011864d079513564af849b154513366b9860b00d60f045514441899a00bc6538a6518f22c541d9823d088113366bc849b145512be035802e893b26c42d7448b83f23fe2043c087146d108613d897486d7005c0078078868b030c32b4227a83a1b02109c633234506662978198815f468c05740a5814a44b20c2d1fd00e504a60f681fd02c62f4a08ec07324d5021e502837315690196109818480bf3d4476a905a80af015c113859912a1015e02b834500bd015e2b3805700ca021c17091e91df604a2043c0570ace27ac2cc81811a4a0dac04382b3023a465c9cb8a5e868b0a8415981d30b320a3c03289511e22253a094c6d10251017e2b380570b320604692836b0b5a019497892670032017c170834508421a1c364872c88431664692856700ae4bc42b28017050a0a3c0c0836b02120ae21b5c5ad00ca0ac443292f124ce1a1c00c805f07d64d9a113c36b0622089c15883a786ea499a113c36b0622185418b80650b32089c15c82a1051e0114212868a844f16b41598ee7084104762b38565044e0d1408e8919117e38621b5c05728a6166469293c706d60ac41d3436b80ae514c2b380650252065c170960b06d6108615983a7978e176a1b5c36b0b321bf40c08065260a5a2424e8139086612ec13841298b32004400f801925e24a8415980d9051d015e2cc944b0b5a159c21086cb16de12bc1439263074e04a42ed918100ca2f1c159848b01aa038c03180570865122ead88e3d260a46fca26960b067e122a257c5db06d60acc5e344218d96108224ec1110bb50b061ba82c087df01ac79b41b79d6a008c1f740e58d761ccc10a818b077e14a410782c908fe03940db418581ba0612001c52b11f21bac8e58663000511fe107957509f64c7a21fcecb070510961f5822487ef066476943f19a964eb41df8be487672c541ad8ca686e324241ab925b2bb10d8e1e085e8822332ac3a08363022257ea1b1c0ad13ce1ba2195c1f703d60e74094831685b30d8c5af854b29210b460fc84ec80b7093c02d87b6857f45ac6bd424da43e465c974824d2379094e0838041087d071e5688d671591066e6d4849b154d04e601a8021154a39cc217939700ce16ec51a81390fe205641ad8961258a17440cd849b1926067e2f087ab04061f44197419b806a2584962835b02b239cc55280ad1492085c2f087b10f0a05fc3448eaa827300847398aa5085e4e5c15c8a35006a4abc0bb92c5283a0dcc36090e107d629742bf927b0df60fdc4b689e2822319fc35640e78042051a017c11108f600bc27a8af4805f2bd40738c71005e476c42187810272044423d893d2b6e30340648c290266306c9db89c1033504e6017811108f6039c6388c3915ea0f7caad402f95ea2e2c09c8111033e00bc15f419f822211ec61c837109ea0b42017c11108f604e461c837109ea039c638802f029a067c61486d518d614940e3419f86e2) (ReplayFast.packedGroup 6 0x304afd8472816b0acc15b828f284611c423e8c1707f50246046800125ce3ae42b385750ade0acc15b95d3028603dc17280ad00460a3ca118285133211c40428017241627c4605847d00e63f0c0f99146811b00049738eb90aea15bc15982b72ba60234011828f050a005c90589f10ade000415992e71d720234011828f2ba6508c2b38143015a302c33e80230ace572c1af408d80024b9c75c856f05660adcae98143059e0944046828f018205b4afd8f2916fa1eca046c00105660b3c9738eb9056e574c0a182e50512508cae58073182e2c0203bcc1926461afc1ad836e80eb12546bb40218d0617fca8b80012d3204a446540018ef60084357808d056601d431480010ef6008435786c100ee57c2046c2b700022d3a041c073011901ee053828f1b025a6c21a40398092142c2918039014e08ec024828f04d65a6c1508f570b4210149a28f1d0b7e1ff42f182e50d22471c6fe861124be10d444a8a9f191a080c07c829880a301c44b54049809244acaf09405006601ec8784033809200cc2448107225500a6895940500a200a40958155027600d2028c049225600cc08594048053012489580290066022c23a940505ca107c024912b0052022ca0282e5051e00cc0288ffb21e20244218846f014647f48b5848509060674212808281230124019808081170124895802321e2008ca0295e100f712dc028402980520124258912a80530a1c024912b007e04bc8788023229648ec3fc874b280a0b9489f80b5215200a489984310c3a01ec89e875520d100a609790f10046452c2f3808b009244ac05a8191007e48ec3fc85890082165c0568059243200a4834812d227a0f5489c837f119a024411f8241094906460248041006639cc218805900f104be26c912a811744ac19287a3100200fc91d8668809301248a5912b009b008c78195e0809316447af912b112257843fc88030ffa3c0cb008811100a206c3d291c7287e5a1c09790a90116179c2fc860f1f8a191436c8049009a12640c88394809b44ac7af808b1f8a3dec89c8099009a10d40df8107820e45320dfc0991e0600cc038930513060fdc8a2404dac023c0c01992190b6e3fec2e48071084a1bd2024c04d009216dc8994191832206fc198837d056205da0dfc0331ff601c421d8a1a8323068c09d820b06c634fc37d951d008a1e9c09190cb227a0bd4136942e825f44acaf08f5f2c02164444888030f4a50fc781803305420ae40bb90cb05ea4532083d4b502a900ce08380331ebe00043bd90f1006a30fc93b83731386360a019c1070066008c06090f1210a49da019d12b0066019c08380f7229648ec401876d1c7e41a4af08f032d0e501409790a924723f140c882b706f90646081810906620cdc7fd858b008a06fc290412fad360a8421a82b7050e0df41ed808c820f44ac07b812f20d2041c72c8f5e820f04bc89580f7020e3f140c882890f6a4cec8544191820e3f143bd812f2256452c7688190825f03dc2339139099a11e42078f5f020e3f142378289025e42a2207c4672272133423c912b081e452c14490a90be20244710447988ee11e4b3d913288cf119c266c00109aa3d7a233d12b08ce3f14266914b051242a426f808b1ebd137e01190f10c3e1362266d12b099a3d7c30f877b21e21366028940488cf041c2338f5f099a452a26ad12b0066019c0608435229648ec401876d09a9103e03384d902a2219c20744d9a256163c44888030eda019c266843509ab033c7e292392d3642a2266d12b0b1e2244401876d00ce103c266969b228a42a423292391f89103e8958f5f006648ec3fc874b01ee44cc0268dd7072a580426a8477081e13c489f44d581ee3d7c895804d1bae00cc91d88030eda181c0678fc508de48e485482a11e0648c415b968728f51336b3d86070a4611d4066846b22563d7c0198447130e565c14390a8896f187c76844b1abc2187c768877b09132f7c403448780e62c02210d5f108410d0ea38931b0a8507160e281bf0ab5071e0e38e5106850e8e17d83a3040d11ce1498ed11702308c62589cd185d110631d8e0288432d3c3604147828e39ca209ca690a4a298a206c0cf1af5007e9cb805a801f007c00784208803096479642e189121bea046cd49011a35ec20180e90802468a046c1392ba6352401a82151b024b2c3f9878d011a35ec00284031c62595c0b995cf0d0204ac7b7938b1afd02366a48035042a360496587f30f1a1fbc3d68781011a04e4ae985bb006a0acc64492770bb6025c61f85e104d233f411d8d7b1c621a0c1a485df2cae592c1708cc10256381c3a78d84811b04e40464403800a4a0a046c0f71ee23c2c7bc8f67011a25a466e4401a9d6573a1c5d0cd196d0d7e67584b085e750147de42d78e221aacaa742779b922da2137c035027604aa109c5910471078619882d7289905de19883eb07da151a068c62300e502861af8de8804f03444e180a1004e0c6419f895a814303444e182b103f205dc3a2920903d6145401382e9062e174447480ad2c8657b4263894303c218140508465051d0786a11828703c105de109826f02ee4f92137c0270985084e06885d10b9e1d1490481eb004e02b46fd83ab22fe130a068c2b700460bcc068828e83c311bc52e40d186f6009c1bc858501a2297a078cc79047a329a068c277015a034445f85fb004e)) (q (ReplayFast.packedGroup 6 0x20e4417878f0f2a20fc0da91db02de2d32005c0a11b3e2a7c29e8bd701f202ac0548497011236640c5821b191a0f4c00591db01461d6c3c48b4d01a302246cc94a109e2079c6c982ef1991028e29e8bd70142367c54f821b092e02a405580f9191a002c8ed8153169a056c0ac94a102e205bc6c98d0529920de425d871c80170f4c0448d990a7a2f5c0c580a11b3e1cc429189b7107e2104101882f0eb621fc9729575022a002c0ab8b4c8017070400596f1102e2294221862d0539028629d8d808113028454f82b71aa2028c0448d9e817f111c0ae84d081472a7c5a68091032a14ccb5c4089815a14c436480bf056e354405187f7169e05e40028089020a33241dd8bd681470adc6a880bf015a4a0c2018089020a33240518bd6817f2d346f784f1104a364a051cb4d042e1cfc1f387f30f1a1fbc3c086c90a62000416c83e3014e14746c940a181ee066477a4091842a1ccc36c83dd03e20f9c3f9878d108e2f5c05680911cc604fc8ed852b277a367427881bb03c6364c0ba817323820fcc10c8169153e00041894091814e085439986d907ba07c41f387ed10fe1fcc4238bd7027e476c6ce84f11b2602446cc83f30146028473980012ba5028e3ce95d31535028605082150e661b641ee81f107ce1fcc3c68bd71cc614ac994852f25ae34b2050c2150e661b641ee81f107ce1fb443f87f3108e2f5c09f91db1b3a13c46c9868101223664223938b09563b1a048c84723b61fa43c68215079a062c32080e502de03e40f4408d8056020a045c02b00463ca4041c1f90cb500ce1ba859280570004ae992e702860b94159808b011a008c147802b2d3200cc2b185650b9209449058331002e0a141d487190922069421987de80670004b4c8023015a336c219828f055a5a6415b893f00661f7c23791fd08ea0fc405196da806700040248f1d23be106c179402b811a008c0458001056e0244019802b2c020a3c00095d325ce050c056859b0b024b040c2402b8142008c147800105660adcae992e7028602b42fe88bf0056508cae58082805702b4011828f014217f42c08583117e1a9c352803306ee1a44135834b00020acc15b95d325ce050c172827f1c0e00ac03e8eb71c7638c4002957120cd00ae0008f0908de11d4015843d0a46111c05f80d10d9e340a05fc0bf249e1fcc3f480d10292083c9718b9117ae2eb40f1921281a3501411c907920be41ec3d086e11a9902fe5e08fbf190635546a892e50c563ac441a40338142008c14780012ba64b9c0a180ad006617f445f81a7187d00ce01780a10d22008c05f80330c8641ac1238fc6817f008c15b80012ba64b9c0a180ad017e4b0431e40bf804624345be40a180460a3c00082b3056e574c973814305ca0e0c2a0942301a20284017847b020e01cc05f8470820f008c00080f70066190c2e08f611daa41aa068c00105660a3ca1182b701ee17542c195cb00e602d6a028e9e8143000497395d30706150401181432c0211bc0394091811a022c048856d0ac6008c15b80012ba64b9c0a180ad01423df44a29601016a01cc095843f036206ac4868f2723e23abc321830f1fc63c3205ac001137258040a8938107e203a4b548ad3040a0efc49d40a180460a3c00082b3056e574c9738143015a028405a81512be902d6017856d0ac6008c05680e919465aa41849423188610fc166890d208d02868418c3f01d2105a048c08d00460a3c00082b3056e574c97381430b56169cb4f8091284602843ef90830b9e59e4a0e811c8143008c23740918b4e16ac00095d32ade15b42b182b7015a10fc13f83cf073e328418b408d81160adc00095d325ce050c056808d0ac615b404885ad0b56169c2138e610142030414492632d3e000407b81cc8143022c048808d0ac615b405680012ba616b42138e610b5655bc18c828f04fe3282048c08d012202840008f29005e158c2b680ad2ba6109c15b92e7028605449368c3f22f24e0482340a1811a000407b96990b62028421b839a81430004ae992e7011a02442d896992d3e16d40a18f0308720adc1f8800101420adcae98bcd169e352c9d695930362387a048c08d00020adcae992e70286030404896990b6205b4b4f800101ee02d2048c0c1011a15b42b182b70002574c9738143015a109c7948c3f0c4649b48238b42811b022c00080ad0122023406080152bf63bba046c08d0d5e0a3c0468001015a024408c808b056e4b9c7308e07258209fc45f831900020b940568ca1057e4194000926d0d822c041eb8c428123023404580010566574c056969904a2482c191801701220a3c1428565096a1aba05ac39b07e23c0a048c0c1002a57ec16b87de811b022c00082b3056e574c973814301ee02b404680c1051221e400a85d9012230fc1498f02812317641d282cb04a2226413a408d8116000415992e7015a0234960858101225bdc1284091856e0004ae982e50682369c2c1800101ee049c35b800700bd023600082b3051e508c15b95d325ce050c17295cb16b6121a045c00105660adcae992e7028615bc2b38eb9011a02441678251016a22642ea8f29005e11ec045828f22f2508c238807281170004794802f011603445be408b800203dc0458f4714fe413a05ac56f00020acc04882cf04a202349738eb90ace15d415b95d302860b9405683110cee0aeca7f937b016a) (q (ReplayFast.packedGroup 6 0x4c15b834b0002033c01a800502560ca4af581bd2b9e38c46938cc123825aa4a77835120ca1bba012c55d0d02108c351402184ce4472009c2b70042032c067801301560acc012402180420174060828e80bf5a642e6405b86164412010c01300ba00842e680c10002370407b969b00be02840ff80812d2e3ba2010ce19069a00842e64025813e000412f8b431e0658ac58092f1001a3502009c01301ca01d4172805d000210cc00096991b4e420a009c0750156017400980250b96033c06086c109f2173432b84190d89009602e80ab00ea004c012857d044d009602e8025082a0834a1c871f082a4e7a012c05d015601d4113801380b600942e580bb00ee57b4360801b03ba004c3778ca129da22ca012c05b0d5e17442e785bb004a01dcab480012ba64b9c15996ab01a200d409595ed0d82590c0ee854b2c5e3244278903b249e36b468483ab0fe62684699878d02e64a52068c0012ba65aac391405b804a0acc02d80ad01f101de00080cb2cad0096012807680eb02ac02e807501a101de01095d92d3d01d635780010b9e034c06795d3056601dc01288cb064606a411d85c905763c9403a8107005e12546308c272192041203ad32300ea2f146b489db1a3901d624a80751792276c690410786da151408292c70fd6080c24a88571605041656b8b65139a2cba03bc0d30566173c12880ad01f201dc60c836d06aa2c6c35f40f98002033cae980c12d56037c32b86c481a70a0c60b8025804a034c2e8802119b5034e15982ce81a303945ad40ab80ba02ac06880d301cb033c01540d3818213845ad40d19c321d044c7834c81570174060875700ba1b0405580ad014502ae06084ec814700d49d1816508c10176005805d014e033c0658bcf1a9255a439e80a324ee0fa43f9878d02da001471983291a4e381cae740a380ba033c0658d4913562f3c5a280bb018e029c61f836d1d6e3614ae78e310592170c1f98d7e80bb0004056805d043e02a468f405d81460acc02e87c50bb6000437f842080bb028c00080f701565a6402e802b051607fa02ec0ab00ba4e0461f405d8e82230c00096991e524a045ce8e090b5603e41939347002e117c02e40ab81560acc068874101a6039407c87df0c464d1a07cc097015a1c643c88b6e81cb000407b95d91e520e6a069d2671eed034605582b301a2499c35740d180560a2c05180d100020dc436040d18002574cb2a40ab8146000415995d30d06232c01080ab2d7e015c49f40ab83520aec465800b01560c8c145965501a22d446668bd91aaa24ec6cb873b09c50346b2a828b2ad2002c39780d107d21fcc42380d323fe476c2018ed305ce4eb2069c00b092a1c9c46840d197822cdc1c582052a5502ae11d956900160a4c0688d491782355468c8d4b05ce1cec05592af1a9e20fc102883a81a308ec005873d07d21fac3ee80d11a5e2f948fc8d8505ce366a068c00b01562ed463f84950d6634a406d831e81571f7435e93c3053e2e42051c02b1231028600086b7000e049a02fc00101ee017a048c0ad08b1022679580810dc210a2040d05d08023d4a03dc39d01dd01360008080807f02b4096865f0dad00e601c8f55007e01347b083011e8e3d8c03d8f5d26ca1b7c3ff959710d63cc411b8f3b0136131a03dcf551ec601ec0448e6d1e75022601c8f55009a0c047a38f63296a03d40aa407b9eaa3d8ca5a8155008a072ca0282e505ea2c5c79d404d9eaa008c7a387931c823d8a01ccf55007201347b040399eaa01241ec8f210c86181c04495e11e060a1c783807b007211d2044c0491e623d5401f804d1ec2190c811403387d600ca037c2a104c20ae41ba83eb07da0aacaa783a2809f0d841b2847a8017028c5eb800b1a5a013c6cf83b90141013e04882b7270239ca005c04f1992028c5eb8091001604cc68289631b3e02241bd8d9d00de2d32044c0910562323415b8a9f009e33240998d050016258c6cf80ab0112028cb1f92090e8a00bc6ce835d01023d345a640ab87a602246cc80a317ae062c108809104462a7c5a680dd02b21d6c3c480d10889013e0518bd70122002c02780ab03d602841e08d9f1d6a0a2493140ab8122013c0518bd7001606dc6cf83c101432d3404480a32c7e024400580a1056e2a7a027c08901462f5c0488d991a5a0ed405582bb057a341446d8d9d0af6013c5a640ab8112028c5eb8d2d076a36648fc87e10f1a20745a640a381463602054c00101a5028e0488221001602246cc88e312e20adc5a6814d1a5a2a7c66484db1b3e14941db80a1a57a12bc7ae4091812239cc04493810142029c06b8e62814302246cc93811b3e14946a8821d00160284051931f0c0e11d2051c3bd2b5e3322050c0891b32367c2928d51043a002c5eb81f1041e4c7c21e9206812336046a88b4d014202449c08d9e8143000405680d30151002e0508d9f001600045a680a31aa2024429e80a9843e032c68f40a3856e002e7398a9f043602846cf85230112366429e8bd70016354473181f1041e02a498f87bb0bca163424b91d3233a110a005c0a11b3e2a7c29e8bd7011236640c5821b0e62148c1588c8d00160f4c06e80a325ca55d4055854905020e3c96e858d0c96045426791d31042129a055c0891b322f5c0c580a11b3e1cc429183c10772332469681331a0a2d340ac875b23761e2406840a38436) (ReplayFast.packedGroup 6 0x7fe0008aa483e7000452f41f18002437a0f5c001267107a60008a1e83cf00048f241e3800228d20eec001080d07360568dfa8397000470241c1800249ea0dfc0ad117d06f60009304836f02b4a6a4015815a00520dac0ad0d9906c60008aa88357000471e41a9815a1f0a0d3c0011561069600093e68333000454d419180024b120c3c0011569061605685c281b3000406c417980020ae20bac001044905ce0008a0a82e30004534416f800229620b6c00114ad05a60008a6082cb00044fc415d800228a20abc0011509054e0008a6a82a300044fe41498002293a0a1c001142504fe0008a44826f0004521412f80022952096c001149104a60008a72824f0004525411d80022aca08cc001141d045e0008a88822b00045514113800229ba085c001153104260008a46820f000455d410580022a72081c001157103e60008a9281ef000453840f580022992074c00113e903960008aa681bf000453b40d380022932068c00113ed033e0008a52819b000450340cb800227ea063c001141903160008a7c8183000456340bf800229b205ec001143102ee0008a24817300044f940b5800229ea058c001158502ae0008a788153000456240a380022942050c0011555027e00089fe811f0004547407780022a5203ac001144101ce0008abc80d3000454b405f80022aba02ec001157d00b60008a6280570004504401380022a42002c53303a1000601580cb0056033c01680050bb60acc5e3802b015a004c15b8005070a00b406380bb1cde162c19586ef0bb60e0c1a580012aba037c20e840b2ab23bac5fa808f022d00b601580ad00260adc0028383070a01a400080cf018e02ec1438e6f005a58042a68072805b0acc000921f0059001601580cf0176017c02e801306ee01d48cb80231b820b9406382b7000202b404f8719000a35ec03b80a1014601cc20e82350af101de01580cf000a3bac90082b72ab202ec009805d00be01d404f807706ee465c03480a70696000429180a900e600e493581731eb64f82054c719046a0d0a051c02b019e35ec05d801300ea127403b80231b820b940508073046a143416992d51319028600080f70169001601580cf0176017402f8075013e127438c80ad00ee001420c86ef1a8e22ca04fc0ad00ba004c01580750b561a9435380bb018e033c1e7809f03ba0e4437c86390ba2144c81881090cb9027e01580cf01760174009805f00ea16ac03b80ad013e0f3c1bb9197056e01a40008d7b0ba237ec366891700e62e9a04fc013079e150ca1986cd03ba17446bd40778026008c16a86fd089a2dbca19851880bb004c011890d00d2004c02f83770056017403b82870566033c15b800100e604aca3889130a861d6202fc05f002600ac08180c70212148415b837d017602b4309858b0d06033c011834907422dbc83f84c680ef0004b00919700b901d60008433000901a60158013004601a403a9083187e24cc03b852318ae04ac29385eb18a21b24920847b006a00bc0098c31070a044c16a9439189d01de03a8933187e01a4009834b056e315c6188e1f05a2028a03ac0cf005501a60158069019e30fa034c2b700561b6406780130696420c49981650e4500ae15b801300d20004056800500be01dcae98023005601d203bc013000201a4ae9802300560e141be86a501ea0d2203ac38506fa1a941a4828f0bfa332a02fc05f000901a6000843b00090176000802d886a00160058005092a35ec0168be5081a004c0119346805b004c15b8d4b07f235ec1a5800101522f44a7088d311a2470401695d302d202f2016d4c907e6127c4568d88804b008c147400580020094b2b8013056e1cec02e8dfd00ea001465b838b00260adc59b80012cae2f046a492e72ba6008c1a5802d1a9e149c40e94b70f12081441794c9093e1404237400580020094b2b805d002637f40118005025601a49a38bd880d30004b2b80130696493c3f987e925ce574c01186d9005a3b4c5ea8e1f15a6532424f846f087a13fa016c52f017d0016009834b00020094973965700ba37f403a82b32ba60014a70802d00260adc1be868301d20d2446a921f091a08a471892b10f52006417080970a1d00b6009834b249e1fcc3c682b700020094b2b956900ba37f403a80050a56574c03b8137056611dc15d802d168a01a436c80130696493c3f987e90f1a0adc07b8b4b1046083c320845508fd01a60098023088e572a016c52b00260d2c92787f30f1a1fbc3e787810e7603dc0de93830e9e04ec0f18187005a0c3405885951daa1d94359894d17f201a43a4407780260d2ca708b0d09e233141f994c908d2331a03ac013056e008c1458e070a0d0016009834b249e1fcc3c68dfd0566008c002807700ea33347038cae80ef004c0118b511c0e2caa03ac3e3103a01d419389511afd01d66978d851b2e25ec6cd400580024b9c03a8ccd000a2d4203ac18900260d2c92787eb0fba1fcc3f482b706fa0c6c000965725ce01d46608b0d25be331c5cf85270d86140c8fc84f10e4101d6009834b249e1fcc3f4800125ce008c0028b450a764b7c2388b4b087a0c0a002c0130696493c3f9878d03120e1c15b837d27060f8c40e8523000a02fc2cf8d9080bb00ac012c0ad00260adc1a5805d019a031405c80050652573c0128e3080bb0adc02e80cf1a91017639d80a701d2)))) (q (q (ReplayFast.packedGroup 6 0x6c09b9397091e102c21e844b09ae128c0a082471f2a476a0a0c1a30a7a0a040a0902a83fb005411a81f303660bd401681fd0a7a45ba0fec1710d76091c10885391d3a0f4c0fe820e83bf126c00a8235048207cc0d9802d02e21aec17a81690ce61a44155873503be1b842459283048e05bc0e7825703fb0ac409b41e58936005411a824103e606cc01681710d760bd40b486730d220aac0f281fd0c7e1b84245824704223a3c29c41fd802a126c34882ab22c107968b081df8e6a190c31f82eb1ba222340ef88471175075e0fe85c9068d04f60f283c1057901e601385da80b70d9c1d9403d80ce016c71688030f4a01e438e9373067e2c02004c03d0b1e10243fd874d10061df41fe8009027a190c28f855909ea171a03cc1f900f2019c12a4079808601e402c836b0c3e1b041728297055a11748bd82c7097a075c2b987c704ed089e689835b16e10386070802e83f717f41e3416582ca126c58a41c384fa18d208ac115034b126c0054181a5b205e2092d0d52882456a041c0831fa1038e0138178815f01040d781c3057d026619882dc8127024c06a8015046e026429886fc8133024c06a804501320c6419f82348133024c06a80450022044404c8567098612e4057838301b355fc0ff40af802a06040498045002204443a1944b0562089c3858317070102660498041022207ea049c125056614fc29d808b046a00540c08125056614fc29d80d901260a1c0d580e3034a02641468319062212ec11f80af046d08fe62691bd056e1d0c2644125856614fc29d80d9012a024c0d58015024a057c69284bb03020bbc11f82c10a0a139411b841503fd0b061ba8337056d0496159853f0a760a1c0928317056614fc29d8287024a0acc29d93030469049606c8095012606ac071801502220bbc11f85d7066604941c181810e861692159c0150df90a3600a895108ba06ac03c406d85da01b200bc01704920a12144cd730071099e0ba83e484ab501402d424d8b4a0b02113c4c906ea1312038c071062d083601c82670091060e0ba81828133026406c405b843e089c00a825500b611d409c405b84aa00547d89103049a016c7fc820d063208d2126c1e7220a0a243d0879f10d6471c126805b85ca016c156871c8513221494e871d05ca08ca12ac13904aa0054881910512a243ac370820484ab00547fc80410b3a10bc87b910308ee4e5c26990510822202c404886b238e4414045824d8c1a43aa113c21f009a07e41268d95044e0a3a126d10103f2440c3218c1120a20b1470683af10b23ec48e382870bf24252113d69b0861087e7a48f532d2e00e2059c0b30f9107b6133907683331dc43b787d504060cba0b7c16f093632ea0c2c0bd09362f22088c199030a04420ccc02312a20b4411b40c1923e03020c2c1f909c1012e2b2804a82bf01c410f414783da0bea079c01524810236279943481170b946a0405f8ec2017a025c57505b100fe3708ea2802b0064046814705120a340fc861b0c4201341138047007e005425694fd030a540a01fc1f9009a0a3400c803f0116051c023808d051216dcb3c8185033100fe0a3801903f2013402386210c360a34144808d049a03cc2d5804b007e0662079c1f9002a0b84a7e818502bd023600c81f9009a03cc0a380230c3618844ce85db27522c2404640f381e605e2023c14f008d03ce0fc8199272e4ba4079408d851a0232126c02306220062100cc2d05a506160fa92db030903ce14480f283e3126c08a401983f20064011917b0481020e7e58f931f56132c7e74019849a020c00c82df040207e40f842018ade08020f8c0830032008c16f8567049a24fc35781f1049a020c00c82df0cb2159c2b782db03ae15cc274940b03ea0a8422d424d8106006416f856f0046093415986ae849b020c00c82df0ade008c0fc804d0bb21e5c1a986c083e332a43e2401983f207c400c8083049e0b74103c279040d07c61448121004607e4026808303e207e404180230bb6025cb218b2483e33ca41a78aeb0d82095438e408383f2051c0118621010624fc2e993d103ea07b40fe865d0bb657b424881988107008c35781f1028e188430d804d00460934041955f161107c6011804d27a23ca46218afd03e1081e88c8198822f10b408b401fa32e007a092c125040d0c260e7889a85bb0b6c16e801928b90c0e2b98a8086030f4c06e8794813b11bc04e851080df0dd4158824e8003000403740838002020a028c00100a10bd60008412828f00040a342f38002118a129c0010ed1021e000808683cb00040f240ad815a094a0cdc00103350bbe0008424837302b40dc42e7815a1bca070c00101c10b8600087cc85b302b43cc42d7815a177216ac0010f150b4e00086f0859f02b42a742b580020ad2166c0ad06110b260568f2e857f000430b42bd8002182a15dc001072d0ae6000842a856f000422b404b815a012a159c00107c10ab6000841e85570004277429f800213da145c00114e90a0e00089d0850302b469d42458002091213ac0ad08d909b6056882684bf00045ef4251800226ba123c00111010906000895a847f00043454237800239ca11ac00114b908a60008a04844f02b44e942258002196a111c0ad1941087e0008f10843b00043764219815a4e6210ac0011d19083e0008f9c841b0004333420b800234f2102c001156d) (q (ReplayFast.packedGroup 6 0x11c0bc80cf022204bc07d80a3004e0242051c52b0a4a050c2848148812300a402380cf01fe0244051873b02960424080855110861e049a880d301e24bba080c0a30212052c278816d01a503c61a586ae812304240bc8047019e009c1d64047827e051409f80f1022e1a4409b801501f6046c2e2806700520dcc24a8127091606cc1a2810105a604b432880110ce219cc023809101a503c609f813701f6046c39a85c509b604040a6802906e613d424a812705ae0524293883b0316194441f87050ce620bc90280d30a0610f4078414d827e051624d811a827f04dc0a2849b01fe05340a287350b8a00a41b989611e2e04fcabf80d2829b05140a5c4950936049a0a2c0a31606002c24b8c97028a16ec9a88c99110622820a2c7370146125c64b8961292e31f4abf8c9882832bf40084137834a0422096c0f300d656dc067411b814601ac5814117825e01ac5834101828601ac56540ff8436085c01440fb825a126c64940f381f6057205fc3750d8102ce0a6804b83f2006c025814500221c6c1ab917b051e0bf445e8ee08097052c00d80d10e363bec94b80bf0326390c110870f04f209fc059401b8096006c21940cb82f204640fb938c8037034400d802702f2590cae395ed005607e4090809d001e03cc16d8683019503ceaef801a813b1b1c42e401b80560344af69643004e05e402581f900361bec04e885d232e16e4022822b0f4e47a4b448270813b05e408881f9001e1e9c022811b0852018e07081e2803700ac06881212bda009c0bc81f9029e05ec00d806304460abc15b84191fe2027200dc02b029e0344af69643004e05e42e785d103f209ec007828f00360d4472b81b681970484aef82810bfe0b6a04ec111013a012c15895ed005607e442e800f0196088c20c81fe8197046c21481e2813b012c219401b809610cc0bc95ed0b9e486c67091a3055e446400d8182809710bc09c804b013a0c0c065409d83f23fe414b404b8632010c2e8842f0272012caf681f90c3e070402a8053124e009c0bc817504ce0adc0e1809c8097012c9cb899d02f1003e007817881d300bc113837306ba2c8a05ecf6d04c64412047c1b101e501de28b8f8680d300a42788102802701a403b8101002601a4278849b1ad501de03b824502da045a034c01300ee045c122816d011e13c4014401380ee004c08b81b904a1004e16180bd2ad203fc5138551107e20bc1228185026e126c03480e9002504de12280bd030a0b0cab480ff144e154441f882f1aee35c4074d2e5087a03a2080c49b167d03fe122818104a103e60b18167059e3e4202bc05724fd03a62478178817f09e40bc407780ee35d412880f90436091408b8015020202fc59f84f500d6036c1c1957f03664e046b587af01fd02fe03b83de817b0944245811680ef045c24d8077017e094412280150366122c00980bd0a4e03a44a88068817f04dc080849b00ee17141288245022e004401489272702085432886710ce619d404780bf02d6483a09bc49b04150466a5d8178820330c40708c2e81f7126c01740f590ba05e2068c31122f60042065c31505d2004205cc6dd049a004204fc0110ae20d6202dc0270d5d00ae19f8319002100a601a8029013e03d4015805b01724e0408c80150495031e00a8474805300a407a802b00b6149c05c40298052032c063811881971b2c9a740c780b608740b9873b00520ac4068862b07a6005407a802b01721aec1798229019a031c07480110266032c33a853910f6077441886b52d6503a635d83c10612497a066c0270e8a10ec0b694eb04be079c2d182948053054402d80b9270204641dc81730e5e005407a802b05620344074802906125bc2014c05b01720ee40b9872f01ea00ac361801504520bcc32181cf00521f043ec8257004e031c8cf8673019655fc06640f5802a08a40d9803480b7016c01a40f1893e1054a8f84e70e3e124a02dc48b05e5004600880f1194e0f4402d87370d2207cc120823501ea086c00a8b15180213d40ac81b30916338c5d2883b2a8a210c07d91d081e3016c39b869103e6090411a80f5043600540d9848b2afe338c5d28cdf11be062c41d8843109620a458a80f502b61374180840b272e31e202dc96f026e05bc3a280271cce25bc09b816f162a03d4017806b004e07cc12082350436329c02d801f02b20ac463c80f101ba066408080a7091605b412f8ba5266e3e5a09bc96f022233a4120823502820efc09b414192de044467481f3048208d400a92c70fe606cc2458ba5039e338a09bc48b174903b6364853101e5036e01e821e805b087c00ec03d0099004624d814112de09040fc823503e606e40d98171005a00443a2816f0916091c107801c8023050412081a912de08d40f9816d02d207e40d9802d037205c40b281eb02b600441a584a104ea15d422482cd091e11ac06d81370a7a0f4c2228246802325bc11a81f302da05a40fc81b303d605940dc817105ea085c45d884310521e0495586c125de04c403385a3087610cc2e785d1079e06fc346840b059a086430080ed1502004415d85c905cd06a64b781f329d618ec071416dacce599464781a88283126c12081f302821054abf8431086605b42dd806712c205920a0c015046a254424d81690ce61a441558015046a09040f981b3005a05c417a86bb03ca077c0fe86270c56) (ReplayFast.packedGroup 6 0xdd41414029804e061c1418375002255fc0ee90c7021e15fa00fc25306f2044a002c01f018e148c014808701fe011c001849b000a0d2c0bc862b0e760074135829b0f7a1f043d6884704d2154403384f1005e01e40718433030e1054083402f80ce000c0bc801d002a012421d825306f604447fc813d03e100a604380ff008e000c24d80050c561cec00a85bb0c86007c135829b0f82211c2a884f10052487c0a38261086213ac08240299efa1c9483c8807280a097c1828fe4803f005414740058122000e00e8179000a2dc401e801d000a2dc40bc800300220dec02d4003800a05e400e8b7102222dcc3a2801f008e021c001802d11d22b6c00583c1003657fc9298d532c31000e0888b730e6200a406e8b6712020de4591823d02c219ec19685ed0fa61f5c383862f10fe1efc14c800b005e2b6c1e08002805f122c01a400582f2007c00e804701fe021c01780b100d2040c088803d01521b04031837b06f202ec00880ab065a1f6400288470dc60172017c179003e011c043806b005e044401e802d06f60de400894a3092e002c02f83ef0efe1e0410187d110860cbc68a8d0b011a41ba02fc4f1033603346dc403d8696016a017c04702f2007c00e80871b8a056c005802f0696027c07481331a8600f45f88927032100f606e83d301fe06243ad876f00ca029c01e402f82f2007ca58801d010e002c6e2815b008e0374035801501fe05fc3bf87830f02080c3b9884300ca0644053808d051e154413587030539007e00f801d008e021c01781870162094c035957f26a203a468985bb02b2067a017c00b005e1a0400d86b10e8a05e2017c68101c605e41f686a8803f00745b882f30452038c9a8401d80e600d411482f300be1a44023801d069600bc00f807509162b6c34e938116e501d6008837502f1007e0438b230702007c11e82e5280a41ca017c34b002a011c04394b1082a55fcb599351091606cc2198b23093e16ec56d8b6b00ce08f49c0826916e61bdc3d8401d80e600d411482f300be1a442458adb005e1b0400e968f296100be039822905e600a402f869107be03a4017957f02660324598407380ea017c039800b0b7613d402f8015010e023c0338431081601648f0855302060a3c20a8ff10141023e7a089b880eb017c043807300160dcc035802d008e16ec27a8179017e037400a80ff00ea0054291808d01463a0c04784b31b6902fe3138709010e0dcc035802d0902125c27a8737002a03fc05195ab02fa210c422878111121dcc0bf92ef00ca029c05f80c500220dd4a5193511a1d031609d949d09164d1c5f940bf83fe342cabf819a81470054291808d011e04ac29585271b6a36bc99e8864811f148c0e8845d24a102362458015011a023c29580ed03660812047c015036607a2046c01512a22fba039c4f5010e0dcc02f8737008e05e4046806b292e01cc240800b0e1219443508523111a1e143ba83ff00ca04c405381ad03aa07a45f5957f1761023602f808d0142023c05485250a56017428480ba811f028400a84db011e02ea046c4f5010e0dcc02f804701fe56ac3288843107e19d43398889040602ac081869f011a39fc11d8857001655fc08e408d802a004433280a901da512c22e805d02ae396c05d407389ea021c023801501fe03740398075ab5620fc42282030ee601d2039c05f010e01ac005804709021cdca4b84f5002a148c04686fd00e64504b4b9160811b03741b9869f111a221c3ba820300eb063c0324073892e1b7c6df8d152afe371a02fc04707a603fc043862b017e126c0148f9b02f20dcc24d85c50e6e033c03a80c5040a017c08a93592afe01cc339808d0ca204c42918715040101d606784f506e6126c2e280d901a601d4ad58647108622244ae86650dc23dd203ac5230a5601d4051897b0401034e08580d301ed01d60cd80a300e9033e00a944a817f05e424d802909ea011c0438f9b092a03fc31583d3002a02fc089815301ee04a40d9895101be0314292818d0a7256ac338828b2a3e20fc24f8c12817f021c24d802906e6033c27a80be81b313d439b8673102651bc36d8650819f126c01484f5010e0dcc34880cf0022126c01484f5010e0dcc2e280470c561cdc1e980ff01b219cc046966b102651bc328813b026a223436d882b277613f4327852d09510366008849b005213d404380ff002a0364ad588431112257433280e101a646b44a881ca81c3005411b8951022903668d68523002a069c0cd81050366122c23a80930401034e06c80e4819f0e0436040a3844225c2043c1e301c20892031c34b06f6076c008400f81f20cf400782c8807b00f4031821f01fa3ebc7d896971f75018e01e802f00c6028c09980870936033c1b98b312afe032601a849b12020b9400a94b1019225445b940cf814604cc00a819116e2350c0358039077225446e6403d802a00f41b5805b010e028c067802f8022027c017836909362dc2067c2b1051e04cc16a94232ac215b48d181ef0cde075a051c49b01d1023e2918527011d00be0178091893600a2023c0f30122011c08880a309363272051c0910146126c58140a3812205e4023806b014600b406787452cd20dec00880fb002a126c7fc8b971bce3262051c09106b6028c24d8c7c814705e402380cf2bfd011e04880470145033e048804701c6028e24d8c9a8123))) (q (ReplayFast.packedGroup 6 0x114401d95e0804b003c29a4023801e32d2010c011001e008402482ed2bc2434a010c0b72bc20044007803705da410a00fc00f0006076200cc00f060e01b2007c00f0022007c01280870032176c38d8021054201fc01580b3021a047c15a40218042021a00dc2b107090066007801f004a009c010801b004a003c00c885d0056048445e951c8043003c00f80190022008401181210081008e001875302aa0c2c47e4021800610a418380808037074c04c86b9039a24fa007c01f001e000c01085db00364864219401b85ca003c1878087280a006c00180231b820f2c3d0886b0f3620440128291005e3a8c01a8cf90abe192c01493e5070e09e413982308053000c7b2825b20e10086001801f001e008c6e082e5061e0f2c3d0886b010e009434886a70042173ca028029054e0f3c0e681e08053000c0178ea30a6e00d2010c00f00360c3c012820722e9006e001800f00463704172830f07961e7c8e387a110d6021c1989405005e3a8c3068034801f009404380030562007c172800f004207e400d8dc11132087c01882390f421e7c43591c716023bb4a02860d01790086007802500060ac4009801f05ca176c04b81112c86065cae3926d022a087c15e83bf1601003e01280870562007c18c82e50596003c00d80b30042015c01440218026000c010400f8596021c01280030562004c00f831905ca176c08895ed0d06082400a800f00430084131829f1601003e1588121013a003c2ef40218072151410f401f8042007c01282b1005a021a01dc003041900b6008800306fa0cc407596008043021c010801f004a0ac41c1924b29d60ac4187930b09861c049f29223271a032c25c81f524325952010c01f05ca0cc4a028042803f0094158801f0022004c00186af009e087c0438f03060e0082012c02d004a008c01e81210076010604d80ef051d00ee016802502f205dc00880410075010e021825b03d9010e0018f228083000c0758086807b00940bc8177005a0044001875307ea0554af094b511f900ee0019601010d00de00186d2805b009401182e5061e05e41ee837502ee021c0018dc107961e843f294051d4600bc01a86e1005a0f1201ac0031ed6096c83c402f80063a52016c38722e900960168025000605e401588e9010e00d40178b08806b012c03c402f80061bfc5fb93a8805b00ac0128179002a000c0a0802d004e1c6c94b8efb0486512c37d808704ee4bc4044402d82821abc00186fb010e3ca45fb921f2abe093a012c17905ca007c03c8087280a2f1c0124029a80a009200fc0872d0e007a012c0031dd2489c6f5401f800601da004c30b27a9000e043800905ca501401781c100b2010c30f800905ca01340fc836b0006019c01d802520be44b4a10912104b24a7400f8139005a1e6c0fd82bf0e964dbc2884025807600dc01781c100b2010c30f8009009a07e41b5800300ce00d401490790272096423784751b8200b42fd84bb061e0afc2888125272e00941c38e24807700bc0e080590c3e002402681f90006019c7e98f930272096423a802d09760c3c0414035800600bc0e0805900aa010c30f800905ca079c1b5929d0f361e843cf874b10d61f948e3801f006a05e41ee803b058a067415f92850dc20f141e4838703460a149969561034215b42ba8393118a1a3a01dc1c100b2187c02681f906d604e401383c722d6183423b9198806b007c01781c100a6187c026806705460ac40098061023200b4162801b01660cec1d881c6805f00240268003063200d4004802f05ca01340fc8003007a417c896942102aa3ef4893912f253a04e4217803b0f3611bc89091250e9610441478477073100f6001804d03f20024172802f007a0c6403083dd21c244c46e0831703ce0aa43d0879f10d61f948e380410e360b8c1c383c507860294306838d089d01066e082a90f421f948b389a90d3200a201ec5bb250a508428d901b00521a4c3708973110900d600082b4805f5a1c004c0030022002401783f48013004400180090ea600be02681f903ce08cc01e825e80130044116822f009a07e40f3836b0006002430f8233055a1024401876d005e018401a803da9e604e201ac1a3045a0124470825d1c6a4fdc81a90610c060bda017c04b1da10026008800300ce007c0aa82ff061600b4030800904de00bc9818763296500be02680610022079c21780270e364c0c2b98294801301340fc81a312ae002409c842f0e523392004c011009a07e40248fc90afe00248a7401f809a0ad4001c01f00ce013406d8589008201840ce8553057e0fac02a805300b2000c0d781c5015e216c0ca80b90e3e02b431c802f21c2130418b402f8022561c98140038aa60164029801f00ce013406d806107d6010406b80030022148418193028007007c033804d01b6018401182b1008e365414382e506f64384a02802f061e00f411e8003006900f683c905f208641ec43e9036806b007405a40038936000a017c06701b601841bd8553098e11944f1801d030d00a65fd9164803f0d2c6ca801f04ca012417c94050589007e1a581390082007c1a580d70116501200fc04d0036039c09c82590082079c2a98d9500aa41e4b1d907b0d2e417c370809306720304220826c800b021c002825d003a05e404380470006126c002802f047a007c014825f00921d4c008402f86f6) (q (ReplayFast.packedGroup 5 0x44043800500020a1c004800b06f604441bb800f00e2000c0d59673237e01f401d400980020a1c00380870012002e0078003280a006a004c001000e004400780710476000414380070022021c1a58005001e06ac037801302f2002414885bb00ae0c5c6e08637008a01440de956908a602144cf940500620a7c896823921461a6c91a4009800e0004043803b000a06ac1438011001e0c5c02281bd08a6024c04a9405137a0c8415880328003001c0438011051e00040018f091b8208e43d1880100121e8443594050002003c001915f006a0cd47514009800600e401794c711f9001e0438005001e000c172800702be0a3c00481fb00320a2412d831d05424a842d6861501ea1724933800d002e0fac42d85208013006401d4007801e4c0a002c00f01a2001c06b8287000a003c005808700120b941bb82b906f6501400f85d10b9e143400e82a7079e06d40ba8654803f0ddc00193530085002600380d70016021c00780030022002401380e300320a24981825b063a0a940ba807a80170d2c00380d501ae030c143800f010e002c1729405001216ec18b8dc1003a08ec02b801f0562004c31b83832ad20c6c124899f039238bc018829f024625fa00fc3a702f100760078003003708c401a915f005e21f4751400b810e001c00780030022002c00c82892606096c25f831d0b5a172403d4007801e034400382e5280a000c14780011e12021c01a802f04261e843cf8ea310d60e22003c00f00060044003801d10ba006400d8288803b0074002800301c610ea00ec0070022003c001828f001607ec00c82892606096c25f831d0b5a2174950869524ae1bea005c011000a097c00f4009800a000c21d4007802257840078003123a008c0038024800b003c068800501ae0a1c053800f06960024172801d02220decab480130016501408a95e30fe61e3418b813100560efc15e80288057000c01c912d057a1b940dd4029801e000c79e8f6b1e6621f47b6401d800a002401482b1003a094a014c2e5280a021c2ed803b01ae003c0bc8383008609240e480930525002600280d7050e0044043802902220024013803b05e2047c00f4009822200441a580d7050e029c00780030026002c373948300721fcc3c69303001203bc15e94e9116500a600885db005100160028021801e0342002c003051e00141728001280a00840888115010e00bc01f803480430b94a0280010bb6010c0434005801e000c008800500f20064228828901ea578400dc25b0639001600d8111022a0a3c00180050562217413c8d8b0041006e00d8004804300ec0108038803f003c6e78ffb0a16007a014c00f0032) (ReplayFast.packedGroup 0 0xa8021000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36128 : (runProg 6 (evenMask 217) (s36128,get4 s36128 0) p36128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h48 h76 h82 h84 h86 h88 h94 h98 h104 h106 h108 h112 h120 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36128 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R Z7108 u98 98),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R (R Z4741 u36 36) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5222 u84 84),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2744 113),(R Z6084 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3848,(R (R Z7391 u108 108) u122 122),(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1058 86),(R Z4839 u36 36),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1993,(R Z5445 u38 38),Z1993,Z1993⟩,⟨(R u127 Z3050 127),(R Z6456 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4111 u76 76) u120 120),(R Z7649 u98 98),(R Z374 u24 24)⟩,⟨(R u18 Z1303 18),(R Z4958 u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2317 u47 47),(R Z5611 u36 36),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3233 63),Z6713,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z591,Z4462,Z591,Z591⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5063 u36 36) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2540 113),(R (R (R Z5758 u36 36) u38 38) u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R Z6883 u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,(R Z7144 u122 122),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z4762,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1808,(R Z5247 u84 84),Z1808,Z1808⟩,⟨(R u86 Z2798 86),Z6156,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R Z7433 u122 122),(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),(R Z4866 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2095,Z5510,Z2095,Z2095⟩,⟨Z3096,(R Z6522 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z440 65),Z4182,(R (R Z7688 u94 94) u98 98),(R u65 Z440 65)⟩,⟨Z1350,(R Z4983 u76 76),Z1350,Z1350⟩,⟨Z2347,(R Z5660 u120 120),Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R Z6768 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,(R Z4542 u120 120),Z669,Z669⟩,⟨Z1492,(R Z5106 u38 38),Z1492,Z1492⟩,⟨(R u49 Z2597 49),(R Z5790 u38 38),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R Z6935 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R Z7321 u94 94),(R u65 Z62 65)⟩,⟨Z924,(R Z4783 u84 84),Z924,Z924⟩,⟨Z1886,(R (R Z5269 u36 36) u84 84),Z1886,Z1886⟩,⟨(R u40 Z2865 40),Z6260,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z282,Z3990,(R Z7577 u122 122),Z282⟩,⟨Z1248,Z4897,Z1248,Z1248⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R Z5542 u36 36) u38 38),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u63 Z3139 63),(R Z6564 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4250 u84 84),(R (R Z7725 u94 94) u108 108),(R Z484 u42 42)⟩,⟨Z1388,(R Z5010 u76 76),Z1388,Z1388⟩,⟨Z2394,Z5701,Z2394,Z2394⟩,⟨(R u127 Z3291 127),Z6815,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z704,(R Z4600 u38 38),Z704,Z704⟩,⟨Z1519,(R Z5138 u36 36),Z1519,Z1519⟩,⟨Z2658,Z5837,Z2658,Z2658⟩,⟨Z3542,(R (R Z6987 u94 94) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R Z7345 u94 94),(R u65 Z129 65)⟩,⟨Z980,Z4820,Z980,Z980⟩,⟨Z1923,(R Z5291 u84 84),Z1923,Z1923⟩,⟨(R Z2961 u122 122),Z6338,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4062 u76 76),(R Z7624 u108 108),(R u15 Z317 15)⟩,⟨Z1286,(R (R Z4922 u76 76) u84 84),Z1286,Z1286⟩,⟨Z2231,Z5576,Z2231,Z2231⟩,⟨Z3195,(R Z6628 u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),Z4374,(R (R Z7761 u98 98) u108 108),(R u15 Z531 15)⟩,⟨Z1405,(R (R Z5033 u76 76) u120 120),Z1405,Z1405⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5724 u38 38),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3357,(R Z6837 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),Z4692,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),(R (R Z5162 u38 38) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2701 49),Z5994,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,(R Z7063 u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R (R Z7118 u94 94) u98 98),(R u1 Z12 1)⟩,⟨Z758,(R Z4746 u76 76),Z758,Z758⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5226 u38 38) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2755,Z6106,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z199 1),Z3860,Z7395,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4849 u36 36),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2022,(R (R Z5464 u36 36) u38 38),Z2022,Z2022⟩,⟨(R u127 Z3061 127),Z6482,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4118 u76 76),Z7657,(R u88 Z393 88)⟩,⟨Z1307,(R Z4966 u76 76),Z1307,Z1307⟩,⟨Z2326,(R Z5619 u38 38),Z2326,Z2326⟩,⟨(R u63 Z3241 63),(R Z6721 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4476 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,(R Z5068 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2544 49),(R Z5763 u36 36),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z6900 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R (R Z7166 u108 108) u122 122),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4769 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,(R (R Z5255 u84 84) u120 120),Z1814,Z1814⟩,⟨(R u63 Z2814 63),(R Z6166 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z249,Z3885,(R Z7441 u94 94),Z249⟩,⟨(R u88 Z1165 88),(R Z4871 u38 38),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2108 u42 42),Z5519,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6534 u98 98),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4202 u84 84),(R (R Z7693 u94 94) u98 98),(R u65 Z449 65)⟩,⟨Z1362,(R Z4991 u76 76),Z1362,Z1362⟩,⟨Z2358,(R Z5664 u36 36),Z2358,Z2358⟩,⟨(R u127 Z3263 127),Z6776,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z685,Z4550,Z685,Z685⟩,⟨(R Z1496 u94 94),Z5114,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2622 113),(R (R Z5804 u38 38) u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R Z6960 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z7328,Z88⟩,⟨Z960,(R Z4804 u38 38),Z960,Z960⟩,⟨Z1900,(R (R Z5275 u36 36) u84 84),Z1900,Z1900⟩,⟨Z2912,(R Z6276 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z286,Z4006,(R Z7584 u94 94),Z286⟩,⟨(R Z1260 u17 17),(R (R Z4904 u76 76) u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2189,(R (R Z5548 u36 36) u120 120),Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z6580,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z502,Z4326,(R (R Z7729 u94 94) u122 122),Z502⟩,⟨Z1393,(R (R Z5015 u36 36) u76 76),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5708 u36 36) u38 38),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z6819 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z712,(R Z4616 u38 38),Z712,Z712⟩,⟨(R Z1526 u22 22),(R Z5145 u120 120),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2669,Z5862,Z2669,Z2669⟩,⟨Z3559,(R (R Z6991 u94 94) u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z149,Z3817,(R Z7350 u94 94),Z149⟩,⟨(R Z995 u24 24),Z4825,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1970,(R Z5302 u84 84),Z1970,Z1970⟩,⟨(R Z2988 u42 42),(R Z6412 u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4072 u76 76),(R Z7632 u122 122),(R u79 Z335 79)⟩,⟨Z1291,(R (R Z4926 u76 76) u84 84),Z1291,Z1291⟩,⟨(R Z2238 u108 108),(R Z5585 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3199,(R Z6672 u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z556 79),(R Z4388 u38 38),(R (R Z7768 u98 98) u122 122),(R u79 Z556 79)⟩,⟨Z1409,(R Z5046 u76 76),Z1409,Z1409⟩,⟨(R u113 Z2528 113),Z5731,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z6845 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4722 u120 120),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1631 u24 24),(R Z5169 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2712 49),Z6016,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3613,Z7070,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7125 u94 94),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4751 u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1788 u36 36),(R Z5235 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6128 u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R Z7422 u122 122),(R u1 Z213 1)⟩,⟨Z1129,Z4854,Z1129,Z1129⟩,⟨(R Z2028 u104 104),(R Z5475 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3071,(R (R Z6494 u94 94) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4142,(R Z7680 u108 108),(R u1 Z414 1)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z4971 u76 76),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2330,(R Z5640 u120 120),Z2330,Z2330⟩,⟨(R u127 Z3250 127),Z6735,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4494,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1464,(R Z5092 u36 36),Z1464,Z1464⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z5774 u36 36),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3460,(R Z6921 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3735,Z7294,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R Z4773 u84 84),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z5259 u38 38) u84 84),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u63 Z2826 63),Z6242,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3907 u84 84),(R Z7450 u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4877,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2115 106),(R Z5523 u38 38),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3122 u108 108),(R Z6546 u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z459,(R (R Z4216 u36 36) u84 84),(R (R Z7700 u94 94) u108 108),Z459⟩,⟨Z1369,(R (R Z4999 u76 76) u120 120),Z1369,Z1369⟩,⟨(R u106 Z2380 106),(R Z5672 u38 38),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6782 u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z691,(R Z4568 u36 36),Z691,Z691⟩,⟨Z1503,(R Z5124 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2633 113),(R Z5810 u38 38),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3514,(R Z6972 u98 98),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R Z7333 u98 98),(R u1 Z104 1)⟩,⟨(R Z965 u84 84),(R Z4810 u120 120),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1911,(R (R Z5280 u38 38) u84 84),Z1911,Z1911⟩,⟨(R u49 Z2930 49),(R Z6292 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z290 86),Z4026,(R (R Z7592 u98 98) u108 108),(R u86 Z290 86)⟩,⟨Z1267,(R Z4910 u76 76),Z1267,Z1267⟩,⟨Z2197,(R Z5553 u38 38),Z2197,Z2197⟩,⟨(R u127 Z3164 127),Z6596,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4338,(R (R Z7736 u98 98) u108 108),(R Z506 u76 76)⟩,⟨Z1397,(R (R Z5020 u36 36) u76 76),Z1397,Z1397⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z5714 u36 36) u120 120),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3322,Z6827,Z3322,Z3322⟩⟩,⟨⟨(R Z720 u94 94),(R Z4638 u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5149 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2687,Z5942,Z2687,Z2687⟩,⟨Z3572,(R (R Z6996 u98 98) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3828,(R Z7356 u98 98),(R Z165 u36 36)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z4829 u38 38),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z1974 u104 104),(R (R Z5311 u84 84) u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3018,Z6436,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4084 u36 36) u76 76),(R Z7640 u94 94),(R u79 Z344 79)⟩,⟨Z1295,(R (R Z4931 u76 76) u84 84),Z1295,Z1295⟩,⟨(R u48 Z2249 48),(R Z5598 u36 36),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3211,(R (R Z6686 u108 108) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z575,Z4416,(R (R Z7847 u108 108) u122 122),Z575⟩,⟨Z1413,(R (R Z5054 u76 76) u120 120),Z1413,Z1413⟩,⟨(R u113 Z2532 113),(R Z5744 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,(R Z6858 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z745 79),Z4732,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,(R Z5190 u120 120),Z1659,Z1659⟩,⟨(R u49 Z2719 49),Z6032,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3617,Z7079,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R Z7129 u98 98),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),Z4757,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1798,(R Z5239 u84 84),Z1798,Z1798⟩,⟨(R u86 Z2788 86),Z6140,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,Z7426,(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),(R (R Z4859 u36 36) u38 38),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2040 40),(R Z5496 u120 120),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3091,(R Z6512 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z424 1),Z4166,(R Z7684 u122 122),(R u1 Z424 1)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z4979 u76 76),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2342,(R Z5653 u36 36),Z2342,Z2342⟩,⟨(R u127 Z3254 127),Z6745,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4522,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1470,Z5102,Z1470,Z1470⟩,⟨(R u113 Z2568 113),(R (R Z5780 u36 36) u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3467,Z6928,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z7299,(R u1 Z42 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4778 u84 84),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5265 u84 84) u120 120),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2850 127),(R Z6250 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,(R Z3974 u76 76),Z7465,Z275⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z4891 u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2135,(R Z5533 u38 38),Z2135,Z2135⟩,⟨(R u63 Z3126 63),(R Z6556 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z470,(R Z4234 u84 84),(R Z7709 u94 94),Z470⟩,⟨Z1376,(R (R Z5003 u38 38) u76 76),Z1376,Z1376⟩,⟨Z2384,(R Z5679 u38 38),Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R Z6792 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,(R Z4584 u36 36),Z695,Z695⟩,⟨Z1510,Z5130,Z1510,Z1510⟩,⟨Z2645,(R Z5825 u120 120),Z2645,Z2645⟩,⟨Z3524,Z6980,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,Z7340,(R u65 Z118 65)⟩,⟨(R u18 Z972 18),Z4815,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1918,(R Z5286 u84 84),Z1918,Z1918⟩,⟨(R u113 Z2953 113),(R Z6312 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z295,Z4046,(R Z7604 u122 122),Z295⟩,⟨Z1274,(R Z4916 u76 76),Z1274,Z1274⟩,⟨(R Z2211 u47 47),Z5560,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3177,Z6616,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4362,(R (R Z7754 u98 98) u108 108),(R u15 Z518 15)⟩,⟨Z1401,(R (R (R Z5026 u38 38) u76 76) u120 120),Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R Z5719 u38 38),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z6831 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),(R Z4682 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5156 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2697 u84 84),(R Z5986 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3578,(R Z7015 u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3832,(R Z7360 u98 98),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1051 86),(R Z4835 u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z1978 40),(R Z5428 u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3036 63),(R Z6448 u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4098 u76 76),(R Z7644 u98 98),(R u40 Z357 40)⟩,⟨(R u18 Z1299 18),(R (R Z4936 u76 76) u84 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2295,Z5606,Z2295,Z2295⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6700 u122 122),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z586,Z4428,Z586,Z586⟩,⟨Z1427,(R Z5059 u84 84),Z1427,Z1427⟩,⟨(R u113 Z2536 113),Z5752,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R (R Z6877 u108 108) u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),(R Z4737 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5212 u36 36) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6062 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R Z7097 u98 98),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7115,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R (R Z4742 u38 38) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5223 u84 84),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2745 113),Z6088,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3849,Z7392,(R (R Z193 u76 76) u84 84)⟩,⟨(R u86 Z1059 86),(R Z4840 u38 38),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2015,(R Z5454 u36 36),Z2015,Z2015⟩,⟨(R u127 Z3051 127),Z6460,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4112 u76 76) u120 120),(R Z7650 u98 98),(R u88 Z382 88)⟩,⟨Z1304,(R (R Z4963 u76 76) u120 120),Z1304,Z1304⟩,⟨(R Z2318 u47 47),(R Z5612 u36 36),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3234 63),Z6715,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5064 u38 38) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2541,(R (R Z5759 u36 36) u38 38),Z2541,Z2541⟩,⟨Z3436,(R Z6890 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,Z7149,(R u65 Z30 65)⟩,⟨(R u79 Z792 79),Z4763,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1809,(R (R Z5248 u36 36) u84 84),Z1809,Z1809⟩,⟨(R u86 Z2799 86),Z6160,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R (R Z7434 u94 94) u98 98),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),(R Z4867 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2096,(R Z5511 u36 36),Z2096,Z2096⟩,⟨Z3097,(R Z6524 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z441 65),Z4184,(R (R Z7689 u94 94) u98 98),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z4988 u76 76) u120 120),Z1355,Z1355⟩,⟨Z2348,Z5661,Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z6769 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,(R Z4544 u120 120),Z671,Z671⟩,⟨Z1493,Z5110,Z1493,Z1493⟩,⟨(R u49 Z2598 49),(R Z5791 u38 38),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,(R Z6936 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R Z7322 u98 98),(R u65 Z63 65)⟩,⟨Z934,Z4799,Z934,Z934⟩,⟨(R Z1894 u38 38),(R (R Z5271 u36 36) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2871 40),Z6264,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u86 Z283 86),Z3994,(R (R Z7578 u94 94) u98 98),(R u86 Z283 86)⟩,⟨(R Z1256 u17 17),(R Z4901 u120 120),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R Z5543 u36 36),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122)⟩,⟨(R u63 Z3140 63),(R (R Z6566 u98 98) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z491,Z4314,(R (R (R Z7726 u94 94) u108 108) u122 122),Z491⟩,⟨Z1389,(R Z5011 u76 76),Z1389,Z1389⟩,⟨(R Z2398 u112 112),(R Z5705 u120 120),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3294 127),Z6816,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z706,(R Z4604 u38 38),Z706,Z706⟩,⟨(R Z1521 u22 22),(R Z5139 u38 38),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2660,Z5855,Z2660,Z2660⟩,⟨Z3543,(R Z6988 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R Z7347 u94 94),(R u65 Z130 65)⟩,⟨(R u18 Z984 18),Z4821,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1958,(R Z5298 u84 84),Z1958,Z1958⟩,⟨Z2972,(R Z6348 u122 122),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z320 15),(R Z4064 u76 76),(R (R Z7626 u108 108) u122 122),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z4923 u76 76) u84 84),Z1287,Z1287⟩,⟨Z2235,(R Z5578 u120 120),Z2235,Z2235⟩,⟨Z3196,Z6660,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z550 79),Z4378,(R (R (R Z7762 u98 98) u108 108) u122 122),(R u79 Z550 79)⟩,⟨Z1406,(R Z5034 u76 76),Z1406,Z1406⟩,⟨(R u113 Z2525 113),Z5726,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R (R Z6838 u94 94) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),(R Z4698 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),(R Z5163 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2705 49),Z5996,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3596,Z7065,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3647,(R Z7119 u94 94),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z759 15),(R (R Z4748 u76 76) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R Z5227 u84 84),Z1765,Z1765⟩,⟨Z2764,Z6108,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R Z7396 u122 122),(R u1 Z200 1)⟩,⟨(R u86 Z1112 86),(R Z4850 u38 38),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2024 u104 104),(R Z5468 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),(R Z6490 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4122 u84 84),(R Z7662 u108 108),(R u88 Z396 88)⟩,⟨(R u18 Z1308 18),(R Z4968 u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2327,(R (R Z5622 u38 38) u120 120),Z2327,Z2327⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6726 u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4478 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1454,(R (R Z5070 u84 84) u120 120),Z1454,Z1454⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z5765 u36 36) u120 120),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3452,Z6917,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7168,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4770 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,(R Z5256 u84 84),Z1815,Z1815⟩,⟨(R u63 Z2815 63),(R Z6168 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z258,Z3886,(R (R Z7443 u94 94) u122 122),Z258⟩,⟨Z1167,(R (R Z4873 u38 38) u120 120),Z1167,Z1167⟩,⟨(R u106 Z2110 106),Z5520,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3119 u122 122),(R Z6536 u98 98),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4206 u84 84),(R (R Z7694 u94 94) u98 98),(R u65 Z450 65)⟩,⟨Z1363,(R (R Z4992 u36 36) u76 76),Z1363,Z1363⟩,⟨(R u48 Z2364 48),(R Z5666 u36 36),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,Z6777,Z3264,Z3264⟩⟩,⟨⟨Z688,(R (R Z4554 u36 36) u38 38),Z688,Z688⟩,⟨(R Z1497 u94 94),Z5116,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2623 113),(R Z5805 u38 38),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3508,(R Z6961 u98 98),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,Z7330,(R u1 Z91 1)⟩,⟨Z961,Z4805,Z961,Z961⟩,⟨Z1901,(R (R Z5276 u36 36) u84 84),Z1901,Z1901⟩,⟨(R u49 Z2920 49),Z6280,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z287 86),Z4008,(R Z7585 u94 94),(R u86 Z287 86)⟩,⟨Z1262,(R Z4906 u76 76),Z1262,Z1262⟩,⟨Z2191,(R Z5549 u36 36),Z2191,Z2191⟩,⟨(R u127 Z3154 127),(R Z6584 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4330 u36 36),(R Z7730 u94 94),(R u106 Z503 106)⟩,⟨Z1394,(R (R Z5016 u36 36) u76 76),Z1394,Z1394⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z5709 u36 36),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3318,(R Z6824 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z715,(R Z4618 u38 38),Z715,Z715⟩,⟨Z1553,Z5146,Z1553,Z1553⟩,⟨(R Z2670 u36 36),(R Z5867 u120 120),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3560,(R Z6992 u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z158,Z3823,(R Z7351 u94 94),Z158⟩,⟨Z1023,Z4826,Z1023,Z1023⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5304 u84 84) u120 120),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R Z2989 u42 42),Z6416,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4078 u76 76),(R (R Z7633 u94 94) u98 98),(R u79 Z340 79)⟩,⟨Z1292,(R (R (R Z4927 u36 36) u76 76) u84 84),Z1292,Z1292⟩,⟨(R Z2240 u108 108),Z5586,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3200,(R Z6676 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),Z4400,(R (R Z7811 u108 108) u122 122),(R u79 Z557 79)⟩,⟨Z1410,(R (R Z5048 u76 76) u120 120),Z1410,Z1410⟩,⟨(R u113 Z2529 113),(R Z5740 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z6846 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4724 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1649 88),(R Z5180 u120 120),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2713 49),Z6018,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3614,(R Z7071 u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R Z7126 u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),Z4753,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),(R Z5236 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6130 u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R Z7423 u94 94),(R u65 Z221 65)⟩,⟨Z1141,(R Z4856 u120 120),Z1141,Z1141⟩,⟨Z2029,(R (R Z5478 u38 38) u120 120),Z2029,Z2029⟩,⟨Z3085,(R (R Z6496 u94 94) u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z415 1),Z4146,(R (R Z7681 u108 108) u122 122),(R u1 Z415 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z4973 u76 76),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2338,(R Z5650 u120 120),Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R Z6737 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4502 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,(R Z5093 u38 38),Z1465,Z1465⟩,⟨(R u49 Z2549 49),(R (R Z5776 u36 36) u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,(R Z6922 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,Z7295,(R u1 Z39 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z4774 u36 36) u84 84),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5260 u84 84),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2846 127),Z6244,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3927,Z7453,(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4880 u120 120),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2116 106),(R Z5529 u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6548 u98 98),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z460,(R (R Z4218 u38 38) u84 84),(R Z7702 u94 94),Z460⟩,⟨Z1370,(R Z5000 u76 76),Z1370,Z1370⟩,⟨(R u106 Z2381 106),(R Z5674 u38 38),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3268 63),(R Z6783 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z692,(R Z4572 u36 36),Z692,Z692⟩,⟨Z1504,Z5127,Z1504,Z1504⟩,⟨(R u113 Z2634 113),(R (R Z5814 u38 38) u120 120),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z6973,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,Z7334,(R u65 Z115 65)⟩,⟨(R Z966 u84 84),Z4811,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1912,(R (R (R Z5282 u38 38) u84 84) u120 120),Z1912,Z1912⟩,⟨(R u49 Z2932 49),Z6301,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z291,Z4030,(R Z7594 u98 98),Z291⟩,⟨Z1268,(R (R Z4911 u36 36) u76 76),Z1268,Z1268⟩,⟨Z2198,(R (R Z5556 u38 38) u120 120),Z2198,Z2198⟩,⟨(R u127 Z3165 127),(R Z6600 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,Z4346,(R (R Z7740 u98 98) u122 122),Z512⟩,⟨Z1398,(R (R Z5021 u38 38) u76 76),Z1398,Z1398⟩,⟨(R u49 Z2509 49),(R Z5715 u36 36),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R Z6828 u122 122),Z3323,Z3323⟩⟩,⟨⟨(R Z721 u94 94),Z4644,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5151 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2694 u120 120),Z5968,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3574,(R Z6998 u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3829,(R (R Z7357 u98 98) u108 108),(R Z167 u36 36)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4830,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z1975 u98 98),(R Z5312 u84 84),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u63 Z3024 63),Z6438,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4086 u38 38) u76 76),(R Z7641 u94 94),(R u79 Z346 79)⟩,⟨(R u18 Z1296 18),(R (R Z4932 u76 76) u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2252,(R Z5599 u38 38),Z2252,Z2252⟩,⟨Z3217,(R (R Z6688 u108 108) u122 122),Z3217,Z3217⟩⟩,⟨⟨Z580,Z4418,Z580,Z580⟩,⟨Z1414,(R (R Z5055 u76 76) u120 120),Z1414,Z1414⟩,⟨(R u113 Z2533 113),Z5746,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,(R Z6862 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z746 79),(R Z4733 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5191 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),Z6040,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,(R Z7081 u122 122),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3697,(R Z7134 u98 98),(R u65 Z26 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4758 u36 36),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1799,(R (R Z5244 u84 84) u120 120),Z1799,Z1799⟩,⟨(R u86 Z2789 86),Z6148,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R Z7429 u108 108),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R Z4860 u36 36),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5506 u120 120),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3092,(R (R Z6514 u94 94) u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z426 1),Z4168,Z7685,(R u1 Z426 1)⟩,⟨Z1341,(R Z4980 u76 76),Z1341,Z1341⟩,⟨Z2343,(R Z5654 u38 38),Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R Z6747 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4524,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1471,Z5103,Z1471,Z1471⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),(R Z5782 u36 36),(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,⟨Z3488,Z6929,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3745,Z7303,(R u18 (R u1 Z43 1) 18)⟩,⟨Z917,(R Z4779 u84 84),Z917,Z917⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5266 u84 84),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2852 127),(R Z6252 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z3976 u76 76),(R Z7467 u122 122),(R u86 Z276 86)⟩,⟨Z1235,Z4892,Z1235,Z1235⟩,⟨(R u106 Z2169 106),(R Z5539 u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3127 63),(R Z6558 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z471,(R (R Z4242 u84 84) u120 120),(R (R Z7711 u94 94) u122 122),Z471⟩,⟨Z1377,(R Z5004 u76 76),Z1377,Z1377⟩,⟨(R u106 Z2391 106),Z5686,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6807 u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z696,(R Z4586 u36 36),Z696,Z696⟩,⟨Z1512,(R Z5135 u120 120),Z1512,Z1512⟩,⟨Z2647,Z5826,Z2647,Z2647⟩,⟨Z3536,(R Z6981 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,Z7341,(R u65 Z126 65)⟩,⟨(R u18 Z973 18),(R Z4816 u36 36),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1919,(R Z5287 u84 84),Z1919,Z1919⟩,⟨(R u113 Z2955 113),Z6316,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,(R Z4050 u76 76),(R Z7611 u122 122),Z300⟩,⟨Z1282,(R (R Z4918 u76 76) u120 120),Z1282,Z1282⟩,⟨(R Z2212 u47 47),(R Z5563 u120 120),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3185,Z6618,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z519 15),Z4364,(R Z7757 u98 98),(R u15 Z519 15)⟩,⟨Z1402,(R (R Z5027 u38 38) u76 76),Z1402,Z1402⟩,⟨(R u49 Z2515 49),(R Z5720 u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R (R Z6834 u94 94) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),(R Z4684 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5157 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z5988 u94 94),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,⟨Z3579,Z7056,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3837,(R (R Z7361 u98 98) u122 122),(R Z189 u76 76)⟩,⟨(R u86 Z1052 86),Z4836,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u40 Z1981 40),(R Z5433 u36 36),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3037 63),(R Z6450 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4100 u76 76),(R Z7646 u98 98),(R u40 Z360 40)⟩,⟨Z1300,(R Z4955 u76 76),Z1300,Z1300⟩,⟨Z2300,Z5607,Z2300,Z2300⟩,⟨(R Z3227 u94 94),Z6704,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z588,(R Z4434 u38 38),Z588,Z588⟩,⟨Z1433,(R Z5060 u84 84),Z1433,Z1433⟩,⟨(R u113 Z2537 113),(R (R Z5753 u36 36) u38 38),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z6878,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),(R Z4738 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5213 u38 38) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6064 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,Z7104,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,Z7116,(R u1 Z7 1)⟩,⟨(R u79 Z755 79),(R Z4743 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5224 u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2750,Z6092,Z2750,Z2750⟩⟩,⟨⟨Z194,Z3854,Z7393,Z194⟩,⟨Z1075,(R Z4846 u120 120),Z1075,Z1075⟩,⟨Z2016,(R Z5455 u38 38),Z2016,Z2016⟩,⟨(R u127 Z3056 127),Z6462,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4114 u76 76),(R (R Z7651 u98 98) u122 122),(R u88 Z385 88)⟩,⟨(R u18 Z1305 18),(R Z4964 u76 76),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2319 u47 47),(R (R Z5614 u36 36) u120 120),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3237 63),Z6719,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4466,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5065 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2542 49),(R (R Z5760 u36 36) u38 38),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z6891 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R Z7151 u122 122),(R u65 Z31 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4765 u120 120),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1812,(R (R Z5249 u38 38) u84 84),Z1812,Z1812⟩,⟨(R Z2800 u120 120),Z6164,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z244,Z3883,(R Z7436 u94 94),Z244⟩,⟨(R u88 Z1161 88),(R Z4868 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2102,(R Z5512 u38 38),Z2102,Z2102⟩,⟨Z3106,(R Z6528 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z446 65),Z4186,(R (R Z7691 u94 94) u98 98),(R u65 Z446 65)⟩,⟨Z1356,(R Z4989 u76 76),Z1356,Z1356⟩,⟨(R u48 Z2351 48),Z5662,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3260 127),(R Z6774 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z677,Z4546,Z677,Z677⟩,⟨(R Z1494 u94 94),(R Z5112 u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2610 49),(R (R Z5793 u38 38) u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z6938,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,Z7324,(R u65 Z66 65)⟩,⟨Z935,Z4800,Z935,Z935⟩,⟨(R Z1896 u38 38),(R (R Z5272 u36 36) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u40 Z2873 40),Z6270,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z284,Z3998,(R Z7580 u94 94),Z284⟩,⟨(R Z1257 u17 17),(R Z4902 u120 120),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),(R Z5545 u36 36),(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨(R u127 Z3151 127),(R (R Z6568 u98 98) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4318,(R Z7727 u94 94),(R u106 Z492 106)⟩,⟨Z1390,(R (R (R Z5012 u36 36) u38 38) u76 76),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5706 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),(R Z6817 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z708,(R (R Z4610 u38 38) u120 120),Z708,Z708⟩,⟨(R Z1522 u22 22),Z5140,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2665,(R Z5860 u120 120),Z2665,Z2665⟩,⟨Z3553,(R Z6989 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3814,(R (R Z7348 u94 94) u108 108),Z139⟩,⟨(R u18 Z985 18),(R Z4823 u120 120),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1959,(R (R Z5300 u84 84) u120 120),Z1959,Z1959⟩,⟨Z2978,(R Z6408 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z328 79),(R Z4066 u76 76),(R Z7629 u122 122),(R u79 Z328 79)⟩,⟨Z1288,(R (R Z4924 u76 76) u84 84),Z1288,Z1288⟩,⟨(R Z2236 u108 108),Z5579,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3197,Z6664,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z551 79),(R Z4384 u36 36),(R Z7766 u98 98),(R u79 Z551 79)⟩,⟨Z1407,(R Z5035 u76 76),Z1407,Z1407⟩,⟨(R u113 Z2526 113),(R Z5729 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R Z6842 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),Z4704,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,(R Z5164 u38 38),Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z5998,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3602,Z7066,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z7120 u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z4749 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1782,(R (R Z5232 u84 84) u120 120),Z1782,Z1782⟩,⟨(R Z2775 u22 22),Z6112,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3863,(R Z7412 u94 94),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4851,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2025 u104 104),(R (R Z5470 u36 36) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3063 127),(R Z6492 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4130,(R Z7673 u108 108),(R Z401 u104 104)⟩,⟨Z1311,(R (R Z4969 u36 36) u76 76),Z1311,Z1311⟩,⟨Z2328,(R Z5623 u38 38),Z2328,Z2328⟩,⟨(R u127 Z3248 127),Z6727,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1455,(R Z5071 u84 84),Z1455,Z1455⟩,⟨(R u49 Z2546 49),(R Z5766 u36 36),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,Z6919,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R Z7171 u122 122),(R u1 Z36 1)⟩,⟨(R u18 Z878 18),(R Z4771 u84 84),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1817,(R Z5257 u84 84),Z1817,Z1817⟩,⟨(R u63 Z2821 63),Z6234,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3895,(R Z7445 u98 98),(R Z268 u22 22)⟩,⟨Z1168,(R Z4874 u38 38),Z1168,Z1168⟩,⟨(R u106 Z2112 106),Z5521,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6538 u98 98),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4210 u84 84),(R (R Z7695 u94 94) u98 98),(R u65 Z452 65)⟩,⟨Z1364,(R (R Z4993 u38 38) u76 76),Z1364,Z1364⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5669 u36 36) u120 120),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3265 63),(R Z6778 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,(R Z4558 u36 36),Z689,Z689⟩,⟨Z1499,(R Z5117 u36 36),Z1499,Z1499⟩,⟨(R u113 Z2624 113),(R Z5806 u38 38),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3510,(R Z6970 u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R Z7331 u122 122),(R u1 Z92 1)⟩,⟨Z962,Z4807,Z962,Z962⟩,⟨Z1906,(R (R Z5277 u38 38) u84 84),Z1906,Z1906⟩,⟨(R u49 Z2921 49),Z6284,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z288,(R Z4014 u38 38),(R Z7586 u94 94),Z288⟩,⟨Z1264,(R Z4908 u76 76),Z1264,Z1264⟩,⟨Z2192,(R Z5550 u36 36),Z2192,Z2192⟩,⟨(R u127 Z3162 127),Z6588,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4331 u36 36),(R (R Z7731 u94 94) u122 122),(R u106 Z504 106)⟩,⟨Z1395,(R (R (R Z5018 u36 36) u76 76) u120 120),Z1395,Z1395⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z5711 u36 36),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3320,Z6825,Z3320,Z3320⟩⟩,⟨⟨(R Z718 u94 94),(R Z4620 u38 38),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5147,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2671 u36 36),(R Z5872 u120 120),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3561,(R Z6993 u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,(R (R Z7352 u94 94) u122 122),(R Z163 u36 36)⟩,⟨Z1037,Z4827,Z1037,Z1037⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5305 u84 84),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2990 u42 42),(R Z6430 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4079 u76 76),(R (R Z7638 u94 94) u108 108),(R u79 Z341 79)⟩,⟨(R u18 Z1293 18),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2241,Z5587,Z2241,Z2241⟩,⟨Z3201,(R Z6680 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z562 u76 76),(R Z4410 u120 120),(R (R Z7836 u108 108) u122 122),(R Z562 u76 76)⟩,⟨Z1411,(R Z5049 u76 76),Z1411,Z1411⟩,⟨(R u113 Z2530 113),Z5741,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R Z6847 u98 98) u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R Z4726 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u88 Z1650 88),Z5182,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2717 49),(R Z6026 u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3615,(R Z7072 u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R (R Z7127 u94 94) u122 122),(R u65 Z23 65)⟩,⟨(R u15 Z764 15),Z4754,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1796,(R (R Z5237 u36 36) u84 84),Z1796,Z1796⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6132 u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R Z7424 u98 98),(R u65 Z225 65)⟩,⟨Z1142,Z4857,Z1142,Z1142⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5482,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z3086,(R Z6500 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z421 1),(R Z4154 u38 38),Z7682,(R u1 Z421 1)⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z4976 u76 76) u120 120),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2339,(R Z5651 u120 120),Z2339,Z2339⟩,⟨(R u127 Z3252 127),(R Z6738 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4510,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1467,Z5094,Z1467,Z1467⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5777 u36 36),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3463,Z6924,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R Z7296 u94 94),(R u1 Z40 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z4775 u38 38) u84 84),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5262 u84 84),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u127 Z2847 127),Z6246,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3931,Z7462,(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 Z1216 88),Z4881,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2119 106),Z5531,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3124,(R (R Z6550 u98 98) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z462,(R Z4222 u84 84),(R (R Z7704 u94 94) u122 122),Z462⟩,⟨Z1371,(R Z5001 u76 76),Z1371,Z1371⟩,⟨Z2382,(R (R Z5677 u38 38) u120 120),Z2382,Z2382⟩,⟨(R u63 Z3269 63),Z6785,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z693,(R (R Z4578 u36 36) u120 120),Z693,Z693⟩,⟨Z1506,(R Z5128 u36 36),Z1506,Z1506⟩,⟨(R u113 Z2635 113),(R (R Z5815 u38 38) u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R Z6977 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R Z7338 u108 108),(R u65 Z116 65)⟩,⟨(R Z967 u84 84),Z4812,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1913,(R (R Z5283 u38 38) u84 84),Z1913,Z1913⟩,⟨Z2935,Z6302,Z2935,Z2935⟩⟩,⟨⟨(R u86 Z292 86),(R Z4038 u120 120),(R Z7595 u98 98),(R u86 Z292 86)⟩,⟨Z1271,(R (R Z4912 u38 38) u76 76),Z1271,Z1271⟩,⟨Z2204,(R Z5557 u38 38),Z2204,Z2204⟩,⟨(R u127 Z3166 127),Z6608,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4350,(R (R Z7743 u98 98) u108 108),(R u15 Z513 15)⟩,⟨Z1399,(R (R Z5023 u38 38) u76 76),Z1399,Z1399⟩,⟨(R u49 Z2510 49),(R Z5716 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R (R Z6829 u94 94) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R Z722 u94 94),Z4646,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5152 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2695 u84 84) u120 120),Z5970,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3575,(R Z6999 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z174,Z3830,(R Z7358 u98 98),Z174⟩,⟨(R (R Z1046 u17 17) u22 22),Z4832,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5419,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u63 Z3025 63),Z6440,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,(R (R Z4088 u38 38) u76 76),(R (R Z7642 u94 94) u122 122),Z349⟩,⟨(R u18 Z1297 18),(R (R (R Z4934 u76 76) u84 84) u120 120),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u48 Z2261 48),Z5600,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3224 u122 122),Z6692,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z581,Z4422,Z581,Z581⟩,⟨Z1421,(R Z5056 u76 76),Z1421,Z1421⟩,⟨(R u113 Z2534 113),(R Z5750 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R Z6869 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4734 u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5192,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),Z6054,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,Z7095,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R Z7135 u98 98),(R u65 Z27 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4759 u38 38),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1800,(R Z5245 u84 84),Z1800,Z1800⟩,⟨Z2796,(R Z6150 u108 108),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z233 65),Z3879,Z7431,(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z4862 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5507 u120 120),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3094,(R (R Z6516 u94 94) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R Z7686 u122 122),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z4981 u36 36) u76 76),Z1343,Z1343⟩,⟨Z2344,Z5655,Z2344,Z2344⟩,⟨(R u127 Z3256 127),Z6764,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4530,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,Z5104,Z1490,Z1490⟩,⟨Z2594,(R (R Z5786 u36 36) u120 120),Z2594,Z2594⟩,⟨Z3489,(R Z6931 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7304,(R u1 Z44 1)⟩,⟨Z922,(R (R Z4781 u84 84) u120 120),Z922,Z922⟩,⟨Z1871,(R Z5267 u84 84),Z1871,Z1871⟩,⟨(R Z2855 u120 120),(R Z6254 u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z277,Z3978,(R Z7567 u94 94),Z277⟩,⟨Z1236,Z4893,Z1236,Z1236⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),Z5540,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122)⟩,⟨(R u63 Z3128 63),(R Z6560 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4243 u84 84) u120 120),(R Z7720 u94 94),(R Z481 u42 42)⟩,⟨Z1381,(R Z5006 u76 76),Z1381,Z1381⟩,⟨(R u106 Z2392 106),Z5697,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3273 63),(R Z6808 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z697,(R Z4590 u38 38),Z697,Z697⟩,⟨Z1513,Z5136,Z1513,Z1513⟩,⟨Z2654,(R Z5835 u120 120),Z2654,Z2654⟩,⟨Z3539,(R (R Z6982 u94 94) u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R Z7342 u122 122),(R u65 Z127 65)⟩,⟨(R u18 Z974 18),(R Z4817 u38 38),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1920,(R (R Z5289 u84 84) u120 120),Z1920,Z1920⟩,⟨(R u113 Z2956 113),Z6318,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4052 u76 76),(R Z7622 u122 122),(R u15 Z308 15)⟩,⟨Z1283,(R Z4919 u76 76),Z1283,Z1283⟩,⟨(R Z2214 u47 47),Z5564,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3190,Z6620,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z524 15),Z4366,(R (R Z7759 u98 98) u108 108),(R u15 Z524 15)⟩,⟨Z1403,(R (R Z5028 u38 38) u76 76),Z1403,Z1403⟩,⟨(R u49 Z2516 49),(R (R Z5722 u38 38) u120 120),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3352,(R Z6835 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),Z4686,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,(R Z5159 u38 38),Z1606,Z1606⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z5990 u98 98),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,⟨Z3589,(R Z7057 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3842,Z7375,(R Z190 u84 84)⟩,⟨(R u86 Z1053 86),Z4837,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 Z1983 40),(R Z5440 u120 120),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z3045 127),(R Z6452 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4104 u76 76),(R (R Z7647 u98 98) u108 108),(R u40 Z366 40)⟩,⟨Z1301,(R (R Z4956 u36 36) u76 76),Z1301,Z1301⟩,⟨Z2301,(R (R Z5608 u36 36) u38 38),Z2301,Z2301⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6708 u122 122),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨Z589,Z4450,Z589,Z589⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5061 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2538 113),(R (R Z5755 u36 36) u38 38),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z6881,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),(R Z4739 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5219 u84 84) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z6068,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,(R Z7106 u122 122),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R Z7117 u122 122),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R Z4745 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5225 u36 36) u84 84),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2753,(R Z6100 u122 122),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R Z7394 u122 122),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4848,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2019,Z5462,Z2019,Z2019⟩,⟨(R u127 Z3057 127),(R Z6476 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4116 u76 76),(R Z7655 u108 108),(R u88 Z391 88)⟩,⟨(R u18 Z1306 18),(R Z4965 u76 76),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2321 u47 47),(R Z5616 u36 36),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u63 Z3238 63),(R Z6720 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4470,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1447,(R Z5067 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2543 49),(R Z5762 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,Z6898,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R Z7163 u108 108),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4767,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,(R Z5250 u84 84),Z1813,Z1813⟩,⟨Z2806,(R Z6165 u122 122),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3884,(R Z7440 u94 94),Z247⟩,⟨(R u88 Z1162 88),(R Z4870 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2107 u42 42),(R Z5518 u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3115,(R (R Z6532 u94 94) u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z447 65),(R Z4194 u84 84),(R (R (R Z7692 u94 94) u98 98) u108 108),(R u65 Z447 65)⟩,⟨Z1357,(R Z4990 u76 76),Z1357,Z1357⟩,⟨(R u48 Z2352 48),(R (R Z5663 u36 36) u38 38),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3261 127),Z6775,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z678,Z4548,Z678,Z678⟩,⟨(R Z1495 u94 94),Z5113,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2621 113),(R Z5794 u38 38),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R Z6945 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3762,(R Z7327 u108 108),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z941 u17 17),(R Z4803 u36 36),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1899,(R (R (R Z5274 u36 36) u84 84) u120 120),Z1899,Z1899⟩,⟨(R Z2881 u24 24),Z6272,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z285 86),Z4002,(R (R Z7583 u94 94) u108 108),(R u86 Z285 86)⟩,⟨(R Z1259 u17 17),Z4903,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R Z5546 u36 36),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122)⟩,⟨(R u127 Z3152 127),Z6572,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4322,(R Z7728 u94 94),(R u106 Z495 106)⟩,⟨Z1392,(R (R Z5013 u36 36) u76 76),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5707,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z6818 u94 94),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z710,(R Z4614 u38 38),Z710,Z710⟩,⟨(R Z1525 u22 22),Z5143,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2668 u36 36),(R Z5861 u120 120),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3557,(R Z6990 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R Z7349 u94 94),Z141⟩,⟨(R u18 Z986 18),Z4824,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1960,(R Z5301 u84 84),Z1960,Z1960⟩,⟨(R Z2986 u42 42),(R Z6410 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4070 u76 76),(R Z7631 u122 122),(R u79 Z331 79)⟩,⟨(R u18 Z1290 18),(R (R Z4925 u76 76) u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2237 u108 108),(R Z5584 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3198,Z6668,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),(R Z4386 u38 38),(R (R Z7767 u98 98) u122 122),(R u79 Z555 79)⟩,⟨Z1408,(R (R Z5044 u76 76) u120 120),Z1408,Z1408⟩,⟨(R u113 Z2527 113),Z5730,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,(R (R Z6843 u98 98) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z738 15),Z4706,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1630 u24 24),Z5166,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6012 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3603,(R Z7067 u122 122),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R (R Z7123 u94 94) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R Z4750 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),(R Z5234 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6120,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3864,Z7415,(R u1 Z206 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4853,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2027 u104 104),(R Z5472 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3068,(R (R Z6493 u94 94) u98 98),Z3068,Z3068⟩⟩,⟨⟨Z406,Z4138,(R Z7679 u108 108),Z406⟩,⟨Z1317,(R (R Z4970 u38 38) u76 76),Z1317,Z1317⟩,⟨Z2329,(R Z5629 u120 120),Z2329,Z2329⟩,⟨(R u127 Z3249 127),Z6728,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4492,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1456,(R Z5072 u84 84),Z1456,Z1456⟩,⟨(R u49 Z2547 49),(R Z5767 u36 36),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,Z6920,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7172 u122 122),(R u1 Z37 1)⟩,⟨(R u18 Z879 18),(R Z4772 u84 84),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1854,(R (R Z5258 u36 36) u84 84),Z1854,Z1854⟩,⟨(R u63 Z2824 63),Z6236,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3903,(R (R Z7448 u98 98) u108 108),(R Z269 u38 38)⟩,⟨Z1181,(R Z4875 u38 38),Z1181,Z1181⟩,⟨(R u106 Z2113 106),(R Z5522 u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6540 u98 98),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z455,(R Z4211 u84 84),(R (R (R Z7696 u94 94) u98 98) u122 122),Z455⟩,⟨Z1366,(R Z4994 u76 76),Z1366,Z1366⟩,⟨(R u106 Z2379 106),(R Z5671 u36 36),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3266 63),Z6781,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z690,(R Z4560 u36 36),Z690,Z690⟩,⟨Z1501,(R Z5118 u38 38),Z1501,Z1501⟩,⟨(R u113 Z2632 113),(R (R Z5808 u38 38) u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3512,(R Z6971 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R Z7332 u94 94),(R u1 Z100 1)⟩,⟨(R Z964 u84 84),Z4808,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1907,(R (R Z5279 u38 38) u84 84),Z1907,Z1907⟩,⟨(R u49 Z2929 49),(R Z6290 u122 122),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u86 Z289 86),Z4018,(R (R Z7587 u94 94) u122 122),(R u86 Z289 86)⟩,⟨Z1265,(R Z4909 u76 76),Z1265,Z1265⟩,⟨Z2193,(R Z5551 u38 38),Z2193,Z2193⟩,⟨(R u127 Z3163 127),Z6590,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4334 u38 38),(R (R Z7732 u94 94) u122 122),(R u106 Z505 106)⟩,⟨Z1396,(R (R Z5019 u36 36) u76 76),Z1396,Z1396⟩,⟨(R u48 (R u40 Z2471 40) 48),(R Z5712 u36 36),(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨Z3321,Z6826,Z3321,Z3321⟩⟩,⟨⟨Z719,Z4628,Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5148 u36 36) u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2681,Z5938,Z2681,Z2681⟩,⟨Z3566,(R Z6995 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3827,(R Z7354 u98 98),(R Z164 u36 36)⟩,⟨Z1038,(R Z4828 u36 36),Z1038,Z1038⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5310 u84 84) u120 120),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2991 u42 42),(R Z6432 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4080 u76 76),(R Z7639 u94 94),(R u79 Z343 79)⟩,⟨Z1294,(R (R Z4929 u76 76) u84 84),Z1294,Z1294⟩,⟨(R u48 Z2248 48),(R Z5589 u38 38),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3203,(R Z6684 u108 108),Z3203,Z3203⟩⟩,⟨⟨Z569,Z4414,(R Z7844 u108 108),Z569⟩,⟨Z1412,(R Z5050 u76 76),Z1412,Z1412⟩,⟨(R u113 Z2531 113),Z5742,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z6851 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),Z4730,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1655 u94 94),(R Z5184 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2718 49),(R Z6028 u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3616,Z7074,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R Z7128 u98 98),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4756,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1797,(R (R Z5238 u38 38) u84 84),Z1797,Z1797⟩,⟨Z2787,Z6136,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z3874,Z7425,(R u65 Z226 65)⟩,⟨Z1145,Z4858,Z1145,Z1145⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5485 u120 120),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z3087,(R Z6504 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z423 1),Z4158,Z7683,(R u1 Z423 1)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z4977 u76 76),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2341,Z5652,Z2341,Z2341⟩,⟨(R u127 Z3253 127),Z6744,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4518 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1469,(R Z5099 u120 120),Z1469,Z1469⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5778 u36 36),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3465,(R Z6927 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3739,(R Z7297 u98 98),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4776 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5263 u84 84),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u127 Z2849 127),Z6248,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z3939 u38 38),(R Z7463 u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4882,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2125,(R Z5532 u36 36),Z2125,Z2125⟩,⟨(R u63 Z3125 63),(R (R Z6552 u98 98) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z465,(R Z4230 u84 84),(R (R Z7707 u94 94) u108 108),Z465⟩,⟨Z1375,(R (R Z5002 u36 36) u76 76),Z1375,Z1375⟩,⟨Z2383,(R Z5678 u38 38),Z2383,Z2383⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6790,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z694,(R (R Z4579 u36 36) u120 120),Z694,Z694⟩,⟨Z1507,(R Z5129 u38 38),Z1507,Z1507⟩,⟨(R u113 Z2636 113),(R Z5816 u38 38),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3522,Z6979,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,Z7339,(R u65 Z117 65)⟩,⟨Z969,Z4813,Z969,Z969⟩,⟨Z1917,(R (R Z5284 u38 38) u84 84),Z1917,Z1917⟩,⟨(R u113 Z2952 113),(R Z6310 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z293 86),Z4042,(R (R Z7596 u98 98) u122 122),(R u86 Z293 86)⟩,⟨Z1273,(R Z4913 u76 76),Z1273,Z1273⟩,⟨(R Z2210 u47 47),(R Z5558 u38 38),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3175,(R Z6612 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z517 15),(R Z4358 u120 120),(R Z7745 u98 98),(R u15 Z517 15)⟩,⟨Z1400,(R (R Z5024 u38 38) u76 76),Z1400,Z1400⟩,⟨(R u49 Z2511 49),(R Z5717 u38 38),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z6830 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z723 u94 94),Z4676,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5154 u36 36) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2696 u84 84) u120 120),Z5978,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,⟨Z3577,(R (R Z7000 u98 98) u122 122),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z180,Z3831,(R Z7359 u98 98),Z180⟩,⟨(R (R Z1048 u17 17) u22 22),Z4833,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1977,(R Z5422 u38 38),Z1977,Z1977⟩,⟨(R u63 Z3031 63),(R Z6446 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z353,(R Z4092 u76 76),(R Z7643 u98 98),Z353⟩,⟨Z1298,(R (R Z4935 u76 76) u84 84),Z1298,Z1298⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5605 u120 120),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R (R Z3225 u94 94) u122 122),Z6696,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z585,Z4426,Z585,Z585⟩,⟨Z1424,(R Z5058 u84 84),Z1424,Z1424⟩,⟨(R u113 Z2535 113),(R Z5751 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z6875 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),(R Z4736 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5211 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6060 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R Z7096 u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R (R Z7136 u98 98) u122 122),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4760,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1801,(R Z5246 u84 84),Z1801,Z1801⟩,⟨(R u86 Z2797 86),(R Z6152 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,Z7432,(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R (R Z4865 u36 36) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,Z5509,Z2083,Z2083⟩,⟨Z3095,(R Z6520 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z437 65),(R Z4178 u120 120),(R Z7687 u122 122),(R u65 Z437 65)⟩,⟨Z1349,(R (R Z4982 u38 38) u76 76),Z1349,Z1349⟩,⟨Z2345,Z5658,Z2345,Z2345⟩,⟨(R u127 Z3257 127),Z6767,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4534,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,(R Z5105 u36 36),Z1491,Z1491⟩,⟨(R u49 Z2596 49),(R (R Z5787 u36 36) u120 120),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3491,Z6934,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3758,Z7305,(R u18 (R u1 Z45 1) 18)⟩,⟨Z923,(R Z4782 u84 84),Z923,Z923⟩,⟨Z1885,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1885,Z1885⟩,⟨(R u40 Z2862 40),(R Z6256 u98 98),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3982 u84 84),(R Z7568 u98 98),(R u86 Z281 86)⟩,⟨Z1247,(R Z4895 u120 120),Z1247,Z1247⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5541,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3137 63),(R Z6562 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4246 u84 84),(R (R Z7724 u94 94) u108 108),(R Z483 u42 42)⟩,⟨Z1382,(R (R Z5009 u76 76) u120 120),Z1382,Z1382⟩,⟨(R u106 Z2393 106),(R Z5699 u120 120),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6813 u108 108),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z702,(R Z4598 u38 38),Z702,Z702⟩,⟨Z1516,Z5137,Z1516,Z1516⟩,⟨Z2656,(R Z5836 u120 120),Z2656,Z2656⟩,⟨Z3540,(R Z6986 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R (R Z7343 u94 94) u98 98),(R u65 Z128 65)⟩,⟨Z979,Z4818,Z979,Z979⟩,⟨Z1922,(R Z5290 u84 84),Z1922,Z1922⟩,⟨(R u113 Z2958 113),Z6336,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4054 u76 76) u84 84),(R Z7623 u108 108),(R u15 Z314 15)⟩,⟨Z1285,(R Z4920 u76 76),Z1285,Z1285⟩,⟨Z2230,(R Z5574 u120 120),Z2230,Z2230⟩,⟨Z3194,Z6624,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z529 15),Z4370,(R (R Z7760 u98 98) u108 108),(R u15 Z529 15)⟩,⟨Z1404,(R Z5030 u76 76),Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R Z5723 u38 38),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3353,(R Z6836 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z729 15),Z4690,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1619,(R Z5160 u38 38),Z1619,Z1619⟩,⟨Z2700,(R Z5992 u98 98),Z2700,Z2700⟩,⟨Z3591,(R Z7058 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3847,(R Z7389 u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1057 86),Z4838,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z1984 40),(R Z5444 u36 36),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z3049 127),(R Z6454 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u40 Z368 40),(R (R Z4110 u76 76) u120 120),(R Z7648 u98 98),(R u40 Z368 40)⟩,⟨(R u18 Z1302 18),(R (R Z4957 u38 38) u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2316 u47 47),(R Z5609 u36 36),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z6712 u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨Z590,(R Z4458 u120 120),Z590,Z590⟩,⟨(R Z1443 u76 76),(R Z5062 u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2539 113),(R (R Z5756 u36 36) u38 38),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3432,(R Z6882 u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z752 79),(R Z4740 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5220 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z6080,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R Z7107 u94 94),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36128 ok36128)
