import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s25104 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95661001654296) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 12617244720) (lf 26940786663461) (lf 26940786663461)) (node (lf 8389402717) (lf 909817289648767012) (lf 8389402717) (lf 8389402717)) (node (lf 3260709) (lf 990907373990936658) (lf 3260709) (lf 3260709))) (node (node (lf 756683911430455428) (lf 981877083783725096) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189365777) (lf 1044943978019749958) (lf 26941189365777) (lf 26941189365777)) (node (lf 1908841) (lf 909830489962528806) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 10403094675) (lf 981880382721572910) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393267) (lf 8560054936911655288840) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443662515) (lf 127550328700976) (lf 16443662515) (lf 16443662515)) (lf 774711505823563816)) (node (node (lf 778273) (lf 105013293121556) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 103364025516052) (lf 1695823) (lf 1695823)) (node (lf 1056887) (lf 111063023321162) (lf 1056887) (lf 1056887)) (lf 6346436645261274316816))) (node (node (node (lf 1335431) (lf 6715371533333206204444) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 891817741525762098) (lf 101716168319113) (lf 101716168319113)) (node (lf 1585337444088922144) (lf 909828290805055524) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3162419)) (node (node (lf 10537279627) (lf 1080956277062631464) (lf 10537279627) (lf 10537279627)) (node (lf 92487031301390908245950482) (lf 1044950575089516626) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1925227) (lf 828760199379959850) (lf 1925227) (lf 1925227)) (lf 3211631)) (node (node (lf 10537312403) (lf 102261024423994) (lf 10537312403) (lf 10537312403)) (node (lf 138551150198956) (lf 891813890416492552) (lf 138551150198956) (lf 138551150198956)) (node (lf 2023543) (lf 1098999263142838320) (lf 2023543) (lf 2023543)) (lf 1080958476085461027)) (node (node (lf 2214830097) (lf 105015709827108) (lf 2214830097) (lf 2214830097)) (node (lf 1966224) (lf 990893083024130068) (lf 1966224) (lf 1966224)) (node (lf 1958079) (lf 945864786016092230) (lf 1958079) (lf 1958079)) (lf 9297933711458680799248))) (node (node (node (lf 11074084997) (lf 981870486713958428) (lf 11074084997) (lf 11074084997)) (node (lf 129204361732267) (lf 12819300460) (lf 129204361732267) (lf 129204361732267)) (node (lf 1925283) (lf 90167201792036) (lf 1925283) (lf 1925283)) (lf 3547567)) (node (node (lf 3154255887) (lf 94562832252972) (lf 3154255887) (lf 3154255887)) (node (lf 1387172460461703188) (lf 666607514862911496) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 110016824881924623630630956) (lf 1044928579018194986) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3219847)) (node (node (lf 10537361555) (lf 765686709819359240) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 945830694041976840) (lf 680003) (lf 680003)) (node (lf 16980599019) (lf 1098976173398458418) (lf 16980599019) (lf 16980599019)) (lf 1080971125167358006)) (node (node (lf 1368227) (lf 1098983323445657636) (lf 1368227) (lf 1368227)) (node (lf 1810581) (lf 1098959680724041748) (lf 1810581) (lf 1810581)) (node (lf 3187075) (lf 1098987168514752580) (lf 3187075) (lf 3187075)) (lf 79172890853392))) (node (node (node (lf 13355901063) (lf 774711499716657192) (lf 13355901063) (lf 13355901063)) (node (lf 12684992683) (lf 108858027065412) (lf 12684992683) (lf 12684992683)) (node (lf 16443547813) (lf 990882085223497764) (lf 16443547813) (lf 16443547813)) (lf 3162451)) (node (node (lf 10035244966473436872712) (lf 9298086849239174463532) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9076653869361651925158) (lf 7305649318299359805448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1974385) (lf 115461069619248) (lf 1974385) (lf 1974385)) (lf 107214061027352)) (node (node (lf 1279072873855819796) (lf 990866691188293640) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 57729259986953) (lf 738671705970737172) (lf 57729259986953) (lf 57729259986953)) (node (lf 14020102025499227553884) (lf 134153036562548) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 131954482544752)) (node (node (lf 1368103) (lf 105014769516586) (lf 1368103) (lf 1368103)) (node (lf 121510733373595) (lf 747687702660694052) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293461) (lf 7748542346939895201862) (lf 3293461) (lf 3293461)) (lf 92362466721816)))) (node (node (node (node (lf 548869) (lf 1080959575597105176) (lf 548869) (lf 548869)) (node (lf 57727649128487) (lf 111063492804656) (lf 57727649128487) (lf 57727649128487)) (node (lf 12839492374438441861148) (lf 1098968476816900132) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3211559)) (node (node (lf 1138699) (lf 837761896110571560) (lf 1138699) (lf 1138699)) (node (lf 7583703087) (lf 1098987173548294214) (lf 7583703087) (lf 7583703087)) (node (lf 66527500509225) (lf 1098981674312433702) (lf 66527500509225) (lf 66527500509225)) (lf 3539297)) (node (node (lf 14161207443) (lf 1080959576134516782) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109979) (lf 74771354484744) (lf 138001260109979) (lf 138001260109979)) (node (lf 16846315699) (lf 990900775847247920) (lf 16846315699) (lf 16846315699)) (lf 92369916264488)) (node (node (lf 778255) (lf 909808494965243924) (lf 778255) (lf 778255)) (node (lf 16040714443) (lf 81371108605972) (lf 16040714443) (lf 16040714443)) (node (lf 974959) (lf 120958627971164) (lf 974959) (lf 974959)) (lf 6862945479326081286160))) (node (node (node (lf 1597579) (lf 8855193845887406506012) (lf 1597579) (lf 1597579)) (node (lf 828755251310133384) (lf 1098983324385181746) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 106994141370981130044981282) (lf 1098979475154960420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522871)) (node (node (lf 11611021445) (lf 9298239969427482083368) (lf 11611021445) (lf 11611021445)) (node (lf 133602945163411) (lf 1044956072647655516) (lf 133602945163411) (lf 133602945163411)) (node (lf 7181262891) (lf 103366442434602) (lf 7181262891) (lf 7181262891)) (lf 3539313)) (node (node (lf 3691192343) (lf 8053850184) (lf 3691192343) (lf 3691192343)) (node (lf 138551150084252) (lf 1044936277747367944) (lf 138551150084252) (lf 138551150084252)) (node (lf 2023655) (lf 103366442500146) (lf 2023655) (lf 2023655)) (lf 837765199141748782)) (node (node (lf 270361) (lf 891817740586237988) (lf 270361) (lf 270361)) (node (lf 1522279351784587282) (lf 103364025679892) (lf 1522279351784587282) (lf 1522279351784587282)) (node (lf 8658067569) (lf 1044946176841678922) (lf 8658067569) (lf 8658067569)) (lf 783705504831881232))) (node (node (node (lf 1105927) (lf 1134992876326420508) (lf 1105927) (lf 1105927)) (node (lf 102816082649227) (lf 12819333188) (lf 102816082649227) (lf 102816082649227)) (node (lf 1876069) (lf 8117459195324550135844) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 5301985295) (lf 1080958476085526572) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 666607516205088776) (lf 65424633258023) (lf 65424633258023)) (node (lf 7449731119) (lf 891806191956049962) (lf 7449731119) (lf 7449731119)) (lf 3539325)) (node (node (lf 12550627475) (lf 101164197339144) (lf 12550627475) (lf 12550627475)) (node (lf 11953940559313576148996) (lf 1098953083654275080) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846315707) (lf 9002920932959310135346) (lf 16846315707) (lf 16846315707)) (lf 107214866743354)) (node (node (lf 88253503491431971867082756) (lf 91265841004582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728711) (lf 9002902902068126203924) (lf 1728711) (lf 1728711)) (node (lf 3293443) (lf 111057922768964) (lf 3293443) (lf 3293443)) (lf 79172891050000))) (node (node (node (lf 22541129293829) (lf 774711502937882664) (lf 22541129293829) (lf 22541129293829)) (node (lf 26941189349415) (lf 120952655151172) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047274567) (lf 846770199574429734) (lf 7047274567) (lf 7047274567)) (lf 3293523)) (node (node (lf 10035244966473436872712) (lf 94566053838892) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12416630952) (lf 8560027915313891016712) (lf 12416630952) (lf 12416630952)) (node (lf 13577380161132323242088) (lf 134152767569968) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 113262784528408)) (node (node (lf 14832345243) (lf 74774039224328) (lf 14832345243) (lf 14832345243)) (node (lf 6107553867) (lf 7305649324896429572116) (lf 6107553867) (lf 6107553867)) (node (lf 139105067049149) (lf 120958627840068) (lf 139105067049149) (lf 139105067049149)) (lf 774698303697911824)) (node (node (lf 100617059377319) (lf 909832139498405930) (lf 100617059377319) (lf 100617059377319)) (node (lf 1126020867820241098) (lf 9002758795676143108132) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3490073) (lf 945864780647383110) (lf 3490073) (lf 3490073)) (lf 92367030124568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 4832264216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 127556167467056) (lf 57727112224777) (lf 57727112224777)) (node (lf 16980353181) (lf 7305712384087305895972) (lf 16980353181) (lf 16980353181)) (lf 3162411)) (node (node (lf 1269899) (lf 92365419773992) (lf 1269899) (lf 1269899)) (node (lf 7583703085) (lf 990902975072010314) (lf 7583703085) (lf 7583703085)) (node (lf 132506789404841) (lf 1098969576328691750) (lf 132506789404841) (lf 132506789404841)) (lf 3342691)) (node (node (lf 7748434236364146507923) (lf 1080963973643681844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 1044909887320358920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528306159669) (lf 945866977925742640) (lf 66528306159669) (lf 66528306159669)) (lf 783720904101576748)) (node (node (lf 1319055) (lf 990873288258060308) (lf 1319055) (lf 1319055)) (node (lf 16040714383) (lf 801722102096216084) (lf 16040714383) (lf 16040714383)) (node (lf 2105591) (lf 134152767570028) (lf 2105591) (lf 2105591)) (lf 756683910288834576))) (node (node (node (lf 1409359877) (lf 774704901304713244) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468488) (lf 108864470450246) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1876163) (lf 1044938478649671716) (lf 1876163) (lf 1876163)) (lf 3506491)) (node (node (lf 85771571773572) (lf 6862972516317008347180) (lf 85771571773572) (lf 85771571773572)) (node (lf 1089971177395601554) (lf 1098999263142862940) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16846250155) (lf 909830490230964266) (lf 16846250155) (lf 16846250155)) (lf 3342709)) (node (node (lf 1237127) (lf 1135039055815114848) (lf 1237127) (lf 1237127)) (node (lf 21475229728) (lf 891816089439748104) (lf 21475229728) (lf 21475229728)) (node (lf 1693419988264583272) (lf 1098979476094484530) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1080959579020197934)) (node (node (lf 794657) (lf 945860936114782244) (lf 794657) (lf 794657)) (node (lf 1728659) (lf 1044938477575929876) (lf 1728659) (lf 1728659)) (node (lf 8658034785) (lf 115461338267730) (lf 8658034785) (lf 8658034785)) (lf 9297942718657935556624))) (node (node (node (lf 4765048839) (lf 1080949679992864796) (lf 4765048839) (lf 4765048839)) (node (lf 8633913990596238000266) (lf 120959098388572) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7852630117) (lf 7748542328248197529636) (lf 7852630117) (lf 7852630117)) (lf 3293511)) (node (node (lf 11745222795) (lf 819749698234925100) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 9002677715489687502856) (lf 101717107957911) (lf 101717107957911)) (node (lf 16175194319) (lf 97861098684464) (lf 16175194319) (lf 16175194319)) (lf 3506559)) (node (node (lf 14698373275) (lf 74773166587912) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 8560199052099731406856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298289549712696230074) (lf 9003001997752602951730) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 13087014984)) (node (node (lf 95119098552453) (lf 990883183862710310) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630359) (lf 9002920916466635718676) (lf 1630359) (lf 1630359)) (node (lf 3293449) (lf 115455969345604) (lf 3293449) (lf 3293449)) (lf 756690501989793816))) (node (node (node (lf 40134926016521) (lf 783718698971414568) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384971431) (lf 7248535620) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577798375) (lf 1044926379994775590) (lf 16577798375) (lf 16577798375)) (lf 3490139)) (node (node (lf 10805715081) (lf 1135001672419835948) (lf 10805715081) (lf 10805715081)) (node (lf 1515688) (lf 828753600028393480) (lf 1515688) (lf 1515688)) (node (lf 17248952553) (lf 120958896275504) (lf 17248952553) (lf 17248952553)) (lf 13087211544)) (node (node (lf 14832378013) (lf 747678908379611156) (lf 14832378013) (lf 14832378013)) (node (lf 1053962173398212802) (lf 9002749779680795328532) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104664395965) (lf 945864785747656774) (lf 139104664395965) (lf 139104664395965)) (lf 79171279847440)) (node (node (lf 127005875314855) (lf 1044940128319766570) (lf 127005875314855) (lf 127005875314855)) (node (lf 1126020317460381850) (lf 7305676355290286866468) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490077) (lf 1098987168515063878) (lf 3490077) (lf 3490077)) (lf 819749693805658136)))) (node (node (node (node (lf 1335429) (lf 119853210615832) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 134148203995184) (lf 128104447402149) (lf 128104447402149)) (node (lf 778319) (lf 9002812838871671652388) (lf 778319) (lf 778319)) (lf 3359023)) (node (node (lf 13624270987) (lf 981877084186689576) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 111057922941002) (lf 7583703057) (lf 7583703057)) (node (lf 1080992019110461608) (lf 103365501911082) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178861)) (node (node (lf 10182836931263069331474) (lf 131948912312372) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 139100906021037) (lf 801715507710803976) (lf 139100906021037) (lf 139100906021037)) (node (lf 13724936101522781798452) (lf 1098989367538040880) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 927836092177694764)) (node (node (lf 1237135) (lf 1098983322371915796) (lf 1237135) (lf 1237135)) (node (lf 1687696) (lf 103366442254356) (lf 1687696) (lf 1687696)) (node (lf 2056431) (lf 120958896275524) (lf 2056431) (lf 2056431)) (lf 774698305577123856))) (node (node (node (lf 4630683653) (lf 783712103512260636) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 115461540216914) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1892547) (lf 909817289648930852) (lf 1892547) (lf 1892547)) (lf 3440961)) (node (node (lf 94568470151300) (lf 783720901215895596) (lf 94568470151300) (lf 94568470151300)) (node (lf 64324987412517) (lf 1099005860212703327) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389533805) (lf 1098981674580869162) (lf 8389533805) (lf 8389533805)) (lf 3449251)) (node (node (lf 1269787) (lf 860277697908342792) (lf 1269787) (lf 1269787)) (node (lf 175930450772000) (lf 1044938476770623496) (lf 175930450772000) (lf 175930450772000)) (node (lf 8389615707) (lf 945853783786160178) (lf 8389615707) (lf 8389615707)) (lf 13087014964)) (node (node (lf 319523) (lf 1044940127917113380) (lf 319523) (lf 319523)) (node (lf 2007251) (lf 909808493555908628) (lf 2007251) (lf 2007251)) (node (lf 1056865) (lf 1099005865044639848) (lf 1056865) (lf 1056865)) (lf 1080943082922737680))) (node (node (node (lf 13355786375) (lf 9298239962830412316700) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416811) (lf 12617351263) (lf 59926672416811) (lf 59926672416811)) (node (lf 7852564517) (lf 9002920925262728740900) (lf 7852564517) (lf 7852564517)) (lf 3244363)) (node (node (lf 13892968591) (lf 1080958476085690412) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 6567779555349635563528) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040911055) (lf 12617973808) (lf 16040911055) (lf 16040911055)) (lf 783715955024183312)) (node (node (lf 10478164982626875818004) (lf 909801897895477256) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13893165191) (lf 9002956938666584981512) (lf 13893165191) (lf 13893165191)) (node (lf 68727329366109) (lf 111063292379210) (lf 68727329366109) (lf 68727329366109)) (lf 131954482479200)) (node (node (lf 1026915284316102818) (lf 105014769352746) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 104576584825608357357895706) (lf 1098959680724369428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490065) (lf 1098999263142838340) (lf 3490065) (lf 3490065)) (lf 85768349646872))) (node (node (node (lf 92918464454791) (lf 783718702192640040) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664260774) (lf 909835982755938374) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040911015) (lf 103366442401830) (lf 16040911015) (lf 16040911015)) (lf 3342685)) (node (node (lf 3422724115) (lf 837765194645454894) (lf 3422724115) (lf 3422724115)) (node (lf 1414197357163462682) (lf 765686706665242632) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7852679219) (lf 108856349327408) (lf 7852679219) (lf 7852679219)) (lf 107212853116956)) (node (node (lf 8117414157133615939732) (lf 81370236190740) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6241738821) (lf 765693305077186580) (lf 6241738821) (lf 6241738821)) (node (lf 1153060609606779068) (lf 1098987173078532166) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 6420169578360718196752)) (node (node (lf 8486285992611741450374) (lf 1098971775352168490) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53332555816989) (lf 101166076002340) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522847) (lf 8560280153176907939914) (lf 3522847) (lf 3522847)) (lf 94564442800152))))) (node (node (node (node (node (lf 90117) (lf 95662343831576) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 12818350128) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510321693) (lf 990882084149395492) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 1098993765584830546) (lf 3309861) (lf 3309861))) (node (node (lf 92368171745412) (lf 92365419610152) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695688749) (lf 1044943972181205062) (lf 62125695688749) (lf 62125695688749)) (node (lf 66528037642313) (lf 990895283255345190) (lf 66528037642313) (lf 66528037642313)) (lf 3473761)) (node (node (lf 12013707411) (lf 1080959575597514798) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 765686710691774472) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577880275) (lf 7248314416) (lf 16577880275) (lf 16577880275)) (lf 783718705078321192)) (node (node (lf 221207) (lf 81370236354580) (lf 221207) (lf 221207)) (node (lf 12322920488879339945998) (lf 81368424251412) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1056863) (lf 1098989372101787722) (lf 1056863) (lf 1056863)) (lf 6420223621556246741008))) (node (node (node (lf 1597575) (lf 756690504137375772) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 990896933328093234) (lf 128105521160357) (lf 128105521160357)) (node (lf 942181) (lf 990893084097871908) (lf 942181) (lf 942181)) (lf 3424565)) (node (node (lf 11611021451) (lf 92367030583336) (lf 11611021451) (lf 11611021451)) (node (lf 92487031319405306755432466) (lf 1044950569250971730) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7449976939) (lf 846774597889441834) (lf 7449976939) (lf 7449976939)) (lf 3285391)) (node (node (lf 10537312389) (lf 113256140750920) (lf 10537312389) (lf 10537312389)) (node (lf 138551150198940) (lf 909828288926007304) (lf 138551150198940) (lf 138551150198940)) (node (lf 8121147447) (lf 127550597431344) (lf 8121147447) (lf 8121147447)) (lf 1080958479508570156)) (node (node (lf 270365) (lf 105015978262564) (lf 270365) (lf 270365)) (node (lf 1728595) (lf 1044936278552674324) (lf 1728595) (lf 1728595)) (node (lf 1153058960071049406) (lf 1044943977818423366) (lf 1153058960071049406) (lf 1153058960071049406)) (lf 783705503489703952))) (node (node (node (lf 1220741) (lf 85768349843484) (lf 1220741) (lf 1220741)) (node (lf 102815948431499) (lf 12348915807) (lf 102815948431499) (lf 102815948431499)) (node (lf 1990851) (lf 1098968476817063972) (lf 1990851) (lf 1990851)) (lf 3178821)) (node (node (lf 5301739535) (lf 927836086473228332) (lf 5301739535) (lf 5301739535)) (node (lf 1387172460461588500) (lf 6567707497755597504520) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1957999) (lf 93465736675370) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 10537361547) (lf 74773166424072) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 990866690986770440) (lf 1630403) (lf 1630403)) (node (lf 16980599003) (lf 891810590002561074) (lf 16980599003) (lf 16980599003)) (lf 1135014320695902262)) (node (node (lf 1400995) (lf 1098968476817285156) (lf 1400995) (lf 1400995)) (node (lf 2007189) (lf 7453376399873705295892) (lf 2007189) (lf 2007189)) (node (lf 3195139) (lf 945866977925742660) (lf 3195139) (lf 3195139)) (lf 981863890047156240))) (node (node (node (lf 13356032135) (lf 7600833269868454576168) (lf 13356032135) (lf 13356032135)) (node (lf 12684992677) (lf 111057050353732) (lf 12684992677) (lf 12684992677)) (node (lf 134155989721252) (lf 1044925280752042020) (lf 134155989721252) (lf 134155989721252)) (lf 3195219)) (node (node (lf 1224996691971784712) (lf 981879283209945132) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 7453223270889304653832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62129856946281) (lf 120958627840048) (lf 62129856946281) (lf 62129856946281)) (lf 13086654488)) (node (node (lf 10537361557) (lf 1044940126038065160) (lf 10537361557) (lf 10537361557)) (node (lf 57729259970569) (lf 828752501322055700) (lf 57729259970569) (lf 57729259970569)) (node (lf 14020102025498824900700) (lf 108863999754308) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 138551552344184)) (node (node (lf 30239724216359) (lf 93464864260138) (lf 30239724216359) (lf 30239724216359)) (node (lf 138003542139035) (lf 8117315080136474017828) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326229) (lf 8117477228414757322822) (lf 3326229) (lf 3326229)) (lf 92363808899096)))) (node (node (node (node (lf 90119) (lf 95665565057048) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 115461539381296) (lf 57727112241161) (lf 57727112241161)) (node (lf 16980353243) (lf 828760198977306660) (lf 16980353243) (lf 16980353243)) (lf 3227943)) (node (node (lf 2885804043) (lf 8855274917277769089064) (lf 2885804043) (lf 2885804043)) (node (lf 62125695688721) (lf 1098987168514957382) (lf 62125695688721) (lf 62125695688721)) (node (lf 108807751488355205487820840) (lf 990883183661187110) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162467)) (node (node (lf 12013756563) (lf 9298239972726016966702) (lf 12013756563) (lf 12013756563)) (node (lf 138001260044443) (lf 891787497708060680) (lf 138001260044443) (lf 138001260044443)) (node (lf 16309182643) (lf 1044943972181000240) (lf 16309182643) (lf 16309182643)) (lf 107213658783784)) (node (node (lf 10551960966120767406094) (lf 945860935041040404) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 13893197967) (lf 1098959680723877908) (lf 13893197967) (lf 13893197967)) (node (lf 909407) (lf 1098999267706437724) (lf 909407) (lf 909407)) (lf 756683907067609104))) (node (node (node (lf 1597587) (lf 756690507358601244) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468516) (lf 12819333304) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1892581) (lf 103365099421732) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 11611119761) (lf 1134999473396580392) (lf 11611119761) (lf 11611119761)) (node (lf 133603213598867) (lf 1044956066809110620) (lf 133603213598867) (lf 133603213598867)) (node (lf 16040943819) (lf 101166479147050) (lf 16040943819) (lf 16040943819)) (lf 3178869)) (node (node (lf 12282159251) (lf 138546787385416) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 101164197445640) (lf 1564859) (lf 1564859)) (node (lf 16577781943) (lf 101167015690290) (lf 16577781943) (lf 16577781943)) (lf 981880387217866798)) (node (node (lf 6509830169) (lf 891802892548751396) (lf 6509830169) (lf 6509830169)) (node (lf 12470512453668770955282) (lf 891816090245054484) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8658067553) (lf 111063291756618) (lf 8658067553) (lf 8658067553)) (lf 783705506442493968))) (node (node (node (lf 1006706695) (lf 927827291588378652) (lf 1006706695) (lf 1006706695)) (node (lf 6862972516324592599178) (lf 12617244740) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7315726437) (lf 8560181053094384680996) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 9731956871) (lf 1135001672419278892) (lf 9731956871) (lf 9731956871)) (node (lf 1396180759362289686) (lf 7453151213295266594824) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 110620845065368920025317422) (lf 1044928579286925354) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359103)) (node (node (lf 14698111123) (lf 105015978033160) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 891787500258377736) (lf 1630279) (lf 1630279)) (node (lf 16846250203) (lf 945853785531105330) (lf 16846250203) (lf 16846250203)) (lf 1080966176089964602)) (node (node (lf 88255274378863047984037892) (lf 891803992060379174) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2023635) (lf 8117477200926966628372) (lf 2023635) (lf 2023635)) (node (lf 3350935) (lf 1098989367538040900) (lf 3350935) (lf 3350935)) (lf 1134986279256850448))) (node (node (node (lf 40133315338245) (lf 9297933724652820332584) (lf 40133315338245) (lf 40133315338245)) (node (lf 61026049777679) (lf 127556167467076) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047274535) (lf 101166210220070) (lf 7047274535) (lf 7047274535)) (lf 3342675)) (node (node (lf 1225005489071464456) (lf 1135001672419639340) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 12416630952) (lf 738665112927502344) (lf 12416630952) (lf 12416630952)) (node (lf 13577380161132323242032) (lf 12617023536) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 119859854393368)) (node (node (lf 10805813397) (lf 1098953083654496264) (lf 10805813397) (lf 10805813397)) (node (lf 6107521035) (lf 7453223277486374420500) (lf 6107521035) (lf 6107521035)) (node (lf 141304224719069) (lf 127555697705028) (lf 141304224719069) (lf 141304224719069)) (lf 783705503086870544)) (node (node (lf 96218610196615) (lf 909820589593149482) (lf 96218610196615) (lf 96218610196615)) (node (lf 990912328639266970) (lf 828755800930730020) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 9002956972751445442630) (lf 3375389) (lf 3375389)) (lf 1134999473395925016)))) (node (node (node (node (lf 1106053) (lf 6442876952) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 12818677808) (lf 57727649128457) (lf 57727649128457)) (node (lf 138553297944732) (lf 8117369123332002562084) (lf 138553297944732) (lf 138553297944732)) (lf 3195179)) (node (node (lf 1400971) (lf 1080956277062434856) (lf 1400971) (lf 1400971)) (node (lf 62125695672337) (lf 1044946177043005514) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506789388457) (lf 990883184735125542) (lf 132506789388457) (lf 132506789388457)) (lf 3178857)) (node (node (lf 1220629) (lf 6443040820) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 74774038839304) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68727329415221) (lf 990902974870536240) (lf 68727329415221) (lf 68727329415221)) (lf 94568939159596)) (node (node (lf 1269911) (lf 1044916484390510612) (lf 1269911) (lf 1269911)) (node (lf 1071970524325265550) (lf 7305712375291212873748) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2105583) (lf 108864268189764) (lf 2105583) (lf 2105583)) (lf 9297915697060171284496))) (node (node (node (lf 2483101701) (lf 774704904257503260) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962452104) (lf 108863999959110) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1876131) (lf 103365099749412) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 94567664795780) (lf 783720897994670124) (lf 94567664795780) (lf 94567664795780)) (node (lf 1089973376418857106) (lf 127556167499880) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15772246187) (lf 990895283523780650) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 1499287) (lf 138546787582048) (lf 1499287) (lf 1499287)) (node (lf 21475885104) (lf 909830487949262856) (lf 21475885104) (lf 21475885104)) (node (lf 1693423836756623464) (lf 1044938479589195826) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 1080971124630487086)) (node (node (lf 10805813393) (lf 945846088077295652) (lf 10805813393) (lf 10805813393)) (node (lf 16309248211) (lf 103364026007572) (lf 16309248211) (lf 16309248211)) (node (lf 1056889) (lf 1044956072446328924) (lf 1056889) (lf 1056889)) (lf 819734300642934800))) (node (node (node (lf 9597689991) (lf 85769960816668) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 120958896300124) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315693637) (lf 8117477209723059650596) (lf 7315693637) (lf 7315693637)) (lf 3342663)) (node (node (lf 13892706443) (lf 9297978762848117375020) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 6125057697579801018376) (lf 135802102669491) (lf 135802102669491)) (node (lf 16175194287) (lf 945853783786012720) (lf 16175194287) (lf 16175194287)) (lf 3539327)) (node (node (lf 8043618171440365453450) (lf 891817738707189768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736542807803314182) (lf 909801898767892488) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2072701) (lf 9003056040948131495986) (lf 2072701) (lf 2072701)) (lf 113262784675918)) (node (node (lf 125905692598437) (lf 1044926379995160614) (lf 125905692598437) (lf 125905692598437)) (node (lf 2023575) (lf 990873289130475540) (lf 2023575) (lf 2023575)) (node (lf 3326217) (lf 1098993765584617540) (lf 3326217) (lf 3326217)) (lf 774704900767711256))) (node (node (node (lf 40134926082057) (lf 8043564134837543878696) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384971407) (lf 134153237332036) (lf 131403384971407) (lf 131403384971407)) (node (lf 15638257863) (lf 828760199111524390) (lf 15638257863) (lf 15638257863)) (lf 3178845)) (node (node (lf 1187977) (lf 95662343880750) (lf 1187977) (lf 1187977)) (node (lf 1531963) (lf 846767998537875464) (lf 1531963) (lf 1531963)) (node (lf 140753663541480) (lf 127555966140464) (lf 140753663541480) (lf 140753663541480)) (lf 138551552344088)) (node (node (lf 12684861589) (lf 860280997248581652) (lf 12684861589) (lf 12684861589)) (node (lf 981897982089117834) (lf 846767999343181844) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153060609606975708) (lf 990900782021443654) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 1080943082922508304)) (node (node (lf 100617059360903) (lf 105014769844266) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810525) (lf 8560054952304818077732) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 8560235117180634153034) (lf 3522845) (lf 3522845)) (lf 94562832187416)))) (node (node (node (node (lf 1597573) (lf 131948912312344) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 105015709941810) (lf 101716168335497) (lf 101716168335497)) (node (lf 1585337444088922204) (lf 103366442385444) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3408175)) (node (node (lf 11476885643) (lf 8855419032465845207080) (lf 11476885643) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 1098989372571549770) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 128108541542568) (lf 93463052156970) (lf 128108541542568) (lf 128108541542568)) (lf 3244397)) (node (node (lf 10182836929063844724740) (lf 8053850164) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139100906021021) (lf 9002812823478508863496) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980549875) (lf 115455969345584) (lf 16980549875) (lf 16980549875)) (lf 981879287706239020)) (node (node (lf 1564815) (lf 860280998322323492) (lf 1564815) (lf 1564815)) (node (lf 16107815056) (lf 101165002424340) (lf 16107815056) (lf 16107815056)) (node (lf 2056383) (lf 127555966140484) (lf 2056383) (lf 2056383)) (lf 774698307187736592))) (node (node (node (lf 4630814725) (lf 8855220867485170778140) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 120959098355804) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1892515) (lf 945846087204765732) (lf 1892515) (lf 1892515)) (lf 3473729)) (node (node (lf 1171471) (lf 9297942734051098345516) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 134153237332076) (lf 64324987412501) (lf 64324987412501)) (node (lf 68727060930605) (lf 891806189405896746) (lf 68727060930605) (lf 68727060930605)) (lf 3506553)) (node (node (lf 3959660571) (lf 738665112055087112) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 103363220701192) (lf 565315) (lf 565315)) (node (lf 8389615675) (lf 990889780730953778) (lf 8389615675) (lf 8389615675)) (lf 107214598111286)) (node (node (lf 352291) (lf 1044925280483532836) (lf 352291) (lf 352291)) (node (lf 1728661) (lf 990873288056537108) (lf 1728661) (lf 1728661)) (node (lf 17249050865) (lf 134153036005484) (lf 17249050865) (lf 17249050865)) (lf 981863889644355600))) (node (node (node (lf 11208351879) (lf 6420241649148895789096) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 134153237921908) (lf 59926403964965) (lf 59926403964965)) (node (lf 6778560549) (lf 8117513238520078680100) (lf 6778560549) (lf 6778560549)) (lf 3359055)) (node (node (lf 7600842263877932630150) (lf 94566053642284) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 828752500516749320) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040911023) (lf 12348588080) (lf 16040911023) (lf 16040911023)) (lf 89619862126608)) (node (node (lf 10478164982626875818004) (lf 945860934235734024) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035941177349128326) (lf 990866692060708872) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 114852675792889672658419804) (lf 120958897029212) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 10939727968)) (node (node (lf 8412490009117514285188) (lf 860285396771553322) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 104576584825607806998102042) (lf 747687701318516772) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522833) (lf 127550597431364) (lf 3522833) (lf 3522833)) (lf 1134992876326060056))) (node (node (node (lf 92918464454789) (lf 9297942731852075089960) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260750) (lf 945864786217418822) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577781959) (lf 1044936279760633894) (lf 16577781959) (lf 16577781959)) (lf 3318163)) (node (node (lf 5570207763) (lf 95663954657326) (lf 5570207763) (lf 5570207763)) (node (lf 1414197357163397146) (lf 846770197561163784) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 7718199347) (lf 111055641018416) (lf 7718199347) (lf 7718199347)) (lf 878301993364799516)) (node (node (lf 270363) (lf 860285395295158292) (lf 270363) (lf 270363)) (node (lf 7315480645) (lf 765693307761541140) (lf 7315480645) (lf 7315480645)) (node (lf 1139548161054572732) (lf 945866984770912330) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 702640713149677584)) (node (node (lf 8486322021408760414342) (lf 105015306240048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8389369947) (lf 103365099257892) (lf 8389369947) (lf 8389369947)) (node (lf 3178789) (lf 990902975944425546) (lf 3178789) (lf 3178789)) (lf 1080958476085461016))))) (node (node (node (node (node (lf 155653) (lf 981880382318559256) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 6375899184) (lf 57727112241189) (lf 57727112241189)) (node (lf 68725987057693) (lf 1044925280483147812) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326245) (lf 1098999263142969436) (lf 3326245) (lf 3326245))) (node (node (lf 92368641532038) (lf 1080956277062271016) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288719401) (lf 108864469827654) (lf 3288719401) (lf 3288719401)) (node (lf 66528037642281) (lf 1044938478783889446) (lf 66528037642281) (lf 66528037642281)) (lf 3490145)) (node (node (lf 14161191059) (lf 95665565466670) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393259) (lf 101164196954120) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577880243) (lf 134148203774000) (lf 16577880243) (lf 16577880243)) (lf 878297596123529256)) (node (node (lf 221199) (lf 891794096455729172) (lf 221199) (lf 221199)) (node (lf 12322920488879339913230) (lf 990873288056373268) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1007735) (lf 990907379091210322) (lf 1007735) (lf 1007735)) (lf 756683905725431824))) (node (node (node (lf 1204363) (lf 8043537106642709839900) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 1044940128856637490) (lf 128104447385737) (lf 128104447385737)) (node (lf 942183) (lf 1044936279626416164) (lf 942183) (lf 942183)) (lf 3359031)) (node (node (lf 11611119755) (lf 1134999473396383784) (lf 11611119755) (lf 11611119755)) (node (lf 102816619585683) (lf 115455969452114) (lf 102816619585683) (lf 102816619585683)) (node (lf 7315742795) (lf 801734199408476202) (lf 7315742795) (lf 7315742795)) (lf 3457393)) (node (node (lf 85771907383428) (lf 119853210615880) (lf 85771907383428) (lf 85771907383428)) (node (lf 1135011022429847708) (lf 945857085945036808) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 2023667) (lf 1099005860212703280) (lf 2023667) (lf 2023667)) (lf 1080958476085649452)) (node (node (lf 6509830173) (lf 105014366863396) (lf 6509830173) (lf 6509830173)) (node (lf 1522279352254488642) (lf 101165002752020) (lf 1522279352254488642) (lf 1522279352254488642)) (node (lf 2105473) (lf 108864268501062) (lf 2105473) (lf 2105473)) (lf 6715398548333900709904))) (node (node (node (lf 1351813) (lf 981870486714122268) (lf 1351813) (lf 1351813)) (node (lf 129205167038635) (lf 134153237889140) (lf 129205167038635) (lf 129205167038635)) (node (lf 1990819) (lf 7453376408669798318116) (lf 1990819) (lf 1990819)) (lf 3195205)) (node (node (lf 5301723147) (lf 981879282806980652) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 828743704423596040) (lf 1499191) (lf 1499191)) (node (lf 7584211023) (lf 1098971775351947306) (lf 7584211023) (lf 7584211023)) (lf 3416479)) (node (node (lf 12550643867) (lf 860285394489851912) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 1044909887320522760) (lf 1663171) (lf 1663171)) (node (lf 16980598971) (lf 9002902918560800620594) (lf 16980598971) (lf 16980598971)) (lf 981886984287633466)) (node (node (lf 1466531) (lf 105015709843494) (lf 1466531) (lf 1466531)) (node (lf 16443482261) (lf 8117459186528457113620) (lf 16443482261) (lf 16443482261)) (node (lf 3219847) (lf 990902974870536260) (lf 3219847) (lf 3219847)) (lf 9298140877041540218896))) (node (node (node (lf 7305658333200028598407) (lf 774711501327269928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103365704237220) (lf 115461539381316) (lf 103365704237220) (lf 103365704237220)) (node (lf 1892455) (lf 9003056033251550101540) (lf 1892455) (lf 1892455)) (lf 3227987)) (node (node (lf 1225005488064806920) (lf 9298140892434703007788) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 9076653869361651826838) (lf 7748371176069194350600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62129722695729) (lf 127555697705008) (lf 62129722695729) (lf 62129722695729)) (lf 107214597963800)) (node (node (lf 103914386186389) (lf 1044909887320743944) (lf 103914386186389) (lf 103914386186389)) (node (lf 1477237857281687620) (lf 846766899831537684) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 139105067245789) (lf 111063023042628) (lf 139105067245789) (lf 139105067245789)) (lf 702640708586242064)) (node (node (lf 88859811084653856798556166) (lf 891817740988891178) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410684874907) (lf 8560036937906308562980) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375385) (lf 8560199086184591867974) (lf 3375385) (lf 3375385)) (lf 92365419511832)))) (node (node (node (node (lf 155655) (lf 1135002771930857496) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 115455096930352) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832853149) (lf 846774597486788644) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 5033517067) (lf 837761897721184296) (lf 5033517067) (lf 5033517067)) (node (lf 3288703017) (lf 945866978798223434) (lf 3288703017) (lf 3288703017)) (node (lf 108807456308923179341512744) (lf 1044926379994939430) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195235)) (node (node (lf 14161240211) (lf 100060390408244) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 945830694041813000) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224480056519836713138) (lf 108858899480624) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1080956280485314600)) (node (node (lf 1319067) (lf 945837291984273428) (lf 1319067) (lf 1319067)) (node (lf 16040714439) (lf 828760197903564820) (lf 16040714439) (lf 16040714439)) (node (lf 14093889000144529899614) (lf 127555697737832) (lf 14093889000144529899614) (lf 14093889000144529899614)) (lf 756683908678221840))) (node (node (node (lf 7158066364012550996100) (lf 9297915703657241051164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 12819300420) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925349) (lf 891816091318796324) (lf 1925349) (lf 1925349)) (lf 3391803)) (node (node (lf 11611119749) (lf 783720896652492844) (lf 11611119749) (lf 11611119749)) (node (lf 837769598262853778) (lf 120959097733212) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16040943787) (lf 1098979475557613610) (lf 16040943787) (lf 16040943787)) (lf 3277173)) (node (node (lf 1237139) (lf 1135026961187078234) (lf 1237139) (lf 1237139)) (node (lf 1564855) (lf 1098979473275912200) (lf 1564855) (lf 1564855)) (node (lf 2023607) (lf 990893085037396018) (lf 2023607) (lf 2023607)) (lf 95668451147822)) (node (node (lf 270353) (lf 909832139095752740) (lf 270353) (lf 270353)) (node (lf 1794259) (lf 909830488754569236) (lf 1794259) (lf 1794259)) (node (lf 1056893) (lf 1098989372370223178) (lf 1056893) (lf 1056893)) (lf 8855220860888101011472))) (node (node (node (lf 2617319431) (lf 981870487116922908) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 108864268394566) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7047258181) (lf 891802893421166628) (lf 7047258181) (lf 7047258181)) (lf 3162439)) (node (node (lf 11745239183) (lf 819749695013699628) (lf 11745239183) (lf 11745239183)) (node (lf 1396180759362191382) (lf 8117233999950018412552) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 16175194347) (lf 101167015542832) (lf 16175194347) (lf 16175194347)) (lf 3383707)) (node (node (lf 12550627467) (lf 103363220594696) (lf 12550627467) (lf 12550627467)) (node (lf 12027736546106405347394) (lf 7748542312855034740744) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16846250171) (lf 9002956961756329164850) (lf 16846250171) (lf 16846250171)) (lf 6443040803)) (node (node (lf 88255274414891845003001860) (lf 909818390569893926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728663) (lf 8560199058696801173524) (lf 1728663) (lf 1728663)) (node (lf 3178761) (lf 990907372917112900) (lf 3178761) (lf 3178761)) (lf 1080943083460100112))) (node (node (node (lf 22541666230281) (lf 783718697629237288) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328842871013457934) (lf 127550328922180) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6912794663) (lf 103365233475622) (lf 6912794663) (lf 6912794663)) (lf 3359067)) (node (node (lf 9731956873) (lf 1080958476622889004) (lf 9731956873) (lf 9731956873)) (node (lf 1515702) (lf 9002749773083725561864) (lf 1515702) (lf 1515702)) (node (lf 13577380161132323209264) (lf 108864268189744) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 13087014936)) (node (node (lf 103914654638229) (lf 860277698713649172) (lf 103914654638229) (lf 103914654638229)) (node (lf 99740291233317385788735498) (lf 8560027921910960783380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141304224719037) (lf 12348915780) (lf 141304224719037) (lf 141304224719037)) (lf 79168327057424)) (node (node (lf 127005338443943) (lf 945860936517435434) (lf 127005338443943) (lf 127005338443943)) (node (lf 1126020867820241050) (lf 846770199440212004) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3391773) (lf 990900776921169990) (lf 3391773) (lf 3391773)) (lf 783720896249823256)))) (node (node (node (node (lf 1138821) (lf 131948911951896) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 7248535600) (lf 101716168335525) (lf 101716168335525)) (node (lf 794719) (lf 8560090981101837107236) (lf 794719) (lf 794719)) (lf 3244331)) (node (node (lf 1663115) (lf 1134999473396187176) (lf 1663115) (lf 1663115)) (node (lf 3288670225) (lf 1044946171204460618) (lf 3288670225) (lf 3288670225)) (node (lf 131957033582820) (lf 1044926380263669798) (lf 131957033582820) (lf 131957033582820)) (lf 3211625)) (node (node (lf 29139004497941) (lf 131948912115764) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227823600260169882) (lf 1098953083654111240) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68727597867061) (lf 1044946171204288560) (lf 68727597867061) (lf 68727597867061)) (lf 819749701120606252)) (node (node (lf 1269903) (lf 105013293449236) (lf 1269903) (lf 1269903)) (node (lf 16174932113) (lf 8560090972305744085012) (lf 16174932113) (lf 16174932113)) (node (lf 2105535) (lf 111063291478084) (lf 2105535) (lf 2105535)) (lf 6420241635954756255760))) (node (node (node (lf 4630585349) (lf 8855211860285916020764) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 111063493705802) (lf 1400875) (lf 1400875)) (node (lf 1925351) (lf 1098981674178215972) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 94568470151306) (lf 783720899605282860) (lf 94568470151306) (lf 94568470151306)) (node (lf 8929061901273685835922) (lf 127550597431391) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126030764498567338) (lf 1044938479052324906) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3375481)) (node (node (lf 1261025489527685140) (lf 1135039055815180400) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 21475885088) (lf 945859284968292360) (lf 21475885088) (lf 21475885088)) (node (lf 1693423836756607080) (lf 103366039273522) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 1135002774548742190)) (node (node (lf 10805805200) (lf 990896932388569124) (lf 10805805200) (lf 10805805200)) (node (lf 16309182611) (lf 1098981673104474132) (lf 16309182611) (lf 16309182611)) (node (lf 8657969249) (lf 120958896406620) (lf 8657969249) (lf 8657969249)) (lf 79169669464080))) (node (node (node (lf 10134560903) (lf 1134992876326617116) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 127556168155240) (lf 1417261) (lf 1417261)) (node (lf 7315693605) (lf 8560199067492894195748) (lf 7315693605) (lf 7315693605)) (lf 3424585)) (node (node (lf 11745222791) (lf 837764095133827116) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 6272631650169745866760) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040943823) (lf 97863783039024) (lf 16040943823) (lf 16040943823)) (lf 107212047581200)) (node (node (lf 1286173) (lf 891787499385962504) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 9002920909869565952008) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727732084845) (lf 1098976173398786098) (lf 68727732084845) (lf 68727732084845)) (lf 119859854442586)) (node (node (lf 125905424130181) (lf 91266713640998) (lf 125905424130181) (lf 125905424130181)) (node (lf 135254024700054) (lf 9003001981259928535060) (lf 135254024700054) (lf 135254024700054)) (node (lf 3375377) (lf 1044956066809086020) (lf 3375377) (lf 3375377)) (lf 783712100156669976))) (node (node (node (lf 79791760605864921497911300) (lf 783718700582027304) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 134148203995204) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638257831) (lf 846774597621006374) (lf 15638257831) (lf 15638257831)) (lf 3244381)) (node (node (lf 1319057) (lf 95663954493486) (lf 1319057) (lf 1319057)) (node (lf 32439015923739) (lf 747672309497905160) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990771) (lf 12617351216) (lf 1990771) (lf 1990771)) (lf 756694358065217564)) (node (node (lf 14832345237) (lf 765693306889125908) (lf 14832345237) (lf 14832345237)) (node (lf 1053955576127045770) (lf 747678906567671828) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153060609606975676) (lf 1044943977549987910) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1134986279256260624)) (node (node (lf 6715398561535624495238) (lf 93465736896554) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6510321755) (lf 765702103854563364) (lf 6510321755) (lf 6510321755)) (node (lf 3359007) (lf 945866979670638666) (lf 3359007) (lf 3359007)) (lf 927836086473162776)))) (node (node (node (node (lf 1138823) (lf 8053850136) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 105015978377266) (lf 128105521160359) (lf 128105521160359)) (node (lf 12987084341976450695200) (lf 101166076166180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178801)) (node (node (lf 13624369291) (lf 981877085797302312) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1098989367538212938) (lf 1466419) (lf 1466419)) (node (lf 131957033582760) (lf 990885382684278826) (lf 131957033582760) (lf 131957033582760)) (lf 3309933)) (node (node (lf 10182836931262867980292) (lf 100062001168438) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 139100905906333) (lf 103366442156040) (lf 139100905906333) (lf 139100905906333)) (node (lf 16980549861) (lf 1044956066809086000) (lf 16980549861) (lf 16980549861)) (lf 94568939520044)) (node (node (lf 855771900466610318) (lf 105014366699556) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 16107815056) (lf 891813891221798932) (lf 16107815056) (lf 16107815056)) (node (lf 2023663) (lf 12617351236) (lf 2023663) (lf 2023663)) (lf 8855211853688846254096))) (node (node (node (lf 1122437) (lf 9297942725255005323292) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 127556168122472) (lf 102816082665643) (lf 102816082665643)) (node (lf 1990891) (lf 990882084149559332) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 1140973579) (lf 819749693805723692) (lf 1140973579) (lf 1140973579)) (node (lf 64324987297813) (lf 134148204101727) (lf 64324987297813) (lf 64324987297813)) (node (lf 7584194605) (lf 909820588183814186) (lf 7584194605) (lf 7584194605)) (lf 3539321)) (node (node (lf 6107144219) (lf 747672311309844488) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 1098981672299167752) (lf 581699) (lf 581699)) (node (lf 8255135803) (lf 1044932977064706098) (lf 8255135803) (lf 8255135803)) (lf 981891933365026870)) (node (node (lf 417827) (lf 105014367191076) (lf 417827) (lf 417827)) (node (lf 16443482323) (lf 1044916484390289428) (lf 16443482323) (lf 16443482323)) (node (lf 17249042672) (lf 990900775847247940) (lf 17249042672) (lf 17249042672)) (lf 79171280240656))) (node (node (node (lf 13355835527) (lf 774711498374479912) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416805) (lf 134153036005471) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443580645) (lf 945846088949710884) (lf 16443580645) (lf 16443580645)) (lf 3408207)) (node (node (lf 1187857) (lf 1135001672419442732) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 846766899026231304) (lf 135801968320663) (lf 135801968320663)) (node (lf 16040714415) (lf 108863999754288) (lf 16040714415) (lf 16040714415)) (lf 107212048171024)) (node (node (lf 1279072873855819802) (lf 945830694914506760) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 57729259987013) (lf 1044909887589253128) (lf 57729259987013) (lf 57729259987013)) (node (lf 14020102025499227619436) (lf 127555966795880) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 13087211616)) (node (node (lf 1026913085091496068) (lf 105015709876266) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121510733439179) (lf 828753601907441700) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178773) (lf 1099005860212703300) (lf 3178773) (lf 3178773)) (lf 774711497837576216))) (node (node (node (lf 756683911430455428) (lf 837761893560385576) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664227982) (lf 945864779774967878) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577781927) (lf 1098979475289178150) (lf 16577781927) (lf 16577781927)) (lf 3375457)) (node (node (lf 5570453523) (lf 1080959575597318190) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 765686708007419912) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577896691) (lf 115454224400432) (lf 16577896691) (lf 16577896691)) (lf 107212853477404)) (node (node (lf 270359) (lf 801722103908155412) (lf 270359) (lf 270359)) (node (lf 7315628107) (lf 801722100888240148) (lf 7315628107) (lf 7315628107)) (node (lf 1153060609204125884) (lf 990902981044699210) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 8855139796094808195088)) (node (node (lf 8486322024707295297670) (lf 12819300400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241869853) (lf 90164517273636) (lf 6241869853) (lf 6241869853)) (node (lf 3195173) (lf 9003056054142271029322) (lf 3195173) (lf 3195173)) (lf 94566053412888))))) (node (node (node (node (node (lf 286725) (lf 95663954444312) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 108858027065392) (lf 26940786663433) (lf 26940786663433)) (node (lf 8389369885) (lf 90167201628196) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 92368641532036) (lf 819747497601056808) (lf 92368641532036) (lf 92368641532036)) (node (lf 3288719377) (lf 108858899685446) (lf 3288719377) (lf 3288719377)) (node (lf 62129453998121) (lf 103365233967142) (lf 62129453998121) (lf 62129453998121)) (lf 3514795)) (node (node (lf 12013723795) (lf 1135002771931267118) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 103363220209672) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846315731) (lf 945864778902454320) (lf 16846315731) (lf 16846315731)) (lf 92369915904040)) (node (node (lf 188431) (lf 909832138022010900) (lf 188431) (lf 188431)) (node (lf 13893198023) (lf 1044916484390125588) (lf 13893198023) (lf 13893198023)) (node (lf 1007727) (lf 115461069832274) (lf 1007727) (lf 1007727)) (lf 6715371526736136437776))) (node (node (node (lf 1335435) (lf 756690505747988508) (lf 1335435) (lf 1335435)) (node (lf 128105521160329) (lf 105015306715186) (lf 128105521160329) (lf 128105521160329)) (node (lf 942187) (lf 101166076493860) (lf 942187) (lf 942187)) (lf 3424567)) (node (node (lf 10537279621) (lf 1080956277599633448) (lf 10537279621) (lf 10537279621)) (node (lf 133603213631667) (lf 1098993765584724050) (lf 133603213631667) (lf 133603213631667)) (node (lf 7315742763) (lf 9002812842170206535722) (lf 7315742763) (lf 7315742763)) (lf 3482023)) (node (node (lf 1237015) (lf 131948912312392) (lf 1237015) (lf 1237015)) (node (lf 1135011022429847708) (lf 990893082218823688) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577880247) (lf 134148204101680) (lf 16577880247) (lf 16577880247)) (lf 95668450787374)) (node (node (lf 2214797329) (lf 90166329376804) (lf 2214797329) (lf 2214797329)) (node (lf 1522266157645053970) (lf 1098979474081218580) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 8658067577) (lf 990902981313134666) (lf 8658067577) (lf 8658067577)) (lf 6862972500923845558288))) (node (node (node (lf 11074183301) (lf 85768350007324) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498123) (lf 134152767570015) (lf 129204227498123) (lf 129204227498123)) (node (lf 8929278100447367282850) (lf 7748524313849688014884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741)) (node (node (lf 5301723143) (lf 94564442865708) (lf 5301723143) (lf 5301723143)) (node (lf 30239992635415) (lf 846758102933078024) (lf 30239992635415) (lf 30239992635415)) (node (lf 7584210991) (lf 8560181056392919564330) (lf 7584210991) (lf 7584210991)) (lf 3506557)) (node (node (lf 14698127515) (lf 105015709597704) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 74774039003144) (lf 1728707) (lf 1728707)) (node (lf 16846315739) (lf 909824988512075826) (lf 16846315739) (lf 16846315739)) (lf 102265520914490)) (node (node (lf 1351717) (lf 103365233860646) (lf 1351717) (lf 1351717)) (node (lf 134155184259220) (lf 891794097328144404) (lf 134155184259220) (lf 134155184259220)) (node (lf 3285391) (lf 1044946171204288580) (lf 3285391) (lf 3285391)) (lf 1080943082923098128))) (node (node (node (lf 1122313) (lf 8855211866882985787432) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 115455096930372) (lf 1433647) (lf 1433647)) (node (lf 7449944167) (lf 1098968476817391652) (lf 7449944167) (lf 7449944167)) (lf 3277139)) (node (node (lf 1225005489071464462) (lf 1080958476085887020) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 9076653868811560468630) (lf 8117306057544056471560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 70926084186161) (lf 12348915760) (lf 70926084186161) (lf 70926084186161)) (lf 13086818328)) (node (node (lf 12684861595) (lf 105012488142856) (lf 12684861595) (lf 12684861595)) (node (lf 1663051) (lf 738671707312914452) (lf 1663051) (lf 1663051)) (node (lf 139105067245757) (lf 115461069619268) (lf 139105067245757) (lf 139105067245757)) (lf 756683904919994384)) (node (node (lf 88859811120682653817520134) (lf 891806191083634730) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138003407790235) (lf 747687705345048612) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424537) (lf 9002920943954426413126) (lf 3424537) (lf 3424537)) (lf 1080956277062172696)))) (node (node (node (node (lf 155659) (lf 100059182432280) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 120959097602096) (lf 57727649128485) (lf 57727649128485)) (node (lf 139103053766813) (lf 801730898189238308) (lf 139103053766813) (lf 139103053766813)) (lf 3326247)) (node (node (lf 1171595) (lf 927833887450136616) (lf 1171595) (lf 1171595)) (node (lf 3288702993) (lf 990902981514461258) (lf 3288702993) (lf 3288702993)) (node (lf 108807751456828358694338600) (lf 91266713419814) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309923)) (node (node (lf 14161436819) (lf 100062001020980) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 990866690986606600) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2007157) (lf 1098987168514752560) (lf 2007157) (lf 2007157)) (lf 1080971124227833896)) (node (node (lf 1319063) (lf 990896931314827284) (lf 1319063) (lf 1319063)) (node (lf 13893165199) (lf 846774596413046804) (lf 13893165199) (lf 13893165199)) (node (lf 2105595) (lf 1099005864776204392) (lf 2105595) (lf 2105595)) (lf 8855193839290336739344))) (node (node (node (lf 1089541) (lf 6420241642551826022428) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 12348809284) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1990885) (lf 909830489828311076) (lf 1990885) (lf 1990885)) (lf 3440955)) (node (node (lf 774704907479498884) (lf 6715398563727063498796) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 1089973376620322978) (lf 120953527591004) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16846250187) (lf 103365502074922) (lf 16846250187) (lf 16846250187)) (lf 3309941)) (node (node (lf 12282159239) (lf 131949449314400) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 103363220373512) (lf 1564847) (lf 1564847)) (node (lf 1693423836756623476) (lf 101167016017970) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 107214061436974)) (node (node (lf 6509830161) (lf 909817291058266148) (lf 6509830161) (lf 6509830161)) (node (lf 1990867) (lf 990895282047385620) (lf 1990867) (lf 1990867)) (node (lf 8658034801) (lf 1044950574888190034) (lf 8658034801) (lf 8658034801)) (lf 783705508053106704))) (node (node (node (lf 4764803079) (lf 9298140883638609985564) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 111063291650122) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047258149) (lf 9002902910864219226148) (lf 7047258149) (lf 7047258149)) (lf 3211591)) (node (node (lf 13892722831) (lf 819749696624312364) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 666607518889443336) (lf 101717107957927) (lf 101717107957927)) (node (lf 16175194343) (lf 103366038798384) (lf 16175194343) (lf 16175194343)) (lf 3408255)) (node (node (lf 14698111115) (lf 105012487815176) (lf 14698111115) (lf 14698111115)) (node (lf 12027628456416746422278) (lf 8117477194329896861704) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16846119099) (lf 990889781804892210) (lf 16846119099) (lf 16846119099)) (lf 6443040835)) (node (node (lf 88255274414894044026257412) (lf 945847187588923430) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2023623) (lf 909808495837659156) (lf 2023623) (lf 2023623)) (node (lf 3211529) (lf 1044950569250865220) (lf 3211529) (lf 3211529)) (lf 9298239956233342550032))) (node (node (node (lf 40133852274697) (lf 6862972514117985091624) (lf 40133852274697) (lf 40133852274697)) (node (lf 96218744414351) (lf 12818677828) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040927463) (lf 91264028901414) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 1187983) (lf 9298239971626505338924) (lf 1187983) (lf 1187983)) (node (lf 12416630952) (lf 747672308155727880) (lf 12416630952) (lf 12416630952)) (node (lf 16175194345) (lf 111063291478064) (lf 16175194345) (lf 16175194345)) (lf 131954482479128)) (node (node (lf 12684894365) (lf 738671709124853780) (lf 12684894365) (lf 12684894365)) (node (lf 129207314800843) (lf 738671709997269012) (lf 129207314800843) (lf 129207314800843)) (node (lf 141304224522429) (lf 134152767569988) (lf 141304224522429) (lf 141304224522429)) (lf 79169669234704)) (node (node (lf 100616656707719) (lf 945849386612178986) (lf 100616656707719) (lf 100616656707719)) (node (lf 1126020867820175514) (lf 765702101170208804) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3440925) (lf 1044943972449714246) (lf 3440925) (lf 3440925)) (lf 94561490010136)))) (node (node (node (node (lf 1204357) (lf 6443040792) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 134153237332016) (lf 92919941079177) (lf 92919941079177)) (node (lf 778331) (lf 801730900873592868) (lf 778331) (lf 778331)) (lf 3326251)) (node (node (lf 11476787339) (lf 927833888658145320) (lf 11476787339) (lf 11476787339)) (node (lf 7583703081) (lf 111063493083210) (lf 7583703081) (lf 7583703081)) (node (lf 1080992019110461608) (lf 101166478655530) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309929)) (node (node (lf 10182728842672787832836) (lf 119853210615860) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399599773) (lf 828760197098258440) (lf 103916399599773) (lf 103916399599773)) (node (lf 13724918087124272316468) (lf 111057922768944) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 837764099630121004)) (node (node (lf 1564827) (lf 81371108990996) (lf 1564827) (lf 1564827)) (node (lf 1966286) (lf 801722104780570644) (lf 1966286) (lf 1966286)) (node (lf 2056439) (lf 115461338054724) (lf 2056439) (lf 2056439)) (lf 774698304234946576))) (node (node (node (lf 2483200005) (lf 774704905868115996) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 111063023214666) (lf 32438747504683) (lf 32438747504683)) (node (lf 1990887) (lf 891802890871013412) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 94568470102148) (lf 8855220876281263800364) (lf 94568470102148) (lf 94568470102148)) (node (lf 29140480991253) (lf 1099005865245966440) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389501035) (lf 103365502402602) (lf 8389501035) (lf 8389501035)) (lf 3424633)) (node (node (lf 1261025489527685128) (lf 666607518017028104) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 175930450772000) (lf 990895281242079240) (lf 175930450772000) (lf 175930450772000)) (node (lf 2056315) (lf 1098981675117740082) (lf 2056315) (lf 2056315)) (lf 119859854393396)) (node (node (lf 303139) (lf 990882084351082532) (lf 303139) (lf 303139)) (node (lf 1810643) (lf 891794094777991188) (lf 1810643) (lf 1810643)) (node (lf 1056881) (lf 127555966173288) (lf 1056881) (lf 1056881)) (lf 79171280076816))) (node (node (node (lf 11208302727) (lf 1080949680529866780) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131685) (lf 12819333228) (lf 26941055131685) (lf 26941055131685)) (node (lf 7852564549) (lf 909817291930681380) (lf 7852564549) (lf 7852564549)) (lf 3162443)) (node (node (lf 13892706439) (lf 94564443029548) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 738665108900970504) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040943791) (lf 1098976173398310960) (lf 16040943791) (lf 16040943791)) (lf 774708755769425936)) (node (node (lf 1279039888305635348) (lf 909832137216704520) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15503843527) (lf 945830695786921992) (lf 15503843527) (lf 15503843527)) (node (lf 70926889558125) (lf 12617973828) (lf 70926889558125) (lf 70926889558125)) (lf 119859854639194)) (node (node (lf 774711505958748292) (lf 1098969576328912934) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1794139) (lf 9003056024455457079316) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 120953527566404) (lf 3457297) (lf 3457297)) (lf 85765396856856))) (node (node (node (lf 79791760605869319544422404) (lf 8855220874082240544808) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 855780147877691534) (lf 909835989198389318) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040911047) (lf 9002812839971183280166) (lf 16040911047) (lf 16040911047)) (lf 3293533)) (node (node (lf 1204243) (lf 1080959575597154350) (lf 1204243) (lf 1204243)) (node (lf 67623924949035) (lf 8560036922513145774088) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852679251) (lf 134153036005424) (lf 7852679251) (lf 7852679251)) (lf 783715955829489692)) (node (node (lf 14832607389) (lf 105013292957716) (lf 14832607389) (lf 14832607389)) (node (lf 1053962173196812426) (lf 846770198366470164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9445872513900345000124) (lf 108864000065606) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 6198808649475800924176)) (node (node (lf 8486322024707362447522) (lf 1098983323848310826) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 68725987057755) (lf 801730896981262372) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490079) (lf 9002956974950468698186) (lf 3490079) (lf 3490079)) (lf 981879282806915096)))) (node (node (node (node (lf 1204359) (lf 6420223628153316507676) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 105015306387506) (lf 128104447402121) (lf 128104447402121)) (node (lf 12987084341976450695200) (lf 891813892295540772) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3244337)) (node (node (lf 13624500363) (lf 9298140890235679752232) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 990907373118521426) (lf 32439284441139) (lf 32439284441139)) (node (lf 131957033566376) (lf 1044928579018031146) (lf 131957033566376) (lf 131957033566376)) (lf 3342701)) (node (node (lf 10182836931263069331460) (lf 1080963973644025910) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916332482716) (lf 101164197117960) (lf 103916332482716) (lf 103916332482716)) (node (lf 138554908754148) (lf 120953527566384) (lf 138554908754148) (lf 138554908754148)) (lf 107213927219244)) (node (node (lf 2214830105) (lf 860285396368900132) (lf 2214830105) (lf 2214830105)) (node (lf 16107815056) (lf 909828289731313684) (lf 16107815056) (lf 16107815056)) (node (lf 2023615) (lf 134153036005444) (lf 2023615) (lf 2023615)) (lf 774698308798349328))) (node (node (node (lf 10000343173) (lf 85766739230748) (lf 10000343173) (lf 10000343173)) (node (lf 96218878664843) (lf 127555697705055) (lf 96218878664843) (lf 96218878664843)) (node (lf 1925315) (lf 1044925280483311652) (lf 1925315) (lf 1925315)) (lf 3522881)) (node (node (lf 1140973575) (lf 837764092583641132) (lf 1140973575) (lf 1140973575)) (node (lf 1387172460461703204) (lf 6051198663690790535176) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8389500973) (lf 990885382684442666) (lf 8389500973) (lf 8389500973)) (lf 3187075)) (node (node (lf 6107389979) (lf 860280996443275272) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 909801896486141960) (lf 614467) (lf 614467)) (node (lf 16980599027) (lf 97863783186482) (lf 16980599027) (lf 16980599027)) (lf 107214598307894)) (node (node (lf 1351843) (lf 90167202013220) (lf 1351843) (lf 1351843)) (node (lf 2007261) (lf 81371108769812) (lf 2007261) (lf 2007261)) (node (lf 3162371) (lf 108858899480644) (lf 3162371) (lf 3162371)) (lf 1080943082922901520))) (node (node (node (lf 11208417415) (lf 6715389554328785485864) (lf 11208417415) (lf 11208417415)) (node (lf 11611234469) (lf 108864469516356) (lf 11611234469) (lf 11611234469)) (node (lf 15638241445) (lf 8560280132286187012132) (lf 15638241445) (lf 15638241445)) (lf 3490127)) (node (node (lf 26939175854089) (lf 927836087681400876) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010591510958326464662) (lf 738665110243147784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855513644349823500462) (lf 111063023042608) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 95668450738200)) (node (node (lf 1279072873654468628) (lf 990896930509520904) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 40136939708425) (lf 1098953083654602760) (lf 40136939708425) (lf 40136939708425)) (node (lf 14020102025499227619420) (lf 12617973868) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 138551552344160)) (node (node (lf 1026915284114751620) (lf 105015978311722) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 138003542139083) (lf 846768000416923684) (lf 138003542139083) (lf 138003542139083)) (node (lf 3277077) (lf 134148204101700) (lf 3277077) (lf 3277077)) (lf 783718697226534936))) (node (node (node (lf 79174032212100) (lf 92363808997416) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719405) (lf 990900776048754758) (lf 3288719405) (lf 3288719405)) (node (lf 15503777959) (lf 103365233639462) (lf 15503777959) (lf 15503777959)) (lf 3408225)) (node (node (lf 10134659219) (lf 927837187193028654) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 7305676339897124077576) (lf 103916399648923) (lf 103916399648923)) (node (lf 16846332147) (lf 120952453627952) (lf 16846332147) (lf 16846332147)) (lf 107212853674012)) (node (node (lf 270351) (lf 105015709696020) (lf 270351) (lf 270351)) (node (lf 7315628101) (lf 101165002260500) (lf 7315628101) (lf 7315628101)) (node (lf 1056891) (lf 1044946176573243466) (lf 1056891) (lf 1056891)) (lf 9297861653864642740240)) (node (node (lf 1384489) (lf 12819333168) (lf 1384489) (lf 1384489)) (node (lf 68725718605853) (lf 891802890870849572) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227941) (lf 1098989367538319434) (lf 3227941) (lf 3227941)) (lf 1135001672419213336))))))
set_option maxRecDepth 524288 in
private def p25104 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107220dc41508353c1e0d88eea8173086405c4ee386563b8a767c2171d9d3b2e2cc8eca9d9307047644ed183863b42761c32b1d853a960df8ea49d4f06fc7534e7b8b7239ea757c4a91d5d3a3e1a28e8e9d230d147484e81868a3a0272bc0591cad021e0df80869d170d147454e69867a39a2304c32f0c11389e2078e269c7f117c71f4279865e09e20eec1bf03b9075e0df81d68497070c125424f8386093a126c1c304990dce1a2837286e30d141b84e21838a3882170c32d05c10b9619682e485cf0cb4173431586560c52187c32b061d0c36195830c83f707040fd41f7838207da0fec1c103f909460e182509c3b025c70e42ad838a0ab2158c1c5056107d60e081f485bf0cb416f42e3865a0b8a15ac1c505690abe0e282ae8567071415942538386094a1adc34306b50dd61a2837486ef0d141bb4e1b868a386a75dc1c31d7539be0e28e6e9c9b0cb472645c583821712782c1351e071a042f3c6b90bcd3c0601c83489dff04742f183489dfb10dc28f46278d72189a77dc05b03393be626984f29def07d40fb80130856077277ac517069219243574ef381f23b52778c5e10d5d3bbe0a781d884eb168c13a819c9ddb0354068802c86930cec1a44eeb882a16e420e4e15829a3852774c32f019a182205cc1bf08ea02e400981fa9dcf068c09d815a8be719042f94ee5836239fa771c545061d108620a84209dc311d424d4edf899e13342234edd8d021ade35c86b69db739fc3854ed988ea125a76bc5910b2e15ca76ac33b0072046c2f183489da716ec2ba4e7f882a16e473f4ed1868a12cc223431186560c42767c0411d9b015c03e46178c66185a765c5930af13b2602b81fa9d8f11f423c85a29d8b08f418742a1837a0a82761c545062139ce2dd8e728d2f1a5c2e8c67b0ba13b061a1847306b53afe0e0847503ed0c4e19583129d7b0cac2a283129d7712cc04f82509d73169c28a855e84fb0cbc13e41df837e11840ef4eb784f2136e26d84d7088d3ad61b1844d06913ace02381249d6316a42af4eaf8376023411d4ead837e098c75246498cf61922755c4610a3d3aa62ef811a8bc319ec2f04ea7808a075a752c04503bd178e32586330bc51546216842f0aa1388e23f8e229d4716b419a441f882a16d420f400381560294001805b00593a8630885fa9d3f117c6204e9d811a08e2310c6bf0c413a6e25e84b911d53a660df804703b93a5e74b845908aa377a74bcc4108a2310a74ac5cf0c8902e622f80b8855300b471482a905c53a4e02280b89d2302541b94e8f828e050c1b94e8d9c5600b40a0819c8c331b3430c4159882a107c0ac85ed8cfe14fe36285ec83b7150429f8446817306fc0ed40b5816a005405c41f9838207e2745c09506e9388e0e08e229d1312bc1ba8371004e151c2234e87830a039a742c543081e15e2741c13d07b13a0604a83769cff39ec20f8e7d8c7a1a1634386849cf706c419c4e79808601ac0164e778a7a04fc17c4e7586561534739c4cd0b4539c6195854f0b4539be285810f056139b615d80f9023939ae22781cc9cd311b402883529ccf072c03a85fd0b9f1b042e74e6581e60202731c0f3016139862a285a29cbf16ec2b94e5d8422072a72dc0070c85396610782570395395e218842b06b539562ac85189ca702bc0b1816b0339394671986988d371acc34d4e4f82de03c405745c78b8e1ab428c4e4d8a5a04cc1714e4989c20e6a71dc0f300fd38de07d811c9c17116415e81ce8c9f04742efc6010d46177a309c5e90d0e1aea304c4d304f9181e0948523059a14cc31286cd0d6907662a183ec810f117c0ec4085810e004c042457b868a15ea2e2c475043a0b5402f81fa8afb01ac092457b8966027c1ba40df9abe0854643406b820203fc0ce400181be000401a8d0280d33924303400181be030403580690186037405d80011c6d09ee197827a84ef13741c9400382c605ac052819d01fe000a004c57b0b1e15f2001c1c1016200b40b1816b1c15000613b803500622e0c0df8035005e393412a825f1406326c00186130b8a18243278001001231bc71d8cf902c605ac052834300c6067407f802c9c9b00d401780b9016605d404a8e3599fe183e1be8cfa8b97172c30746578c1a194633d865084ef00d401882770cae2e0a13bc03504be38d40f082768caf00d401780b9016605d404a8e2f08be38c4326c37d1ba9170635f8656800f17043264001800e000423581e49c971934724c6bf0d25184635f86108007001c00184a7047138ee01a8e3b04c633aa723c37d19fd32f625384a51979199e2e38666801300240008e4588d20d4234ac5c50d2938d601a8e35037e00bc6808c6f04320772721c5c50c9d38de01a803317f909de50182771c6e21c2720c45f1bb538fe22e8c429c7b0cbc13b4e3b805e02e271cc6090d82184a71bcd010446336a71ac45f1a0138ce35f86069c63117c6e346158d661852717c1bf03bd38b634185d78d4e175a715c12d026200b2714c12f025600b2713c5431c4b051c1f64e2380c607ea710c1030561387e03c807b005938760e0826f0495386e0a1814706ed38660e08023087207f270bc2cf05d9072e0db81ca854f070421b82a703f938562ca858f04860c4a709cbfb0572333a708cc1b1a520ae46b04e0f8b2a383602d8e0b80be0672704c28905321eba703c1b10669) (q (ReplayFast.packedGroup 6 0x181a803c32b065a4016087850b0569400e34d84c0a0030cac1978ff29fff05cc18f4ffd82ee15ca7fdc28711ed3fe628082ae9fef12cc1294ff5865a0bb27f9c09304953fc61b08469009e0d4a7f7c4fb01fa0ea24e2c32d05da27127f6c1cf0a2e3fae35086009fd30cac19682af055a10bc00b81dc9fcf01047f2c46103b93f8e196832f00ae07d27f0c5b7035a0a647954fdf8386070413c43b5876a0f527b3c5091ecd08fe0168eed047d3f7601b81c89fb7146c28e84da9fb309ec13e824103da111a7ebcedd0a693dae0648f6a9fab16442ce84f29fa705442a783ec9f3b16ac7ce4fd1827614ec17c4fcf86323af2707c5931c1e09f27e6c40502b93f2e6198b3b041a33d2685cd0b06be3402739ce730ac51a0e3418fcb184a08346724fcb842608445fc4683960a2ca41078ada89d31a0434186b70d4a14cc2c484e89f9304240164fc788423f0c31486889f8b0ee41ea4e798126070c73c4fbf812602da74dcfbf1d36239a7e1c1291f83148c1664fbf9d3612fc4984fbd890622827ddc13307a93c0e0948f0282130434084819c909f100420183f5109d1f6e20084030fb53ee61c983969e0716c40d58f029f6f004c00e80b69f6b06a47514fb3865605140ce4fb1828a0c4a7bec06f1ef93dee1538f7a9eef3e7c708433785f63ddc19b4f21846e14f409f8f2105f63dde31686369d870c6c7bb4e878c560bea24fc1451d85127624e842b093d06860d085d90be23a1a7d7c0d503e609f27d1cfa302960ab27d6c04d03cd3e5e26e8f969f5701bc09b4fa39cde3e8c1574fa9896209427d3c115033e056a7adc1a51eb53e9629c85609f4714241f64fa1807e01fa7cfc10305593e7620e8e730abd3e6e776827c9f330d1c1a283ea9f2f036413e4f95803e04927c9c14b033917ce09d853b0be605727c8c043015d08fe11f827a9f1f1a542144f8d8c460afa75ac0d91d693e2e03381e1090208c27b4c32b1ed1175601f8e5500590e0e2ea83829f130cdc7c3c15d1f0b17c431e4f4b9e960d227c1c5991e713e0622f849a9eff029c74641438282050c0164f7d825204da7bdc2d905613de6337865c9eef051475e4f758b22165c2bc4e078b72381a7b9c2191dc13dc611b8c989edf14942d14f6d86d23dae26483829ed315241888f678a0a168a7b2c0471c5d3d8e34a85fc9ec3016403f4f5f8962094a2eac5d501cd3d762eb863b06713bae2eb86831dd53d6e20285ab08393d6611e858f0b260c4c0ca8f389eaf04ec29d82fa9deb3bd4210491b92363d4c48d8f55836216e42104f538b723bd27a8c6a30c6d1b1e363868508353d3e0d7806f1e07108478181369e2f100c78b44d79c7a09f426b82509e9b057429f867f1dd53d2e302864a87b314f41b483d89e930cd478581369e8f38a41724f4581920e127a1c54f07e13d0605480a300593cde79b83d49e7f0a1c0608f2a9e7b010c0584f2b866e3cac0734f3b819a3ce611e827a9e6f39bc18a46c98d5213aa2f9c5610be61b2278cc1a508063c6279ac05703f13a1e743815c9e6711d40fc43ef828e0fba798c1510a9e0fba797c1a31e5939fe0d284031cfd3cb62db83369e57176431e4f2983623c9e2dc83370c7a1a142104f25875a389a791c0cd04f53c862dc83369e3f01040ee4f1d819a3ada73ece7d08393c6e2bf841c9e3316e478bc41d0d1218fc19a4f1588ba126a789c6a509d93c4604a80b69e1f05742f6c5ed08391aa631f86a89e1b010472c4f0b8bd218f2784ce5501013bd6344863f1c0d175632d85d49d8b033411e8eb789a609ea75ac4dd04f53a76239849a9d13098c7534e838cce191a739c6a30cfd39b61058c049cd719242fb46178c2e17e2732c0471cb3117c0ee4e5580a601540ce468f83161a3a2edc0e709d6176c354407d803a01f2729c4571de9393e5fe8457181139160688e3c9c17134c13c46d3821e142c15940038086000a13ac32f04e91b460218e5285530cb415446cf865e3ada0acc1a502b11b362288e548d9700d475a46c58a8239ca361c32f1d891b062548e9c8d7f105c74146b9867a3912359c0371c151ab60db8e6a8d4f00f47274687868a3a2233dc0391cd919c601e8e648c83113c72c41c9836e072211dc1bb047508e60dd823886db0cfc1b6434d867a0d321a9c33d06a5079e0dc81e683cb06e40f241cd836e07320e7c1b7039d0a8e0de82a287530d041d4434f867a0d3a1a8c33d06a10d5619e8354874b0d041d243a786820e9a1ecc41707b10e0e20c83828beb19042fa463f8c8218fa314c6410c51176e32085da83171a1c0c545f18d0e17c232fc6870cbd18ce34386708bb31a1c2ec45e98d0e17a2302c6330c09174e31985d2802319ec00846778cf619da334c67b0cd11a9635386a48c471ae431146558d721952351c6c50d8519be362866e8c5b1b14316468d8d9a1a322e4c6cd0b9119b6366866c8cb71b3432d462b8d9a18aa312c6cd0c491a8635186ac8ceb1acc33a46598d66196230fc6b30c3d132e36084ca8d171afc34545bf8d7e16fa330c6bf0cc11636369858c8d231b3c2c6468f8da21632346c6cb0b19132e35084ca88531a34214468b8d1610a22fcc691085117de3478428831717dc0c545f58bf2062a2e4c5f5031500462e480108b87170c00845bf8b7e00421edc41707b50e1620c838487570d041d5441d882a) (ReplayFast.packedGroup 6 0x1ab44f085fb0d16129c5374963870e0e6a4afc0750d2e12324abc27f1e41254e349848c927311a4246461380ae3e820fbc9c5091e07da2fcc03506923a5403a448f865a0cbc75f81ff043a087c10c9019134227f451689471462116c01d835f1c92095412b894513b907de4e2901903ee123c309893912ae07fc10a8a2d128e28c44a98469009e409c34985f88c2f12a430b8eae92af0704196832f1ded254e1ae836312a5253e0098e2e8bf3290451884690bf124e649c8a3c928b0cac196832f049a405412546138c2629ac2298ab292730704196832f042a3bda309c44b089a29ba247c2171fc507de0fb848f089e11344d2448f94d6116c4dc41f783ee2712214c28710b50ef60798fa08707184c09a4353887a147a175c32d05d507de1de81f7206610a41a989b9057228921a9d03320320e0c4d489bd133e13e41a94383a0664064196832f057200ec5108a2706ba0e0c0fa81ff128a072c12e89fa8853269415c8a1e83ef40640fb8a5f14d62694537846912be253c1b08211006640740e641f7877a40644b184f9091e07dc4d48a85085208448144429a0322a141bd842912ae129c81789e483ef40c424784f903ee0d4e4b6893908d206f419d837b135a40bc4cd84a706a617da4b6cfe3043626820fbc4f906560cb41978a0b03fe08440fa81f71fc610a400e8435094e094c49f4963877a40644b68a8113722acc512803b153607fc0e686030c920d241af837f06f629544b18aa9152600f4079809502ee02c24b6c33b203225b44d48a21150a06dc01d9007153629ec0ff84f7039a17ec30186010c921a843658519206a12dc345496d86ba2a2454d81ff12da26f44edc03b13b525b654d81ff200e0d74234833b06560cb41978a0b136213dc80f81fd086a10dc15a80250206094c4b6899b007206ec2538e6b0691407e1ae833b06560cb41978049003a007c02b82b5127210f436582530c86266c0dd902495370cac196832f03ea07dc00f9020941700ec1ae89db9e9607321dec3bd14162a6c4ed501d8bfa1a5424684e514052a2680c832d065e287c510899f144e00ec1c181f503fe251435649dba0320cac196832f151229cc819899f144e00ec80f8435070607d40ff89450396095412d901c928b07fc23485fd0d2a123427289fa8707407c21a803b06560cbc00e805704a625144ed82110706096c0e5501f80760cac196832f03ee07f40ff801d00ae25141c181cb04aa096c80f503386560cb4197902d855e0ab421b8fff803e07f2544c32b065a2a22539c32b065a29ca54dc32b065a2a6c539ca731ff2287a54dd01906560cb41ae8a8994423fe45444a0b86560cb455b8ff914490ef61de8a6b091f123c505896294ef024c1294a0ba0322a041af804f137200ec559832d065e2844106825d039617ec30180070ba201d406e837f06f62aa45498095205e282c0fe8013016602c40bb8264941710d42328e8b07020d42247c5a10b2a13cc1eec0f307410ef624783bd07ba253c4afcfe3043628b21eec3dd12ce3f8c10d8a4087bb0dec4ab902f07ba129c49f8fe3043627721eec37b12ae10a427d83dc92af00ec81a901912ae29dc8198fe306ba07fc81643dd865a0cbc50581ff03ea07dc7f1801d086a256c1bb83dd06fe257a505d02f007640645058953127e0d747ff4a0b807640d480c832d065e015c0fe84351536072c2fe8695206e1394505837f2016283a81bc48d06ba2a241dc8a7a8bf328c44fe835d205510a61bd803b067640d40de832b085217e47218605206e07fc0e5825504b640cc75d89dd043624fa81bd019065a0cbc0fa81f71fc6012400e843512a6255c1ba835d07021ae281ad019065a0cbc232846903fa015c4a950338b360cac2d0832d065e095454d8435096a07f400e824a95370cac197825504ba096c12689d8877b123c80c89a5127226a44e089bd06ba3f8c23481ff133a13942468693077a0dec4d643bd867606f4817899b094e0ef4345448f837a4064195832d065e123c0ff821103ea07dc4d289a9138226f4024801d086a119419d836304a6266c253837b135a0dd41c086b91c860ef4214448fa0322a6c2478a5f13522a14814d02906f629da814c3630076406481789e51fff096c724cf4b0395123e24789a5137a0dec4d68469067a06f4817899b094e0d4c2fb83bd89f626c41bf83bd13690d4e2348361009e19441a94383806a0dec1c1448f88d20d8402790190b42066c019848f14de3ffc81486030bfa27842e88695205e01d4246839301ba39227ffc32b0d5a072c15b825513023ffc524448f806611a41b0804f067a1b2c321864b0c8a001c2e986050d2a1ae403b80750396123424781a7018616bc25e84c50526176a1c1c46906c2013c2fd86030bfa001c2e886950d7201dc03a848d034e030c27284e3070540c619682ed148140be195832f1fed40b60e585fd14121a54815c4e509192a6e195832f14e62a244e08abb00760d8c81489f706f62a6c7fbc0951fed40a6234804f04b6072c2fd9027800e0d4a812c469067a001c34586b90952129c1c08375152d408e21a8374a04310dc15a501f8496276a80ec24d13b5406e3348602802300443015019865a0cbc80bc47f00c607f280ac435003a07f2809c07f20230074058500f84ca02da806c3870af50d36234834ca0170f7474050098b4e))) (q (q (ReplayFast.packedGroup 6 0xae415b8bd69b7b36fc6e085591b793c361128f0ca06f065c81acf67056540ce067819c9f7707041a1847f03b5369e1dc8fba8ecb068c0d681a90ec936566ca837f06f6369a6cacd9906fa3652818c4d5088d40a61488f2ea04f02741f08376a04b024c12850218b2616642b9501f827a06940ae501d8d1218fc73d42a189f20a8280cc35d1e0140560b9809304c23e42809c50113ed401e280851e8c9f00dc32781cc9ffb04544414feb88c208540ee4ea1836e1acc75086c09f9f08f47e74eaf8ca2180a2efcea11d5d046e2ef811a9fd300f40498e629fc70eac1fe81169dab00e41a486430c4203e41508fc31da93eb67f581cc823700dc08d4f899c6617327abc17302493c86049824e9e3f174c3294f1385620c52778c1351e160cd2245cf8f0915263e134898e9d2b040c0924e6b88d6013410581e49cbb113c72e4e61889e072a71dc25506512b6608182b29587088478f499588b626521a8c05108da0d4255dc1ab0b62107455bcedd0a652ace0aa8a849553098c53d4aa182ee15d254dc5c70c8d2a2628082b2950b154c20940c7877e15d2062c0c5018e16fa540c6b70a6529ee2308ea494e70bf418f41df9de21462023c04703bd29ae535833894df16dc1994a6b9e2618ea532c0dd073d14e60d885b90a720fdc7518a5f9ea2157a524c26903c9291615e81cc931712344c58074947b153c0a88312947710042978edd083928e60e081bf045528c62dd8e60945b084c81542a7859e0a9c1584a2780a20792511ca2305720aec55f4a2395860af456c4a218a860fa250fc4b306ed286e0a383f0942f11a41b0804f06a1280e3128635066927ee2358fac93ef0b3c15846ab836e19ac33086050d561acc25f851893cb027404f8312934314b47dd49958076073a121c243029a0c324c7c1e50536187c305497f804a02da4bdc2010395145e28b832d05da28aa28bc9ed0d3a19047fa898f12f6116c01d89e5143629040fb897f0a2e29124c7c98f134226524c7c9f71342263a4fbc9e513ee289c1bf83bf1445279622d803b13ca07da4fbc0f9007617ec30186610bc204741dc83bf147228ec4d8c3fd133526962d983350bdf256c297451789f203e419d81b90bf6180c30086210bc21a8433d8519096e1a2c23585ef0a2d25ee4d8897b057a28a24cac9a5132a0adc51349a5931e0adc4d2498f931e0dfc4ca49ed865a0bb451649c1804a02ca4dec45909f2073415086210bf526e60d18f888a2f13e415082a30a32145c1648f570aae14cc35b862e936b098480045ef89f203e42fd86030c0218842f086a105420a8c33d811b0a32145c16482f5033e101c2d3815d0a661adc2f749b185720adc4cc49ad81e6261a4cdc0fd133526961bf8a2293430cac0bb85710645266e27d83aa93170a2c0f249678b6614bc19c895b8c7e1af234ecff513411906320895b12ce401c4d889a506560cb419782ad055e03dc012843709ea10f4217850104a627044cd89a313160c8c19081770d3a26d42ac89bc931726c44d2859b065616542a9869d13033ff418f469d84aa26f42538981067607dc0dc869d0bee130423584e1092a26e24c0c66907560f5c1bd8e811359259e195832d055a0abc217843d065e009412984f51fd2259c4ad89811d5a29224c0cead067607dc0dc8a2b13be088411184a712962954365846b1cd5259e5378967148125ce12f900092cf0cec0fb832b065a0abc7f4843d03fe088411189c512ce2acc50989f3009a1b2c23582690c8625b671981e492b7256c22b845114dd256e195832d13ee114c7fc8aba8c830a74320845b08b229ca320c9ed130219044ad803b200e3fd44b68973057a073430185e11316055471b8a3893c30074059498b86560cb44bb82ac930f00f48094977802e0094058497386560cb4510496d93c207da4adc32b065a0abc803898b1406266427b8977087a27144b9803b03ee06e4100826904ae072c2fd86110cc21b044c38e8107ae0e924a3c32b064202ac1914641930227b432089fb01ba401c4ad8a171fea00ec0e381f703c228f451c8947143e01342fc8a4506be1174518847312d9285e4ad803b200e0cac1968a171472287c510cff91489285e01d90071406285c5508ab7143f0af450581cc942f089c1754a0386560cb47fc49fb83ee08040ff832d05d227f24c0c9ed200e0a740fb8a65130200dc4fd89f7141607341008a02941713dc07d85fb0cc20ea24fdc2bd14e527de14e8a7293db0cac1968f9e93cb07344f0c20113f92716195832f14ed25b6114849a8c830cac1968f9f0c810ef602c83bc8c8319044adc32d05da25fa49fc01f0d5b00f471d464192da00ec19d81f7040a401c32086ad0bf6180c324893f0d960d241ae89c512b629ec4eec03d01e63d824e2c661135303ec4cfc4f7075124fe01d81f7040a1ab430186490bc2267c49f832b065a0cbc0498253087a0aba49fc33b200e0cac19689ed13ee03ec280811d0d960ad40aa893f002e0094731499f807607dc10286ad03ee11ac195832d055e13d4280899e8c8325b401d81f708d60cac196832f057a0ab4157802509ea10f4280825313ee267c3208a16933f0cec0fb81b90bf61a2c2538aba92db0a74195832d12da3e7c53982bd130125b68038a65068207dc235820503720cac196832f055a3e7c1578025130213d421e803704a6) (ReplayFast.packedGroup 6 0x14ca842cadb0452236c45c835f09ba07ac7608c1ea107420c0798c78a1071374079839c9407280c7e1508189be0e241bd8c20a0ff13740f481eb1d82233482ec35f183d22e614488b8984b309c2728c24992b06a482e4c5380622b7a0bec6b50d7a189431f82cd02fa0cd255bc30304a12a061b08c4c905f16c455b41d583aa3cd2245c335150218e213ac1a91de907564178c53192a117c23080df09163a9c0ea842d085635ac13a84df07120dec6bf4275885e03cc13a904aa06f0a5c3ee448b88be118481b8f130916363a83ac7ed1b1b06a46c6482f81be3a9c0ea821520ea20bc1448e450fd941ee0d88ab69b5b069455b482fa0ea037c2308c531d4e08540ea907b09ce0a240d483350c7a17c44174d8d9dea22d2417c431085a10ac2cc85931c8a137c0678dad0ae60fcc0bb8d8d105d41f60498e3ca0f740dc1448e4511593c167828420a0f31fbc0d48ef5118d41d683a907785321da283ac29903523bd43cd507385120a5c42d507186ba35e2837c5230a5d41b60c181569c8306c477a4c95992a314a6c6c11502c132562728f3498a7117c06f8c531b1a3cd472b845f1d4e08845ae8215192a07542308e41086210b421585990b26391426f80cf1b5a15cc0bb838d016e37bc049835f199609a4459503785321e5a245c5990b26145481b848aa0bb3bd443250378ae6104405a4dbf86c20d8c6df4c5398a63cd63fd81a91e693d4e7a98f069e6b239c77ac5b91de91a5e34b807498a7037c6298e5701e6118421780451d12412c79a848304ea3e3e14488b284eb16642c982749e6b16642c98289117209d60f4827104ea15cc0bb831f18fe02da789c2990f3d31fe01280911e2509d613885990b2616741908329028a05bc63f82749caf31e426e839c98a7037c75381d5042a314c72282891172120c4594dad86420ca40508dac9c8b10c4216860b019a409404980b71b5b05bc7d98e2905d9314e2308c530aa60ca40bb8dad05321e5c28a879e9b5b11842168ddf1c0a0de48308dfe98ff419418a4c7985120a643ca4c538b32164c24585730a2705dc05a448b85321e8206fc0df0916144c6298c1a956f2adc2104c5388be3572289c51308ba118461f842d20c20dec62a49e58a4614ca30ac615187a0df461c461586f60dfc62945138c2a144a4a9c4dd072d22a614c82970f01185622f8ea703aa22a412c8615196922a62cc85930aea117c6dc88a911de155c2ac87fb11ce3ed40d48e7c91533a9c10a81d505120a6425c87a11176182c30ac42d0c2a4092392c1450621122e06f848a8c17033471e448b9b6e117c61940df81be1c9424580df0c1616642c9857511520964272842d1952024c127827120960a3c25f80f30f9d22a612c84e5195240dc63c82091151182e305872588c2306a390c287116d182e27285930b3215d447788ed09ca232428a8d608917357c06fc481085a3cd406f848b04b21c843058bec8e43037c79a848b042a075430a8259085a1c84722837b204a32c2390d025195d122e2458513885a30ac1bd9061185d122e27287210e4a07fc21684490b32164c2308215044215d446488ef096e122c4a989e50892139439287210b32164c2ba88ef096e122c72289528917367c63f85130a2a11ac2454953896e0dec6408b331b5a11ac1b185131f1e28b206fc0df08c230ca305c093049e09c4831822c81bf182c79a848108c6075430a822103fe10b42248d9d01be2cec8128e5708d632dc134895320b9182e3058f34a0d7024c059460b8c1630ca834c289105d419e00e807e8c2b10bc21685990c2a024c12780b7016609cc0a280f520cd3916216842b07123aec26f8e4506e9419e1888fb305a2419608382b08c2b0c4c7d8814d016d182e0ea822103fe367406f8b3b085a182c65b8093049e02cc13380dd1f11182e134905d1f12182c06e86150d8202cc04a8daa9e6b3a9c83284e520ce0824109842d08562f7c56e8f3509ba30ac1bd8e8b185d419e216886704b230ac5f6837b204a279461750659d4e30ca4a9cf891c660a4c4a94f89806a0d8c0268e6b1f1201d2831c0f3007a02ca4f2c599071227941ba48a9897e22a2830c3891d15395e1b1835d1cae2cea82fc05906b50a8e27c80f90545417673590391676014472bcda5071a395a81bc42d085640da150c0f90541262e02686430c96191471985d30d2a262a81bc27103f2007412746178136093a001c1c100050cfe19f8616847f3f7c11f4fd989b63f62795c1ad1e550aa622182a8937b0ae44de4a2d889628b27bdc05f1ef53f360d28fcc9efb069c7be4f3f835a3cfa80fc10b206d0fe61fc901ea033113480c4a31865628c2707c0d51c1d3db60648f6c87b304fc1ec4ef7837e3bda82dc5b10c0d416610f904ea07f04bc81f4da78a5a369a72ec0331cb927ee10589fa876b14941da46cb86761b2a360c1bb0d811ace0db86b28e0309fc1428700a0af0c8482ac329028a0c52829c01900363b7a828c4a70471413e22e8ee0a09b11bc23885a29eb710347ad42cb8a460b2a825c22908be08c2824c093011e09ea7adc3ad1c4939ce2da84b91ce63d6a823c59d0b32143476f5045887210c424a504388ee0d6a820c05d033940fe0f782e4a07b06cc065819ca0770884042503988d607925c9cb9305720adc5e44b9397260af46a24b95a072354c15e8b94a073)) (q (ReplayFast.packedGroup 6 0x16e40d88160870b037c1b3815b070a134c13f880c86cf056c1c280df09a2134c2cc85930ffe1fb43fa851d0ff215cc1f9840b08221fdc3e98f6d06d2069432e865b0cde19f478d86be82b7056c13f80df06ce134426985990b2614742b983f3081610440d4827511fe240441c8369027a05742f5853f0cda18dc35f857f0669056e06f836709a2134c2cc85931b1a14742b983f3081610447b581a904ea238c4198f6d027a1974463853f022a056a7b5c27511bd239604b824e86cf0e1406f84d109a60d9c13f80df09a623821b3c3671175238613a890687b30f647bc8f6c86cf1664261859d11e223ac47085b10356108433e865b1eda3d147b588e506960d9c1d6907187e2064c1ea46c78d6e1a8c85a4385870a037c26986c720e2432e13f8806a0e30e1413f86c701be0e1426990708d8f0e1406f84d304ea1b1c13f89048d8f0e1413f85a704ea037c1c284d3035212fc19a86390c6e1adc35190b511e9158e20085ab10161b1c2b150b58a2a42d2863c28d04fe1f7a838c80b080216ac20d867f0d46158c4004e7d851a09fc4384385870a422473e88e89f1b39f44324af7841e080457b4d8f87f610044714385a19a037c26990cb218e124c2d384d109863e341c2859d207e410c6d38d6f20e2363a7c6c0df09a2431c866849305da169c2ce813321a2071c10a82e7053a42240d48275066a231c7c68638a1a310ac2318da7219f421c82f822c870b42240d4833504ea18e431e88b511be233c35b865f019204a44f2838506c24242866c5150aa642cc13a87eea1971fcc73e88d6a193167484381fd00be0f52863c0df09a6431c13a8865050a22d2863c7dd050a1fb27cec5a7080206ac7ce858514752f961098207041a2f92862c05700fd430e13f87aaa18309fc3b54e7d8b7206a42008e7d1f6942fe1f98f5287df103c1f750bd850e22d285dc65f06fa3daa1c1c3830a5d42e617e824ca16f13441cc45638b6212fc28a84010ac51e562d88420885310a485b828d050a1e5285bc4290f0209fc3c14429852a0a3c2144c6582660b9a26bc3b707e1034606884d6982b019c1164b958b62229a5b6cb9516da30546324f1f822a0562576c04f1fe23c7c03a43f987f22bb285ac55d0b0a14ba60ac2bb057a3052859c8c70a2a23aa19fc33f144d42c62028f52968b30fc1068b448b9f04a416545c38b9e170a839c5b11f8f06ac7e34c118b6a10825b6cb9516d92e4e5c98c1098f308b40f482ed046522de2418e568e431eb463c87208bdb17b483e9073050a22da857c36306c230da0afc11502bd42b63f682890ff541d6148827f1011037e4a980de9bdf013c34b893881bf037c0798dee81bf10b421584df0866037c83a825704ba23f42168f211606330c1af838d199142ae183819c9e9316b47a450a98b723d2283acf3512a641d2853c37b164542961af8d76a0eb0a2483a50a3851222d2850c46d06a91b0613486c0a13f1a4c7198a269bdf0e6c26e87ad09ba37bc390c7210f39427609982e49caf16bc3034def8522395a4b6c96d0bf5376e00f807e994b0adc6524b5d96ba376c1af8deea0070c6c2bc4e2da00617fa071c1af084238b40714a2788da289a722c1772041288e0858e4490cf068c75145eda0fa41cc43343f9838e288c56882b7163505862f683f882bf057c0bd8160a13700dc0e54fd79fae1082454c18302b51e3e3c788a910ce0a543ce40d586b6035471e5099a0ba018c26e904281bf037c4a9907f852241fa84bc3b707a9425612c8beaa127052470f50918b663d223d6c2910f59423e02f81fa98f731ec594820915e131ee109820718f53d260d48f489823313c5b482bb182138fe1488e3e8ca30244328508d812a02ca841c05507a91e3e148878e91fb0a4447e507d852241f25f9c29117e541fe7208e3891fb09fc47e4c5782a20c5230ac61518ae31041bc8c60a0fb0a3413f8876a0bb018c0fc4e9f95a608245744bf3851a224a540ce9f150209645f9836117e140de05980d181a241f2034c46b1cd601a42464e9f95d6096456a4aed94462bb2501c5b30352280a722c2ff056538fe14787be9c7309fc4814c9584fe23da40ac91904ea2052631c1ab18c51eb6147827f0f59318e29181290b62318a3c7c28f051a1e3a631c4210d02179c31386b7059604d415d852e984b169c28a852e83ab148c094868e82fb16c40d5842081bf3cd40ea80df184a05f481b82971929317e60e905d15b519460b380ae8a23004c84241e59c72079219fc60d0ca239a206fcc5f01be075472b842d089210ac24e8227043a318c722895309be22e41c4838d0c2a41fc74f8e3f18722f840dc846d1e4205dc5f7831f04d20bcc4568511067d3a7e1af837b15c5391614489531165318e10e822703fe0374216844908563a7c5758be7009a17e41af8c4d071a3b0426f80131c89317e06f81d5210610ac63184e515d20bc411690871896317c845c35f187d422672087f898bf13942318c5f187d421e1c6806306b5317e27284b906fe23742b88c5ea10b02440b380b698c7318c84284dd071a2a047c75085845a10b421584df03d20bb2631cc6315d6084c430836318812a066318a8115d5419e00a9066a1030a243f6507f986e0dec62244e795da0d7c627417d984e420c2738c1d04522b6c842817d085a10ac840417d83c2120483f852302fa) (ReplayFast.packedGroup 6 0x41ea3dcc7b90f453fee1ac80649d430a647fd47b985121ee2071c5b100de3d3c0c380e28f9f1ec414487ce9c1309a475047c78f8e0a6470447c7a0e21f1a403c287100d38261438902921341d47048287121141d670487cc8ee71dcc14c82890ed51dce3b98287101141c614487aaa0db148c245505391f60a1c3de501180264042819c97705653de62cc85931ef13f262cc859d20e124e61ae89389f8f05348494fa59abe13946ae4f878b6e0cd21d7c0f3075d3dae09982ec9ccf16cc19a4e198512241a60bcb6f0576305a6acc50105612e5e15c8b96891716cc24540cb81960192516c4691459312e0278b038066399a48fc05f15012406501891e91ff385c11648f988ba312a425c0cb025e0192406ce4111fd0086010801d002607bc7148064875f03d44258d5909b20ebc0af80ab101a168470c83cd206604e4720890111f22c0c7c285b3022a38e270cc9a105da4324114484b871a35621d7c15f014602a440681d31896356406781bf01ea0e344258231075e04c40998a80875f16741d74d59901a0e5a581cb0310350ebe1ea83af068e22ca581c289100d0aa681f82a8901b057c277880c926735646af837b1aad203605180a9015603d4077880d160608b411981c11266070416a89a1068e3e1a581c4cd099e13440df81d310963dac11889339c3238ac7c3484b837e0bb410a81331605203626784d10b42130c2ce834b20860f441e48063219e007c0ce823103a63ab47d281250272203480383c707e639047e381a9109633242d989329097215442588391d463ae47a24fc7903a1f642d98cc89f4b0bb410a82e69f0f16741d78fc51dbe074c23148ff91fe249a7c2cf8510a124ce2d689329f0b0a2441c4eef8a3a408271cc1a3199736347c281569993068c7c38d8c960716842ce806507aa0d1c7e44a818b4216642c98562920b12ac1ba4901925e0a2448248ff851223ea47cc919051223d2470c5011d5520362cc859310173b4c1df857890030244047819c8fef01741ad465d812219723faca8104ae09746658cc906c22c0a3eac09b0339158e76381fc8747097465b436782c602da0afc3db0fea057c83a815f0fea0f6c86387f502be0f6c3fb856321960d9c06f83a31c5e3f1c829436787b616c413f83670fa9158e3fa83db02be432c13f88010ac620323fbc27f101518ce1768230874713bc26784d121161fd406f90cf0c6608b411982ed05aa26841a383a28c67133426784d10b3a01e482f863304563dac0fe463385da086c4d081330cde0b9a0afc3db04fe057a1d1c4ef099e134406f859d219e08b40e083af1dbd057e83687f507b6057c13a8e3882bf1fd40af8e411209057e47084d10fea037c2cc859302be16cc0d48275066a18f431a86330c561cb447f872f10723b7c20887f70a3624042bb83a3063623e20afc0df033e16cc19a863d0be23c64396872f1dbe1334268859902be0fcc1fe890107663bbc84348e18fea238413a890491c31fd447080df21661fd41ed85a704ea06a475186370d46166441c872d0e5e12fc76f87f712020fec7d250b588023d4a859c7f504ea067c4838ea30c7a17c4203815f82be23d2845c7f507b6422c14790c0a1170f6c14783db0fea09d48614f0f88063c3a843c37507d14206256824c875f0ebc1ea506d85220f6a654cca904b2357a823c25917d92dee12e825716f51fde20687f6a0630fcc1e34fd7838a0b9a7b5c59d207e393409990430cde0f5275cc65f0c79389e23b90869b1f11bc24c4d8d83460cd246ac1c1037e08a2454c1151235137e21b843d09bd1c7e08a819f066a18e431e85e70be222a21c1c1290a460e0a1edd08907b61afe72088e88c2f42c447443db9b1a037c2cc85930c2e09d4473871d0e3e13442d981a91dbe237c35f88330822146c2bb831b066a235431e86350c6618ac1d188e30766389a1d1c369027e14f473b83a307b51afe2d986bf118d0e8e1d1829d208d1afe0d483350c7a17c408a906d0d7d185e6c687f504ea239c266861711d6231c7da86370d4616cc2cc85ef0b0a3ae47ad8d8e8c2f16642d981a911d620cc19a863d0be218e431188c7065242cc08a82c1053a3b9c30b88d49dcf101c77342e185c60b8409781f88c2f0c3c30b83108f2b16ac08a8f6a8bdf3ed428a85ee8cdb06ac3ca8edd0b6219b20adc5a702b536363fa8d8d2101056e0d2815a9f8f16642c984111ef3146c2b94f6b880a36b278dc043024936363fa90a303561fd445c8f1b1b1a10440d58f79204136363fa89531172363428a8f6a9e371fd445c8f1b21453e3e0e081c505c13e2e2568f209ef3143c7b5c5af0fea3e3c2418fd69e371fd42d7906912a604542018dac9e2f16642c985749b5b067c20e86810cfe179c29f88a9915204d20adc4050a2a056c20e4d8d851222ea625c46f0929254e14488ac916713648184805803600a405b47f78766389235fc1a90d7d1fd626989528fdb120c4f247d389ba134c1cf46bf822a3bc2337c1c5068e142c223466d9f8e3c0c7c589e48cbb05a405b4581a116312a29ac1c30382182a298c5350b0214c21c2c27f070917ae45982870f3115fe85e879a81b7036c0ce4385851e1ea21b3c1b11e2d05862d88dac82b71a0433f86b70d4614bc2c28eb881bf037c26985990b26056c1b383850a3a15cc1f9840b0822432c13f87d5100a)))) (q (q (ReplayFast.packedGroup 6 0x3a1e31a85851d0d21c61438870a23b0a1c43a4afd80b219c2386cafd22391c0e38682890e05451e442828910d945068a085eca28b200406d51438f0a0a1c4364e4988b639228a0c78f227f057c89a47978f2e0a5442e479f8f220a343cf50ab85b242aa789cf97120a3c4a1a9c42d06a544f632d84c88efb1df4143883a9e2715ec13c4e49807639223e6c7cd05223c4a89dcf970af540e612c8269094e40e400582389fcf08847f34eb99d72219a646cc8d17c2082461f4c8d841e0804646513989a60eba89bc25f1e41276e22d89daa26b033413e51338b763be2898c3db09e544be89791310f0201cc3b4513180e201bc3ee512f90c21e6403687f298cb14b4632512d99ae0adc5c5511da23a310a1efc4af07be0dda895c38715d1026604c838b06e544a621b842f0929449e1c3835a971f0ae415e8b8e976b2ed415b8d36a24b07a413e5123851213aa86bd0d71c9939ae1348e6aa15f098c78846a59ece0ad20bfc1330a5a393417381e905e103ae0d98178807f00fc85740e581ca05fc07544ed8b5e18e431d86b70d4a13b429945f5825217d2723c37b1c8d302615d8c08a24311341b185f88fab092c04b87d48407080c58242e1886a10f415982e0a23f10ec2198494a23b071c57e8d41056e2f0288dc435085a1252160c515058122be196832f115a0a7c4575119882215ca3b8c1a9035a1dc288bc309203d427604990629f5b11647d68b12897716b414884bb213a047a363c5ad1d4618e43638636a22b03ec27b83aa83cb079411c496d92da072a865c7e71052045444242f9853e148c29d90cb0c4a18ac17c414fa0860364574414b829e052a880c03d2201444e22e84948abf157c7a88e66a223211c40b811512253aa67ee803701f23aa2887c1510a9e0c420a5c14b005944360cc83d4a21706541f84f4382a23d0a2a3c5470a96111a741c4571d0514962388525088d12a602c907a811b106420b808d09520db27abc0431ead44261e48a8ca20f095405a510582aa02d2741c3491d06440e20b84f70749440604a802c869b10641a650ff9d0643f620b80fb074d42be082802c9977013c1a7497b88b625ea50fc09f143d303e1ca80cd0c122ba60318ae89383005c4e040198032009c0594b919c1a07f257ecc0f057a0ae45c84ae1997633041b08afc8b032b848578580a1f71e1403787e09023204403687b495d311fc1ad4ae195d22b7c1ae8ae08edb01cc038876ca1f32374460851511b53ea61828fa8981f2d9c15d8c0ea1ef10d4216849aa1eb3d9c1574fed88b23fb25e7cbd3177e0de45e7450784c202d2281c5070a06168a879c5250b46141c1ea47f79d8211cc3fb80630c1143c623a81fa89ff13fc27e85a2a1df086c04250ed843a3b82850c5450629179e19c81870c72179c7d5509d8b0e15727aec1ad1eba03a27d5c1a71f5513b62c484ec88f711ec2d15099a09a12526bcd0a11af13a861af8d048f733a843dc50839fbe00b4776805704f941861148475092938fe239849491b338fc3cc829911b11f363e6828f11d9297e21b87f68d930164040461b99fe0d8c58746198b5a297c7da433788220022136c5990b1e13ca11bccdb19c60dfc673417b84fe08dc2db84c702f609b40bf8185066d05ee30d86190c5a18d417d817b1e590726248849303b5047e2db86c90665046608f80050231004600881c89ef7087424e4469809e1394225821308d20d844af4d39903e0a24414490381f603e469c470f92061c3a7a2c1071ef5255e0d88956899313247a243ef8a860fba82ec52d2139410e23f905c9f1312ac83043b5825a0ed224fc31b093d28ee2d38a3a9e9b339466d835d19b93d2e02c90829e1711e484c4af7871a410a09bc1371e160cc21f2c09d07ca054a481c285052e240a577caf715dd3c0e3f382890fbd3b6e5828ce5041631aa74fc85f10ca1f74781886889d713ac7964e6d99ca336c1b18b048d53390443244eb8d5213aa727c1c3037e09925f2c26918e12bde5f28af71d3d26564ca845b00763d2a385cedb03621c2a685ce4f08b2116c6824c7184163e22588c4f90a312bbe6388b1115de2b5a638cc711cda2f6a638c211040631c24bfc01712fd2bbe108820515dd2c4e27b851895f32c4c56b825b15f133e62018733834a3d32387c8a1051221d2382c705052e0a1439947058e1e0a243824b0b99f22c44585835d161133e6685836106c633e2729c0391ca543ae2298e96a1d3336c66e835f160934366818d0d06be2c4a64fcc05193e096c69150e79936096c5fe50e5993233d412d8bfaa1c7068c83650e18b66256c19c50df8032009c05b50dd836206a440b50db81f226f2275c5b709d543660d881a903461f62742c31d1d0930966128ea285f30b2c0c182f892170a644854f0f835e3c3a849c51512b63ed21d7c3af2125256e4ad8530984b256c61250d78da626820f3c05103cd201e4038770a1ab0a1c47a50d3807a02c229fc53f0c6e3ed2868c23305aa08b2867c34b134143360498264a1971ad4612490b850e242a210c1b108410ebe26883af07313bee2cc859304c615d22adc6a30ab5247e2d0891f1df607f2864c2330456431601e90c4a18f25dc78d50c182de06d285ec2890ef142ce28a8530a1432cb41af8d6ea1270ebc1d0508b8a4641c2843c051214141ee01e807ea0eb06bc41750718b66) (q (ReplayFast.packedGroup 6 0x33ba145c3a305161b8c05587230dce1c7473d863d0d0a06c436f841f07ea3c9438d428b837e070c132868f0746006420281c50382070c36b87230182131c14581ad0b6e3cb464c8c6d140218d417a82f70b920b1c34681270db21c5213fc6e11ee1006613f8e4f003109fe0e281c30dbe3b8c3a38405038a070c36f8ee304fe1d2c14484c70dc606c427584bd01561c5a13fc1c503861b7c77186e3080a009c220839501561d1c1ba871707de09fc3a283f51dc91b9e14484048bb712f42ed46e5850a1012371ce4f21bd1b8613f84048dbf0e8c727844508661c4c28f86e1080a07040e186de8dc31a3c20281c5037e07040e18e1305722fb41348bde8dbf33dc644826919711a3e20281c50382070c6518ccf04d231d2164c37d16850b1e17b82c705921a3a36ed0a1063d1b6629082e68dab04ec78740c381863d72202c4050d7714d40e08f970386382c1cd4405880a1c4436a8731097a0a4435d81c5037e437c0b98b89180e335415b87268dab1cb47a9840521be00643968027088210041fa87350e560e541ba83ee8d77101438883a3837e070c87286bb04ae0e8a35dc1bf038615868238c32880b393c3968561080a1bdc2dc86d50e6a1aec394813b19911b5620285530e6a1bdc39383230db210fc3954561880a158437b44058e5a1b741f984050daa10041fa87350e5616ec2a185788dab1b7418e84010e69101636a84048dbb3d4c39646bb838a070c18c8ee28ac3100c3964405880a1cd42b086f70e4e1b8431e86350be218ac36c872b087e1ca41918fd11dce044c15d86ba8db304f41ff853f0dbd158639a87310ac21b64751456189721b74394853b0b6e18dc351856108021cb2202c7310daa101236cc1ad01561b62202c72d0e6a143c20286f70dba1ca429d86e10c6e1a8c2008eb08dc33ed436f46dd838a070c18b9162880b1cd42028e728dab1cc436e86f70dc20c64394813b0da91b8636e86f7038a070c771872902761cc436ac5b70dbe068c36a8cca8dbb0c7472746d5822a1c9a35dc1c5037e2ed461a443f82a210fa32dc2a5062918a62d889e48bcb11d410f8ec88b9f12c479045c382ea163604a8f3c8abf013c2368207131d14f612c898e898b116c2268c0488870ae47f6443f838a070c2a78314887304cc2969096886316dc535442188422cbc1b08d9a88430d7c1ae8b388837115c1a4438386c2358a1a3d0dd1de90d161308fa886872c841ae8b2885970d7c1b18d74853f080c635413f86c6331a09ac54506323b4a064cd1f1c8e344a014cd951b5636741bc8db48047170c03b401b803639043ae401b805209d41c1843f00520d0c1a389a1003616ec01186d51f4e0324240907481930e0c21f802906860d1c4d0801b0b76008c041c39909a200ae2dd84f280471bac2d883950dd2008c1fa8481083619f432d8f6d1df21b82011c5b10dd61b941fa841b0d021adc4f2401b803600a41a18347134216c421086810d6e008c28783c7022600ac37286ef0fda1b9a015c1b106860d1c4d085b11e0a049c09483d50df6148483840238a5e14c429186fa803741141a18347134200a41c1802308720fcc2088397077e0e841a2915503fa006c4028efb15de08b4382870a80370e5c8aa83f30046006c04183af1dc900a61c18343068e1cf44d0873f0dda0b2c01487610eb2131401586fd019217a435d853309061d42064c6ed033e0d0c1a389a10e7e04a42af813480571cfc21f8755082e1cf4221802b0e720ac424f87490a7a0a7c2c686290b9d00a60d483950ea604a421f8755082e10c43128fc303c23ba439780c90b9204f409f86fd00521d22218c73d0bca04d4218855f822a1ce2165c6ed06860d1c4d0873f025210fc3aa86dd034e0b2c2f28f7d0ea10b2e36e873b082e18942e4855f059604fc14e849f0e9119fe20883c68abf1bf436e813d0e76172221fc40b22ad10c60d485b3068e0cd477886390c7a044c35b86850a5e143c1e383f308223c1c37e438387061d8c379843f088610c428f83470b6606a419a8ef10c7a044c34283c707e63c1c3af43f7992e2fe412d8ce687070fdc22184310a3e0e0c37885ad0dfd0e0e1fb84430862147c1c18e410dd90e0e28a85a7068e17bc81881a90b0a19fc2af874107e60f1c08983fb07050fde37181a91d4618f434287391e0e0fdc85887370e821be237fcfb50c7a1a1481886ff0e821d743ab83f71e0d40c6015801b068e055438f812520613e9e1a183470a4626843724f99819a4492382d155072a1c123a0c40d1f311cf61a183470a46456239dc0c301823e9a21fc343068e04a421f46fb8e82120c39d467f86860d1c29186fa87070d0c1a3838313421cf22adc55b0cfd45ae66d8cdf06f6339a1a2c343068a45a61cb83a1019e0e4a8b3c3d7082545962d68f5c898b13142638fa78ea64554397453f8a7e3e9a8b1c1450619398e0bb8e62a2c3105c1d545df8bbe072a8afc21903f5457622d81caa2b7115c2fc41e788da079a3a1c5970ae910fe4d08742805300a421f8ec30156093a5c7cb8f176945664d0873e8ec345643ae85b50ec145662d785b10eb11bee4d086faa2af0d141a38a20a2ab13741a1834501b20e4a8a9c193031e05e27ccc1471f3109de06c8276a2a339048a7c28f0f19453647488f1216220da3ccc2950f31452e5d98c33057a36ea8a4c3e302a5) (ReplayFast.packedGroup 6 0x1ba607980af0dd22b746198c2b0df30d7c616912b06f630ba374c0af0dd22fcc10e8c1a8dd303d40798385019a03742b080af065e2b746198c310426139444981eb0dd22ca40188469185a44ac60b4191803e1be20bcc195032205e2606c17102d206722b0c0af0ac10d9e07a8366965302bc5b2497b86c237ba19fc1b5033902be1c28255015e033419f815f04f90cfe0578b2904ba0e1419f8d9d01e62cec1af8da5181e3dec6af433f870a02bc594825d04ae32dc6ce80dd08b625ec59d8fcb067e36944c5c04f0bf10cfe23a80cd065e303c03187ed2226262a057cb2904ba095c65b838504aa02bc19f8d9d1f2e303459d835f1b4a1b463fb839e867f0cbc1378c7316763f2c6ce809308b60d7c6d283c907a236c43688bb301f602d40aa864f1932452a057cb2904ba095c65b838504ce09540578f97190e080446c87f7067e3692057c32f04de31cc7e58d9d13b6024c0578ca11316326622e90ed1abd31ce01e821f1d992ca612e8db704ae32dc0498255165231cc6ce4b2984ba2ca464383851b6e099c6ce8c99167631c6140829318e12ca612e8db7193a2ca46ce836301e62cea594cc9d04ba095c65b838504aa36741378db7041e0cbc07a8b2906cf010c1b34b299766262c4ed82b71abe34d41678501055e0ac41838b2886cf1fb41b38e0c92f725ec6af4c9d84ba36dc6ce8c9d06ba0d8c6d28b3b00c641ea64ec25d04aa095c65b8d9d070a09bc6db820f065e02d44e08ca11766262c64e89da9943024c368816b00be1ba2057c0af1f22005c5d9914b193b0adc6af90131a69326612a825d04ae427465b4c979b460d8c5984c899ac20af45cc4c81851e1e2a155c2ab088d2fb61488884870b0e1412a8c3304b22fb43938c17982e30ba63ece5500fd31d6618836315b92e368339062850301342358213006a11341404385971a095412b825d18ea0e1406e8cb71e42024c21a842d049643b424d8495190e07fc1138b3b009a13c46ce8e7518fa116c2fc438598ea097412b8b8d04aa32dc7908093086a10b4125849b092a089c59d838509e2367473a8c7d86be0f3c6d24c7584ba36dc63a80f3167636741b18033089e3f2c06e88fd1cfa13841ca822d15d237bc6d24c7584ba095c65b8db70126367412a838518e70d8c8318b3a98d70b4415846979f663eda140c069091a0a0434b4c35985e30cc60bc37b185530561b18d9c981b00f48354c09900202ca5fbcfb3016d2fae19681b3014e028407980ef0dbe01940a1819c97bf040c0164b8d983609746af468f971a1a3a4a9c9531191046e08d8fdc976b091425a4b978a8e0fa25c7c2850f552e3615e912c96fb300c64e825b1a3d291622c803714892ca6083819c8f531ea4142878a96433d9c1584b118b4615cc195832295db28c4194414d829a05240164a6ba07a3eda52dd055061d28ee80e817c943b06cc7d94719971e1c645b24a0186de152c885839293c30bf436949958b46018457b498f84be29ea4c5d14b13b525ee10d80570ce1247e22b8f0085430aec15045e38cf6178c20d48b394b60ae450e4805857a26521f6c37506e612bc1f647ed81ea1ba23b8c4f10b451d8e0b1857c8ec301841ad475f88da1a2a3aec42f092d1d2622b87488eb7097c753475984120d8c4c586ca8eaf05dc2094755841a39223a9c45f1d591d460098f948e97004c0fc474985763bca3a3c47522bd1d1622c82b916211d06241848710551cfe00989e08e7b06a4501906d025207842408c1521211cee60b82bd172d1ce601e8f088e6f0a1c14a88748e27117c389473581f60ea2397c45d200d1cae20281c5037e0704395872f04d22f7463e82b918e51cc615e8b8c8e5f07140df81c319422fac15c8cac8e5b3194176472b838a06fc6748bf90572333236dc72b1c82101414386da8e57101479486db0eb616cc79f4729881a0dda2d4cb8b16fa0ae45b0406180c241022aec5a90a2a15747a88a6e8e4f027c259824e8e47051418d80ea8e370ddc25785788e3330d415d8c0c8e2f035c0164715815a029436c471384463a62388c0fb07551c2e21d847508e6019401647058a8e054a381c5470616054a380c5430ae90d9e04883668dff435c37ecae920b911ee22386c5092900460db801088ef11dc23d465788da014413483550cae289a00dc01b1f3500fe00d803e8df7006c88045478036151a292c01b0a49052e00d814a8df3006c84146f780363dfa0a1c01b0285072600d81c88de7006c7a346f180363f1a010c01b00411bbe00d88b28ddb006c7ed423f803608fa375c01b1fb11ba600d8e7889b7006c26d45d580361752373c01b1e811b9600d8ede8d9f006c36740038036000a371c01b1d19076e00d81da8dbf006c71446d9803638aa36bc01b1c3d00b600d802c888f006c223468f98122fda221c4f9088504de0d481368cb7065c2d145ef886610ec24d45c9807a398a23cc6e50e05080e1008202883f00ec4bd42a9888a0aa21f7c1490cb50e8e01d915c86d3134c89241b183621dc21a2c70108090bde049834485eb006c13384051dd90b1e0d58a3a8553149c154428b8b5a17ba13fc36115d906be23c891e804f10047724019880a070c00c827f0516101401383951c9e1c7436b81af050e3c9a013c1bf0386099436f86e30882009c1ba83ef080a07040e187190e360da46588c8104d2))) (q (q (ReplayFast.packedGroup 6 0xca44a38aed81421bda126c4b104992b3625a852690a3206c08a885094b71b7c17646f18de22fb22a7c54f18ad1ce639c8cab04ae309a39cc25d2129194601e86510e711fd640080b68c6705240ce8107062911f61908ead14b610bc63540cf819e020604083059c8211f2126c305049911f614790c2819f033c5a5847d0366020405782550142029c0b382490fea06fc7568ea70dbe10ac5c886328feb033c23e80a1014e02bc0b38b4b04921fd41198981a1a20bb2490c921123a2bfc48948fd97e62c823fac255068a1b6223ec47d04aa02bc06788fd01be3a4c0408f8b1f6e2bdc3fa8e7c88fb095405780cf1f6e23f406f8ead08fa0c7a47ec4f30f5b16ec194447d819e02040578255045a08cc23e82d70652057c518447d83fa2a0423e8aec8b0313fc75541f59c1a07d2148c3b1027d064617b8303159904fe124880102a5033e05780cf008a09548428255015e321c0678aa901021eb447e8045052238bc2168f21032204fa148c5950656166c4c0419187a20922067c08120fa321c11682330f5a23f463180af03c207dc12a815f05ae09c40c882cf03de43440e0858115d2033c07a82492256200437b831f18e61854181829116f5318e0408c62990f020447e87ad190e01140df8081015e09544a38321065238bc0a281b3014210b4790813f00c203bc37b4c8781021eb483e80af04aa08b40f081f7190e43441908329028a0922643c08111fa41f41168c63a02e16025f9c2db05a608c2566cec717210a4612b825d194909c62b48acc849303d4077819c83230a4464a408184922fcc63182711e3a134c0c8803d0101318e124827104aa1e3c0af8f2297e709c41248c8704e2092412a8bf30f1e318c3054c879e3a32041388e0b18c709c475a8ae9027d313629385a29817016c0fd4191803a0642192cc2918160aec5b1427f88260edc7a1427184aa02bc13f8ef90b760c94049824920c631341388e890a0e05bc6318aef22a1318e197826f02660672138c2550492418c77c85bb04ce101419780cd1dd2303c07a8271033a0b5436f8683014e31c42c088912162208a626c24904fe0bbc0578c4d1d121a0c631914e989b09241778267080a09547748c0f01ea09c43418581185f3904448427f81260954124878f04fe029c133840503660cbc06680af02ce2fb636c819c84ff321c12a8fb7012602dc022802f007a010c13f80af063e0bf40bf427f815e0bdc049825504921e3c06e832f015e45041778e2303f631343418c2f086a15b412882fd17da0fe413f8b6c990f095419480ae98eb07845014c7392fe3c6a5f6c28d17d9318e12a828f0f0a1d9c3cf8c630f0d31c64168f191149313676381fa85030b5c2d142498502092478e8eb50731305e2a484468323004c0c845299ede14a422346d19a7e0adc5df4249982e1b4460b8c4d0491305e0798248978b0f2c1e34249850244cc63c8281015e0954194832105fa09245e2823103d609bc37c8267080a0cbc0d986f6978b0854176860903320b9c2c88ef895ff0be449449018a060f1a12cceb5073d04fe09f825915fd1be6022906a85030a041d0428392023ab2140c255182e03341408283046207840f486f885070a0c60b42818082085c1408e2e959b15bc2d143258606059c192447788ee0d6a295cbc517760d7c56645278a56149c2234c6987960f4c0ce8303064e054c75d8c3388160fa215ac43d0569305e63c8c17186608ac626c1eb20f512be25785a29867095460b8c79007a086c81b4c2f9aee097460f4c1781e631e237cc2911c821be260ac3b1022116062c0825d15fd2bae7b78ed0920310b481246f99036240449746e98e1a0fe41b18b6c8dc704241e3428181be09f2057c0af04aa0a0475346d19f2e0e62141c2151f2e0e5a140c0af04aa3a9421686e31e4232a412a80af1d4a10b43718f2108be085411086f905061b4457582810dd11b8e12a80af1d4a037c0229049016609540578ea501be41241978045003244d406681eb005a25fc07a86e296bb07242bc4b4b8b2a16842794aeb8dd20a0c60a836315d5077e0ef811c96030064378831295ff2d746df8b4706ba2d2a570c035089a37ba09fcae1160204fc57f4b0186ba0d7c5804c15982a36da210c421192e364a575c25919691be665a82591b6d1ba659d825915f50a0e65782591b390a06638828305011b466348259190d17462dd815f09e5158604a8375016e10d47478384897f104c2a384d6870b07840fb819d0dbe2e42138c045019a07840fb8e93085610b406f90491e4602dc1288b2900be3eca057c255015e1584049827120c62b72138c255070a02bc2b080930dd209c425f8c2b0ba23e5c1af86d1185917468318c74897f0e141388f970ac202bc25f8c2b06f615ec61744bf8dd209541c282711f2e236464085610126418c11687f7051a02bc1338be718822bac01a804d189a289c30685d1051e01d2138c6e9015e09c46198c2b097e31cc37c8adc897f02bc3748c2b04e2431463a4271815e09541c285610dd209c425f8c1709e211d46198c2b1902124c05a837b185e12cc75d8e1b1ed23b4225fcc17070a02bc6158c331df216ec25f837f1ea624aa640c28d1901305e12a88d90dd30e1406686e904fa3e2460b4c3595d631341af8c408dd3158437483950af6305e0578c34965307ec0a186df0339) (ReplayFast.packedGroup 6 0x134c2778a1d0e0a20fa0bfc17f03c60cb40ff828d01ea29ac87b8ee108ea11745bd81f91e3a40942968a3096f7004c706865d210a0022535c02b02fd0a360bf85bb051a078a0bfc1ff16f643dc0f1832d01de03d45fb8a6b1e3a05fc8124a6b96f607fc0f190f717ee0e54745832d1e66004c0978a6b0cba42140144bf783fe1a9a5f6c0a1014e00b25bdc07501e628741ca8ae916f610844bd4b7b81de078c099832096c30eec4d04a1d83fe1a9c0f143218652287419041e39c82078a501c1291e91078e03a87f911d2233c50181e103c63ba445a465f8cbe0d2c2644b299e5223a257ccf290ff12a062d9833293b3165c5f646dd8dba0ca24c0ceef130126760fb8ec693033de4372497b9c82235a4afc14b07d520961fa840310491f8620087e0912b0cb436f802d033a042c17347e390461f8c44a887f0f2a22424a7c1670ec1251644c83fd104d20fe17886828fc3101c413474b99b6337c1bc8ce28e730cac0ce47059d26075c215874a87c3305c3824373812a0f841b9472d94460b9a16ec08105b91bc679488908daf3ca445246a785e241722e6cd9d16760d8c6db407b910609d43f0407580ea0954753807a8a4b33cc583836319d511f66798b07041631b203dc07b072a01d4292407b8b9a03cc03a82f104aa01ec04084e101ba2fe46738b0519ba3394341845508f917361ca80750b9a149629285610102439417881331c9a1a5e37f865185fe09222e6c07521ee03bc07a825520023c848128ee90b9a05fe855817e8b9b11d4878908f0d2d0b7616e8d0286b7225485a88908387020457c407b8126070c07780f5072a303c03d824f002610d41ad456181022764509825b13391496177819080f7024c7f986d917ed01d603d84e101020e5403a83f799e633ac22680dd03fe0fdc6768ae918da11ac0798b07006a0d8c026895e87ef33ac06e81ff06ba2b840798b0680eb01ec1fb839501ba07fc12a8493092208641128075129e0d6a03ac08119d62c1c01a8c6d009a33b41af80750b9a001c734451197020af467b447d806625ea1fbc395010201ec872857b04b90c1656b8bff06be2ff212eccf519de0dec67540af92522474871884680f7097412a807b015e01148428b4b04920c1413683f705da04ac23e43f7815e0c1412a80f304620fdc194430584ba011412a807b01e602bc8428b4b04922aa42dd84f3204205dc18282ed063e0b4485043059e3a08c418f8f45214102be057825d81e60974116839515d203d403d8f1d04aa0c1471d83f783c207dc0e080a102ce029c1e6c6d904910c162dd84f3051e2a0428881ae851f369c21c902084bb097412a828e860720fc201891285bb0204873428f81ea03bc14782ed06520c840998fb2851f13c4277821d05da0a3619681330a5a31941248a31203d0976079822911aa1244249807b1e3a09541ca80ef01ea13bc278825d079a02840b380a7070909760f081f70b46149429684b50ac6004c2b0419181020fda076c03916c101ee03d80ed01e303341b482ec81db020467383950af6336c1bd8cde80f7095403d80ed16963c847f980f301ea03bc2168303033a3a944c040ed80f6095410e8ff305fa1cb203dc1c304aa01ec0498f211fe603cc07a80ef086a0c0c1198231008a0e1206fc0f10dad01ee057825500f61244249822909e2037a03dc07b038640040498ff301e203b437840df928a070c7c58ff30606305c07a824905ba0642057c49304aa3a9203ec03d00fa0a3a040c30505e202bc06f8081060a021412a80870e7243dc640902505fa3934182828d01be0204240825504ba01bc039879f0f0e06a4836428f8d4e1942146c28f01be0a343b3485190a224621d9c52705cd0c1618280df07410c1618280810766087c7cb80df0731097656d825d1655240627f890087670204182832f0766087470580af05ee09540af80810ee22ade29682ec87670ecc1828b7b04521ce4057816701be430412a815f065e020417b826f033a0f4c3b846e1896a111a1e6c4930922165c0e483cc860b037c18243f98dc208a21d9c25501be02d21b3c89107f2220a1a2c3b30825037e06f836705e1037e63480cd065e0d9c12a8345010202bc55b81b30142059c0538b2904fa3ba406f4b2988ea38345944ab798d20d9c12a8081015e2adc24e40df81be363a55bc32f1e3a3ba426982f7012611d47db81fb09e2168c16e90f7156e0922634c25506ce020463490f71e4131a612a8081010e1ce2299c5af0a651b5e076806b0dad2c6658c8d4306be34fa5f9c45708b643ac6334bc788ba159c84c47d788ba13fc28f416192361f5c0b088129727117c7b243f997261c341af83f8928f412c75682288dc311d45c843cd982e0c9a1b3c0af178e09540af8f23226a07ac04081ed019a0cbc5f986e101ea12541b3911b08ba4094181824907a60f344a38c6384e20f1a62bd11b1e412f1e5f9907e959f2f1c1af8ace97e702040578bf302ee2dec0b9851702ce0284053825502be124c278824907a60f3436c85a3078e11142b3851e97e7020412a815f12fe437c2498491015e0c7c19584f1072a03d40778bf3182e165c1e98525096a09240a88e90982f0cac2d18e75182d2fce17b809318d2168a5f6c4b50a492dee057808109263ab2566c5971599033e6b690a51655020604080f3019d2bfe02b8562928f)) (q (ReplayFast.packedGroup 6 0xfda188cf5321b20cd431c863d0c4617c40ae87d910aa0c444214291815e03c4079826304c201d41ad8c65038207bc10e86e704da0fbc148435b80ea03c4057852d01e6098c19681c51c2e08b4249835b0b761b140e484ef04350d6e0788075026602ac196865106450c4615f871f0a2a214a16fc3b1134102be07980ae82c33e3c37940cb81e202a405186df065a212c16f86e702160922057c8d500ea03c4726905d03de1b9c15283950dfd01d6176835b019603c4079831103c207dc2dd839515d202a405588d50aa607fc03a84e101ea03bc2be8161046612040e4849309de086c25080af18be033c22a84c10d3e18141d1909b17350586176835b019603c4079831103c207dc1ca8ae9014602a405588d50432097c1318160862323541188947062105867ea826d0b5502be72080ae81970bb41ad80f311aa17bc0788493092205841318219145603d407784ef09e20e5407880a301521b6405582490b0215f429a80cb079e305c294416186b617bc07880a301520bb407988d50db202ac2498491090208a4247839509e213bc077824915d243cc22386eb03fa007c1f082610af6091438181530d4a196c1d6852107d20efc1f98e1102c21b8a1f0c49109262354277822915d2123c36c84f121e6111c80783e11d22054419143e193b20f8425a467d9ad235cc1af8b268bdf0d6c17680f114720e545a58fd504da02ac05180a901e608c41198ae904c6097c2d5c0f50db20f541d683b11cde0c3c09f435b81e616ac2f7835b0cfa3afc07880a9014602ac24082ed21b203bc385849b08be078c72087088cfb03c405585bb065e3c747628ee904c203d48788475211e3b8400f845d0e0204fa2d5c35b0b7613cc5a58fd504da03cc33e81bf0b5519f67c480f501e202a405180ab051a0c6436c867d15ee0f2400f8c33027d19f684b83d50772397a1adc35b0e0e3ba42f280f11e3a098412f8ec505da19f460d8cd9041a2c72383c35b05da1c1c1ca90f71d1624ca189c37b1af90aae00c82ab06251c2e23884730db20f541d8870a8e0f03c4131870706b602ac24090d918e21c243f08f528e13221c83688a28e0f0d6c75f82ed01e6078a1b3c10b03390d6e078835b01560d9c1ca870704be28f4748841300511c1e1ca836706b603cc07880a9014602ac1768683201e15ec13f8f310866356a264c149049110ce427894486cf0d6c07980f10152028c0558ec505da098c1ca8fd50d0613241b38433088a147c383436781de03d4195857d0db20f547208e6f07720d9a2d5ce410b551c1e395870686b70bb407880ab01e60c8c384825f1e3a0d6a384c6830cf91bde6ae8cd904262c72264ce4109910d6e77b835a8cfb390433e453d809a11ac29e435b8dca0d6c6ae8b1d06c6355a372cc7b1db51b8e487891b21c6210a370c4ef079e1dc233ec887114a220c45182f9111113261a5901715de229444b8875104e3ae4264466d897e0f8c32d465f924224aa286c5470a1916ae0e08aef0e110fde27083f68ab70064188c1c905190aae12282ab06210f8e1f184128a6b052c01684130dc514a676083c90ec20f3c00f83c72292196a148c0f10152028c05583951faa2d2c11680f503822ba436c83d5075a0a4226bc6e50dc1058648d8abb02c1133e1d683c68137026c129428f89ae104a145c6d9079201920bfc5ab0ab61072078c17f051616ec078883f051e0cb4277852d1f1e0f6e0e485a286c307a4774428f82fe120403a852903521afc720865e851b16ec405417f851616ec078817f051a3f54279903f15ee0a3a0bfc28b0b763be4145807502fe03c426785bb06c2078480b81f704da2bfc38e436185160d8403a817f01e2133c1ca85bb046201e41ed436181e205fc03a87dd10d2217c0d481290a460e54267866d10c6219485481e1105e05f41b08ee90cfa44f442d428d80ea0a2c0bf88650ba23ca2145c28b1dd205fc03a873d05161bdc2408ee903c2134c0bf8075017214a433681eb0a6a0a34435914c8def0a2c774817f00ea1bdc39ec1e90e791bde1458ee903c203c40bf8075181e133c33680f31dd207ac26985350652108229ac0cd0a6a0cbc0d990490ded19b63ee886910ca41cc42f44cf90c21fcc26788d68cbf41b446745298cbe1fe2267c8db0cda233223bc0f304610f6e1368b4b226211dc7a6421b8a52168a078c075099e20fc10e80f10b76086c1ca8ae907b61c7446b43db80ea133c41f821d07b603c641f80f105151c768988b0a8d8f14544ad8e06899f133c17886c70b761c7400c81c910151c7626782f10d8e0bb4277832d0b76120403a86bf0e3a07242d1852111a6436424548d3899e0e5419682f1092206cc4a78bea8e3b390438e486b835605f441786810a461adc46990b311791a3e089868e8cbf1fc484587fc899f3ba403a80f305da0cb436385bb072a133c86c91311e5222d447488df11ae16cc19c8b0b0cbe18f2267c3950b7601d41368fd509e644c42678995161621ac46b49958366253c4ca81690af121ae03a87f311b644c451d483f82fe01d435446c79dd20a2e03a839521121afc72088b511d6237c463851503521b1c1458fb50b0a18f485d86188e7b1f747c6886a87b700ac1ed8f28853f06a4363428d91d21cf446741e383c62fe456d820717b9080e2dd857883c70a7c101820d15e105fe0ff80f302fe) (ReplayFast.packedGroup 6 0x2ff4680821116111e2e3c582991125297e167902c8a6b03d429a82488607244c1818f52946b3c6c86380ff0202092250ecb7717522ec45638be516e521161fa84031089271670c893093470b5c176499d8b521c1a06dce0d05aa036a1caceb515d20e5452f8e3c8487090c275499583d208b21d9c35307660bb24adcc83166e36646598be51b65251617a827a91eb300c68e8211161d1c5e16882d30612196c0ce40d381a61c5a475c82512890fae794891907d623d2145d027051522ce263811e90e322cc4d1486b9f3e38842848fb086130674184885289d71b7c17344df89da21aa1c8c2ad21ea0abc083839109bd0fae26384ea828f051c1f543e5821a0f921a8cbe906a2313a10dc5970b3a167c10d46fd8dfa0ac23fbc16b181105a60b8816922890fc62a383f08fc726746ad452786de149a3b0c38f0ec11e1e3f18f148e7b33fc587835f1a1117ae01c8035158d0e0e04085ea868716ec38a42cb87060b2c1a1471580ea1b6c5ae470b812a0c4a372c1c91cbd1a5e03a85efa16e13ca145c38b0339050e79488ea81af04c406b409f813e1a5a065c075028608c4372828b073241742688f9709e6032c2dd833f132a01bc2f7455b84d201a21dac1751e790cfe720878c851739b4378414382861fdc12a848100ea098c13081e30452382c82e873d05160e6419f8870851706c4145433f932a256c071911c85171e44836878682871fdc03a86db09e213bc82e833f0452412c24881d10ab6097c1cc83b5051627641898a3521ea168c2a38413014a1c540a180d781ae3fea0a1c02d0286048460a43b580ea0e6436d809507160e1c05886d91ff62874016814302420ed41578c14867f1fdc27784f100ea1b6c87b83991f2e24cc04a838b067e099422f80450e16126a19fc09506ee0eb44e28ff70d2e3f4c7388307081a0f4c19f4871a1d20e1c8b547f78fee08a48258ea48fef01d487b808703c64174438808103223c847cb87f721d21bc20bfc40102fd29ae794879a870735ac1c18b1e94cb0aec6954871a25e3a7a189ca6510e20dfc1894a418242058c030802c946b27b4520837b146929966b68d8906f2360251ccf2910c928c68178aea943b01d436d8c170b2e3ec2501c51b0a3a111a438cd6906fa35923b3c9950ecd032e06588708e7b21c439e8cda848f091c0584a019a56307415c8d6e933b355c1bf8d5e90e321c43c54995850e1f7a4adc28710f1091e04a82470969253e0228e589243153c209430f9c5a072a145c0750db60cac60b859705163d9c1874153803e054a482c3791a2d23de03a83988e571cac66d4153803a054c70648d38702299244bc03500722b12435c1a91e59218e027915a90bf0a74726485b9b22309c15e82b9174a388469748579912306a429c107056521260408cd8907f3cb419c85b3125d20ee7de88a2905f0b4417f819c901703cc0424809822a1b8a3f6c14b07e11f8e2b3904c8f5301d489f85ec8ee305bc0b3819c8ebb1674566474188563bf239ece4917f11ce601c8efe86cf3c0c14b82851011041e08383668e57276c5fc46e38dc6451a38ec081041e39221b8c4ab06e11c2679488828e0f3ca44894703835210c2380c32d0dbe3e4c0ce814108251bfe6ac85010dfb042c0838739055d1be65fc8b7f057a33a2379c2b7199d030e2db80c28dc70a5c37144af97f22dfc15b8ccc895712ac25746eb86a22f6a343c9050d0d1b8e14288f68d1f1d1466645118a222fea2d4c68f0b511b8620188488d9f2ec46188db91b5e282c35946a5870e408c82f469f865a313234bcf130ca11a1e34385a28abf157c14b8d388ca3287c8878ff6886f10dc3ae45ef9c82221c4528a030fc911e635d8478840b081468045e38e82215c24488288bb7136c13e45ab9d6a0e5a2afcd39050a20ea102cc6f040a2ff2294c59d05cd13a61ae8ae089af02045be448f81de1fb216fc1a905bd10ce0408c9e883f089c178428384c20a0a1fbc0390bc50fbe2d9906e80373f7c00d43e9810243921f0c6bb0dd50e5635d86ce8537020414d436184be1be21adc4d514010c46040841e85cb07844ce42938526176a170c5af09d10b7e263912284af02042af420b84ae3822034c20b00d10aae5bf8cdb17f22014674414982920aaa148cb8317fa0adc668428b80ea1b6c26b40f19a0a2ff415e8b8281970a543d440af85c63e3c36f4075819602bc03a82f11c99032e1ca8075051603cc16f80f10146071405486df065a1bf406582db049213bc278829085bf01d407880a3038a02a436f828b1faa0b94196824902161b9c0f98ae904da03cc05580af05c20b7c13181dd085e11841598ed3147a1bdc20984330cfa1f8a16fc075015e0a2c7ea80f10146071405486df065a0924172810b0dce07cc17082df04c90b86085830705c2026a16fc28b01e202a403a80a3038a1b7c19686968523445c2d1428b85e202be1ca8075015e0a2c148821d18c90a4603a828b01e202a4051829100321b7c7ea82e703de2ba4146c2df0dcd0a2e03a80af01e202a40558e1701e6028c14880190dbe0cb414584910926088c132828d13423b0400f82490e061b82146c3c9021e212c373428b80ea02bc07880a901563a541698e17053a03cc051829100321b7c1b0832d04da08b407a80ef04920a340e388e1112a04e414583c707e60c442d285a3075e))))) (q (q (q (ReplayFast.packedGroup 6 0xc241248fb30272104c2ba85a5106e01d43df88f5098e3c7c1c4409b81ae031c03a911b2252028c1f5801901520bb436f80c70446099410e80ef01ea1c04124809b06160c1c2ba85910485035e1f580c700ea446c06b80092252087411180ef01ea16f41cb8f97122e0fa417680d1028a1c5c0af828c828b1c648b189530345034607a80ef00ea4094068885307d21c644a9814481af031c1f5821d0156002405480a301ad026e04d88530a5244d2263c0812146239a1f5c0c7043a01d489482ed02663194511824881af01d41cb911f01de035a194c8451dc90c8604086f086070b3c37e428d916a2fa426381430972047a0a5c8c7004e232a0a2c075123622b446088c90fde120c26387028213246c03a88bd11921fbc45b88c0818f042414680f5018e08b403a82ed1c2e182c868899505ae1c6404083e904921f547c585cf0b4605142de90d900120fac1f984bd10610426063828d015602a412a80f501de08b40e0807505da385c86881ef0e320924373891b0296042427683030642120c367428d81ea03bc063822d03820a3429a80631c4e2bb419483cf0792318a29ac28d018e08b41768e17132a14d441d428d81ea03bc063822d015602a40518261051a1f3c71389b921a20b5c08484c918c60c8a146c0c7045a070417681ef05191cb645d828911dd1bc646688db11ae41cc3f9460b845a01d41768e17132a1c6448d87bf147514d603a80810f7e1bc45b684e50e750c867a9891881af1b6406b853481d70f241e340c78642011410a81bf03fe037407780c71c5e10b40758f21226a057c54d40eb81ba182c54d80750102254c47a842d01ba287408a838901421cb40758e1b00511cb652d8c0c8713020441a40c7864208540ff80dd153603bc1c4825f0156031c19082150e5a01d406e895b1c823e1420389c48e5b08540638045037e1c0605180f501de0bb4380813e818f0c84022821503fe037478b8009226a0fcc20880c7016e024c54d807501ba020447a895301022032063c25f0642085402281bf018d04fe3738075027d031e051807505da031c2a28ee30aea2d2c09fc0d7072d031e0048411081603d407786df027e007c063889486431cb41318045037e03bc194832101421b62396cead085e10b41318045042a06fc4ce8ed7204244d489b82ed170e064c3964b8784920b4436f80a10db926760bb8569008a098c05b8093210a3ab42178249063e1b741688c7e924326745c148f5810201d4856480d943a04547a9883283cb09a402881e48ebb01d440645278a4e1d72378c0751e69121610a8ea68863121421886f0912723d449047bf8102254a32dce410e1d0f9e3df88928713085412f8e3c813b0e2404e83e70cb510c6242843096bf377c5af835f1be114c6241853087f30fe41194b7b80ea127241ad06910691cee39d8d5518ce0adc5ec4b4797e63a5a4dcc1c100c600b241bc8370b6626e25a2c09d06e90f9e1f3837695ef086c1ea4ac1857636e244acfd71129031e2c88597018e3dd254dcb0718da01346758b07224233ca4cecb8706c62b02493caf7161519f62ac867c922f08b47cb8c5690870dbc223484188ae2a6a41dcb0b13390ad617e82b5217120c6772891889db210442144859e521212243c48309d91216242848716f512162448485124d10c6794883a8347232441888c1115a246c2638483034610c241bc8371cfe23a242ec43310b9121e24389289087210c1fe8916967f31845e982b71a9d2c8645084b9114904460cc811101a5091612282648f0b05cc863450d8f0a14320eec04503b903860c380e093733b944dc883295e3240c32747bf8f7e2d12164cb4705922cfa462c37f06f62f2a262c4c517fa113c68048c383d23e5a390c15f0e420cbc2d146f397021bcc5fd48bf95e22c821ecc8c3115a23141ec88be9243248467f47f7816a010c3fb492193b6300a427ceb7181609e2416c92106451f8617281fc829300940a482528eb311343ac47db8fc21f6c416484d9672081c64247cb925a213c42a83fb10991f163e287c307f61f2a3edc4031149048609080028f0b0a548a1450d8f0a0a143d1434588260d1428647c588020fd43e247d98fb61f625a5c2a5169514f6103853c8ec7065c3b14759806a1d62607c209207130267bb88568df7404437d492d880624b22edc6bb0bb509ce256827297bf07145ef48fd8b2223f209fc0f5027d27662ce89d88a7b139429e4bc78ada2f1a1c2c1c107091d8e0c687628eb311ac3ac471b812a1c6a5fbc8571d2a38425f5c8571c4238425f4cf2911cd22d679488b48247048c090802c97bb057c13c872097b71e6c14c88e691cb44ec393427384e6239251dc7ef1476231a0f9cfaf03e616740b0400383c207dc0014b7d9c1a07ea5bdcf29125d086e2c8821a83c71a0c76c81e296bb041c156492d880e24b22c3c587023d21061fa840310812d2e70a802c961f00c486d423f83d608fa584c23f03f92bfe00b8dda86030b4c18085a295e30cac1564aeb82960fc237dc6db12ee1bea570cd0f1d422c52264c32b0991242e11682f08f9f035480b461b92161f3a06aceb501a90e5630d8d1c81ab0e54574842b01a929060b58a40925b0ff44964acd81de3ee255dc0131cb10bd617a8e3c8a5f16c429747bf8426083c56f478b8f160a5414b87be84ef3ad450f82769127) (q (ReplayFast.packedGroup 6 0xf7456883ed1792013c1fd835f17ae0e8424e80dd03fe17e21fdcbd9178201745c5803509ca11a446983fa8ac3117c1254221870e417a02ec05d17a22f641bd8bc080bb2f6402e8bd7089608845688b8b042613845e083ed179224e434980071fe10fb61c3828c80bb01745b8845f054602545ec8bc109e226641bf8bd507be413424d405d9782088456881c717b201d44cc837b17a20fb41b1835f17ae2f24185900d07a2017439f90110ee209921f6cb8b010208843aa8ad0844301d411084a9179108861108b7117820fb45eb84e11716113e01d844f0102083c7308f6312710fee2268213142e392c49c4221901608845d34217842e202a1f6c80b044e2e9a1c1c03d21190bd67e48a1b0726165c88642ef85de101c200884685df1b8449542dfa0f6261c0298055181904160f081f72022016c02f8c0c8207041408180b5032e05ac7b588008247375c5ad835f1bd90416021908d07820c4a081c0430165034e1bf890480070d8400189c1008604140018ea7042a040c069817502e605ac0b18b93032e0bd4091819d07a210841c1806a8247000c0cb81990fed0416069817502e61f8a081c0d302d6058c0cb804318f9034e00180b480d733d4678837f19d501960ba800880070e8438a90c7014a05ac0b180d300ca065c0218fd5015e000c40581dd019610ac5be400381a6431c052816b02c605d40cb81030006041416f806a8207065c11887630d59034e3898fd500ca1b6c02190c7014a048427582ec80cb019436d8103032e3acc0b1816b014a000c2ea80ca80cb040c12f82630db6065c0218eb3014a21ac0018123148240ec36f806501a60a3216fc31307160fb20cbc3c113da065c507837f1425065e0cb81730786166c2d085950b3e2c420cbca510b2a0f0c2cd857705de0cbc1fd8197098e271405584071f09065e4f6837f065e0bbc0cb85950786166c2bb83fb01021904200840305be02ac43888ca85bf1f6441e82df10b10fee3e384010c35065e17783c30b36165419781970aee0fec4ff87c70c36100452843fb832e25cc06e83fb0ac227fa0cbc64104c6065a2b0c9ed03ee277c52a8a2b17ca0bac110894a87f71c4c3a98a2a85df16842ca84f307f607dc0f0832d10160bbc06543fb85461b0480081ff00ea010c2b089ed0d3a0e8c2fd80b30c2202541fd46c183fe0a8c12a807513da1a741d185fb0c221b741fdc3fb00ea07dc3d6837b155a284c1da80930d8227ca3d6c1f7152e2a3c50483b50112024c4f4826920a11b762c6902f02e609921fdc9ed00ea0dfc1bc8a57152e05cc2c64197a002065c0b986dc84e70254352422b923201d43db4057a0f6015c1154097812e09ca1fac3f507f622923d4ce4915b6307c4318c288e4f026c17846c3813608ca2f3cf670bcd0b4e2c882d3117d17f67c186c282d31cfc0b480b48497086476c420181020834581414f9d82087475a8f32813f127477080ca8017335c0a78c770f52306400585fb06223502005c24b1a92027c3d48c191aaa11540a78c77040202043088e330cc2289c6a2900d070e3504653803b094e08e4005800f1d2225b41eb842507560f246a6409f829e31dc1348ca704ce092c6a4809f04c21c9a125cd5506f635020a7c14f1aa6335c12584e51aa9092e6aa87a91832335c0a78d53041e113c0408d41074617f434a837b127235248958d44829f20c466b814f0f52306410680811c9235020a7cd37145220cc6a28ae91a62171410e90431c46053c785827b0ee20bdc130824b0f5a1272419c35f1a8120c658d880d843e202a3d4c7a91a61200e72687ce8fab2aec79947a99a8235543d48a2906fe14a46a847a99a6e1ea46aa8a290ea6098c74480c71a820dfc2898d508f7f117c1118e9c8f53088440547638ea2014c009876302d639523b7c22101351d860b787610ee110a63d484288e4b02ac39283a0863b0c7419b4743a0ba410c86b449f8a02127a39dcf1700551c6e2c8874282f302ac1d0807502f20e6238ac45f054607722bcc355009e014457a41798e2a10440bc41db98420dec613417989a216ec742831d003200242bc845d03b61c6c239817907251c560ba87148547088c1514715863a16ec38a800908ba3b8439d82f101951cee20f87258e4a0c742088eca8e4b16ec18e872509e6104438a472588221c9238cc0750e311c960158075063a002422e87199dc202140654717a25e2c12187c455061d1c0e4e082b28e03151480146f19d020c4a367cbcf118a2eec1be8bb880430bb401082f0845708ac40542739f5209cc2d146c983fe202c341460b82a2153c7a2819c8bcf1c5c37e45cf81e6010411286c88b6b39bc7e98fa283bf13e407c81de8ac7390441941a7834e01bc2d985e71eb901e603c880a8a6b14d42da8b948a6b22842d788a28a5305d451a43eb81de1d8c124423b894e08ea1cbc45908b635ba0f2c46d03c90cfe03a833e871301d485b430b88e6449a151c219044a032a146c8f7072d0a0615d82a2849f200c143876e82230654088424b9f2e13741404243909a084c1048af28347341458a83631a490516127824b09621c9206bc5a305ae158a04dc0d70032026c02180ef01ea28d43b1819d0142296a06bc09b01a305cc51a409b85da031c03a911b0136035c1f9912907d6087411180ef01ea03441cb8f97122e0fa40a28a3d05a2) (ReplayFast.packedGroup 6 0x15260cb87d68a2f065c2c04503832e1d4a124c197049107d60cb81f489ff065c7064061832e018223dc19708f513a60cb90f489c7065c81a44d1832e4262265c1971001128e0cb850288fb065c27f4477832e2e42233c1971f2511460cb904c8853065c7b343f1832e39521f3c1970d890f6e0cb857c879b065c2d1419d832e06721c4c19700ea1b6c72f86c514050cbe14a82970f4201d4477422ba1aa08aa06fc0df10150cb613b828c847f230c146401b847e006a186ceb505190a967ea8243832e16ec1ed84f2802f005c15280ae8443065c82682e5046108260ff880b0412090c57781ff1d1108260ff8aef1d1211f2100c19507160fc2028cba9061a2b1c02882011d9e2d945c0832f176201441868ac7176613942278bab08fe0884196405196e62ecc5c0832f176201445d5820916ca0c441bd85fb175a18447198c0f201a2dda129c6111c66303a104cb81061a2b1c5b9832f176201445d5804100b2080403f405197661394104835d00a20bac3c382690d262ddc00386b906f60e04129432f861a2b1c20f8b9884a715ec5d641498032111c129854902910c361868b65065e0d7c1b18bab17621efc5cc433d88be3dca197c30d16ca2ecc229820117020cbc5d884e506fe0dec1b08baf175a2ddc5cc855b16e6041410a812983ba10ac216812903f10cbe5c0830d16ca2ecc1bd8bad012a253c10c832b9e26093a186cbb31702020410683a30bf6001c1bd8bad07da0a345d5838105f70d7c65d4201970208040798ac68403080417d826517522d945d9845304aa0374106832b06190cb61bd8bac86570d7c625430d97560dec8068bac85f72ea406e8bb306562ec45c084e5061a2b1c10982fa861b065c186880b0ede2e62186c30d17620cae5bd822317310c360cb8ba9040203745d98019061a2b1c2f580a90146097c5c08b7708d214f41bd8bab16e62eb44dc83871d2203bc07a86d91f250c367f38b9885f713a417d8baa84032e040cb8bb3003203cc563820116ca2ea41bf837b175e2eb404a80450cba0f32100c0dd1766115417d8bab009e08041af8ba885f72ea45d9837b07da2eb2175d09f0f0d0b7e0cb82de81c301bc2f485d901c23eaa135c23d061a06542fe4207832e1dbc11841f787120e820cbc1971fea27f20cbcff5040e12042cd85a10b2a167c0fb826b032e0bac28b41f7832e145c0fb82eb84c628aa0fbc207090207dc0f0832f08ee10a2103c20714aa065c28b82eb1455081e0cb8517040e0bec0fb81e1065e098c21482a3065e0c9e72084c685f7065c103851713fa0bae11182ea84d713cc3904207942202040fb832b065e19045128197136a145c4f8826304d222bc45841d584460bc20dec4f109de1f5a0c5c0750fcd04a675a8e8a8097114427c8031064e247c72985570aaa190c0258644818b011412f8fbe8117013c23682071491012e1fb8749033e1884140813b054213e407c81bd00720cec06282fb094e1a2c025832d08ce0752025c04b011616fa062c523025203e40de8039067618bc318862d0c4e1adc0c586911daa2794062846709c6128c13584ca865b17d435e89e4864f210420d42fd84463e0212dc33d0ebd081609d8e38839f0cb429686c4818f02043cc8860816f0c9c1bd8d9b064e0dec2688177016e00bc0638455002e010c5de82050c9a073c30086a107ce1eb46ee420593da115415e82b71bba366c69e8d6b0a022a246ac8a2305fa0b44660824904b614040bb81c712ee2a244fb82f3040a177a326c0811a0102de193837b016e37741f3c3bf09a102de193837b09a21d8c193837b018e13443268755177a0af428789ed038e1edc05b80b501261b0c1f3885c8f5b031c15e832706f61eb426847b7864e0dec3268bbd018e095435986010d42134415e87ad88aa0edc6e786ab16260f5c542476382ee366a3aac9ed05bf03cc16f464d87821342294c09302ee098405b44d1864e0dec32642ad81e61d8a063c32706f60df46ea832706f630fc06383268337064c0c78199020e0b4475e82ac818f0dec6cd89ed02ee2aa4131819b12fe03cc7598d6b018e3a22193cdc706fe37e419383bf1bf90c9e6d48dc706fe37e41938755016a14a45e68a9304c6315414683a11faa13441388413076e0f5c3558df28eab371c1bf87551bf10c9e6e3837f1bf20c9c3aac1771b510c9e0798b5101ea371c1bf8df90eaa0d7c1468de5071a0efc3d68df9077e1edc13f8da904c60c9a3dbc04515261edc1e8871b04c61fd23dbcdf9152609c46d447ad9b8e114c1bf8df90a5203cc68a8081179a2d4462a820d0072072c30086a100ea2a4c6fe86c3057a432c1db84b9162637ca3aacd15010203cc5a887ad0eaa31523d6cdf9152635fc1df876f1d1236a2294ca930a511d8e3b18fa08d570af422884f70d5644520cdc2630a25037e0cb80de812f066c04b4763832e1d8a3c3c44d127118ce19586328613166c184448f832e123a169c59d05a50ece80383b281b70cb406d4247848e02d23aece7b107d1d4e2ce88fc83c707fc0f1471580862902389c56d0f0d14260d98aec840b323410243098a120c22370c1971469093e3ae905304ea093a36ecf5b0f751a5e2dd869685d3026c17446c18862339234ed0610465175606685da8aef03341f043fb8b6616e449443dd84461f5202ecbc117b2114c02e837b17a2))) (q (q (ReplayFast.packedGroup 6 0x24dc0eac3c3007d01ce3318e430d220bec01f807303aa259449e845d21da25220eac0730cc6390c34880f303aa274c8778a3e83ab1a4440689d506fe0b7c01f82fb0d22258482c89d082c712ac1ba40fd88ba13c4228849a811b13ec07e916080e70d741a6901880930efc01fc21302c600fc024837f05fa16340b98a58809302340b18213007e19d4557403f811a058c01f804902d601cc35c866106aa440c0ea837f07922a9217ec379153107561e48a9e80e702340b1803f006a012422b8067042617742fd86430d960d241af807305fa0d540ea8aaf15560dec19e87bf07062a420eac03f02c6019c109837f06f22ad40ea8a99067a0e0e065896286ab29fc1bf8a8685fb14a44db4073857a2914359807304aa441408c416b8ce226420b1c213011a012420b841514e229a42ac837d14c602540b185fb0ce610240aa858d016202d44c1804504aa19720b1c04914e20234534837d14c602542ac8213082e10540b5840902aa163405880b51306058c02282550d62269c30286b282d729c40468a6906fa298c10986770d5e058c2c681731495058e02486612206299c0038a71011a29a401f898302c60f2453041638832013c50b835514da119421286cd057a269c17e8a2e807f084c36d808d0092105c20a841b14e229a44a8855906fa298c04a83830d4a1bec12a8a6102aa00fc20489830ce619e400386050d221acc4e48ecf134d00fe20b841502aa058c0b5840907e219cc2e086610932440c01f8a668837084c046841b155e25842e489910ceb0dec548858d02e6294a2e4c08d155e084c024803906f62a4404a83830d4a095453f85c9155620344e886910ca618143598f0d136d106e20d837f12d20dfc10986750d162ad233ac03d009200e41bf85c91ec22a1a338c37f132d14a61bf89be88370dfc4cb82ad12d1084e04685290426023420d8a7114d2260c33883bb14cd19c60248559082e105488186650cea10240aa86e0883719c401a804906f60dfc54883ed14fe0d7c17d8e5b083519c64cb867107762a92338c049006a3a0c1af868e842719c40338075011a1af45388a2f01362814109862d14d9084e20a84e50426228235ec0490d721a3c1bd837f15220fb453f468f955e2a1c1bc868e8d730d7c17d8e5b123d19c604685298a5203cc32cc96106fe25a2294c0f312a1126604a80930ce1023624c808d02ee292a046c08d09320f044c18049008a269c5388417076e1aac533408d89320f044c18049082e0edc53391150cd619943028659149614a44f1808d14c63c4412a82630cbb1acc4d344998782197416f849907da1ae449b835f13091ae60248417076e1ae41ae835f12ca25a44ae91150d56198c49d8e4308be1a447b9893c8d730fb40248417150e1af435589ab008a29340bb90ae89330b7c32e8049082e1ae41bd895913120d7c1b18a79152a11cc1db8a8d0d5626bc22f833d0f7e032c527894709311ae616f865d051a012420b8997153225a41af8a87071e0f442ca8a15076e020455291150cd6199430286590d6602344df80c513e9197616f80490d723a0c36186bd07da19741e486c586f62a92361c0490d723a0c36183b713191b0e48f8643076e001c17d895c8d7b0edc53e46b9806a00e449b469f81022812348c419210d1a3e1f68a988d17107c521467193c60234531465d9d064422326c35d06c629fc32689608b930d7420d834d9cb60d321b9c35d0699012655e80490b922a741c383730832105449145c986f629d21b9c0490cba270c1b985cf08be1efc19e80cb1c7d0dce55c85c912d60d8c53a4049951601241b98ab906ba29d21b9ca8b009219744e1845f14ea0d7c4b58ac3148d01260248a7480bb112c104902a80930dcc4b5865d13861064079800300ba1a2c3218007069e39a41a6804913ae2ae410c86708d1700e4320c45306910dce32e89c3037e011453a845306f62a741bf837315621904788465d8cba286217dc41905f5197653a837b153a197422a844f07da2a2a343c081041a072a32ec5c912d5193683386a48b9329d41bd8a9d012a0dfc55885c914b9113e040803b08320834027835f03963abc1a743dd89ca113a1b9c09504be0dfc558837312d61a940798a8b000601741db8aa721fa199c32390191e1a2ae21b9ca1906fe2ac44fc804508a602547c486410162037479183dd15160e1c1b984698db209221eec0350832013c1af8469069e2ae432985cb0116275c1ee8a468c8300d40ba805d076e2a9c87e86670c8e0fb41a4835f15150c262cb830905c50cb6205832c89cf139c62146318a2a045402e462f825a1b9a1b8c3cd0a860dc2316c07501e6026c24e460b856e3aa22fec69f117d0c9619285fd00ba0adc00545fd85721cc22facb0517f233a401984591f5a073467086011cde1a8434742e980de22420cbc19705d1066e0cb819a837b065c0de45eb832e1c9a2f4c1970ec105a60cb816887d7065c1f5407d832e01f22f3c1970c15026e0cb809a81a3065c06845df832e179a2d1c197105d035e0cb80d687f3065c1fc45a1832e2d72180c1970601167e0cb87148723065c1c8428b832e0a2a2cdc1970e2516560cb8c0c8b03065c4294153832e054a083c197020d14260cb85088afb065c3b8457b832e1a1a255c19709550dc60cb837084e3065c1384557832e2f1a2aac1971201) (ReplayFast.packedGroup 6 0xc6c18e807701b205042d48e93085a075c00a8251147216a404382090e0a44cc75a8a6b1e522be479a88df00da030a0a0c33706361b4c33f40d9863a231c73d863d0d0a3d5446340a781b20e7204fc3a100ef01dc1e180770a36104407780a1014e06cc3918581013e0bb4178814f033a15f40a080191eea2fb40f784ea829f01dc04f82f105da02ac53d841101e601d48a9855721a1027e07781b300ee146c20887230b0214740558a7b01e601d40f1809f0d5201ec04084ae813f02ac53d80f300ea1a7203bc41101de028405380f3015606cc00490210636059c046807705063a947448f2308560e14825408d81e617aa03bc0ef082200242be81670636019481080a1014e03cc05581b300ea01dc21e842f088a409436f8f2303c616841fc85ed064a1c2203bc41100120c6c03280ef015606cc2a981550b020c9403b8ce9199a2fe45bf8459006e077a03bc08120f101960b9806480bb362c61182b91a59011e0408865052e239a01fc54707a21654209401d803a003401f808d19fe02042528077187a011c22a807513ba2d0c10681cb0bf61984270830f0aa611cc1e883c91b9a027c0b18dd91b32012402e90111e7a32fc0a78bbb0416322a0b1c72f1fde34ea04fc00d06250076006803f011a33fc04084f1094a01dc61e804708aa01d44ee8b43041a072c2fd861109c20c3c2a984ef0db60054044801d004a024c1e4895f197e0f3c11d8239079a0bcc1348551191643b43e784e31c9902361be803e80ef173c3df82a308be027a01fc00d08e633ec03b8c39007e07fc1068afd059101de2408e310546126a01fc03f001a33ec040847307a201d42708047061e32f402e802880d3117423e844680bb141c024c1670bd1011e019803705920ef4367403f801a37142a98559037a372a006c4f106160e1c00e83cf02c5001601f800d08ba00142398047092a012403a84f109de29c453486db08fa111c1be8a63079e12aa023c049001a001401f845d08e6125403a86db03aa13c4277847d088e011c5cb8547061638940098246808f0034002803f08ba11cc24a8075082e1054254892510321f0c0378658800b001401f8047077e29fa023c005150e0dfc530400d800a01a45308047000a01a44d58a8300ba0d8c03b89850776003203bc00500d22a0c02e8077042d01a60348a3f02d601241e4808d00d20174033804708320d8c108818903022a441bd8aae8303106420b81810d96190c2e08661074e0e94007842706da28da0c4c387225608bc447418186f22a320b5c3c9011a0174023803f137626cc03b83c312dd0236517806980ba011c01f806914da269c1e1898303aa299c87e866b0c0a05aa034c04900d200fc1e1805d03aa060403b808c830301741b1804713661c74506405d808e01740c4818113ba084c0028217807e0ee453e4213800a00fc4ee89ab01e643bc1e189cb130a281c87e901b06210626002894913ba28ca0c0c0490cb10176002895113ba2982023c047145e011c0028a3300ba019c0c08363008e00fc2308189046207720c4c03f08c201140df8417082a0f2423f806322562bac4924181800a0602034caab06fe2ad202ec00500ba2a0c4ee896480bb001402e806912aa24f4895895906f625a2034c05d042e00144e589d504e60dec4e6405d807e01a44c7805c80d3001450389dd12850176002805d13ce27d44a0827306f627aa02ec00500ba2a1c4ee896880bb09a40f0820908d6011c01f825309ca0dec30e86930536017406e8a3706fe0efc3264047807e2aa47f3894d00d2011c01f80451fd60ee40c489d300ee273a0c4c03f03122ad41df837f1555062603b8759141901de87f86ca80d301dc01f898f008a3fac53689c9140a278c53884e504d214f4225806f00d1011e01f898f008a3fac0238189132625c44bc8975132e11341b184e50ab501de022803f1fd601dc0238189132625c43ac89788313011c4c14077807e01147f28feb155201dc536803f131e01147f589c9140a278c1dc8e6b14ce183433490fc80ef07fc002807706c606065418ab506f60fb454a4077806201dc32586cb0692114c55a40778062174c03b804d138d05ae34f8e5c811b00fc20b86cb0c8638cc33083a7011a03dc4be8d59058a0b3c0b5407388ba38fa023c043007e000c02380f501de02ac1ed400d889a00d41a486450d2a192c30286430cc2162c20b81810312160c108871d1cba28341d383a5001a10942fc82930919001601f83b900e60014533835f042501ce0ea800500e626cc5338a0d08b6113c109c95d05be2a7c1bf8aa480e700140ea8a0d0102299c1a5803f037e01142308213151a2a941bf8a9f00e6097c4f782df12ba0bec32980070b961a4c0458a2d139e2a8c7f5824b813e0a8c12540738832105c20a8f1111c601cc46f4213800a07543628a6683ab0ee401f4005800a00fc0ea83c313050756002841921fa198c72186911392084c0ea8a6d01e6285c4a841d58d2227240ea8213807e11748768a2e83ab1a444e4841914da285c4a88ecf21de015a0b5c9fb12e101ce1ad817105ea0a2c04a86d8800b001432180070cc243f41094005807e105c03990fd074e0e94002842306920d7c0b583c3126d05ae0ea82df02d501ce3318e4300e6084e1b98691007e084c17e9059078625c217ec99313a603cc309421385f6)) (q (ReplayFast.packedGroup 6 0xaf427b87111f5a38dc1eb8ab2829f053c0b4837b1352346a0b4c9a91a21053e693837b1a3100fe01d83a3039a09542898510806b0a8c1df8b470782006c01a807d17fa301c01f837b180100fe5fe83ed051a0c145ff83810692190c5fc8007043a1baa01ac4ef09e20a8c1df8b470782006c2498491007e0fb41468381029e05a45b48abf009e00d40bd41698922124c00d82a309e213bc01f814f051a0e041f683bf168e0edc01c817502d2311c572804f02f70d7c1a48643000e0d3a0b4c08102d226a20bac03909ce0d24321800706a243b4614416980720a341f68b4700ea1b6c27086650cce19a434d86470692139c61a84f702d230b4289826102ee02545f883df094e0f342608553082605ae1b7821a82d30cec03a86db09c20d7c56e80950a2609840bb83df15aa3ad480883cd0376129c2fb84c108da154c56984130a4e1f820a7c07507da0a341c581ff012a0f7c1e68c37070210e451883d317de3ad42ca865720221f845f0403f810213bc27882a3077e2d1c1db83c10926124403a86db09c200fc5b38c3b1886310461c84f701f612941d486650d3613042a98c2b0a2609840bb89d90cd900fe15184ef09e20efc5a383b70782006c2498491029e0dec5718c5118b22dac018828d00ea1b6c4d486670c8e0d241af8c45071e0f3c1e68243007d053e14682a3077e2d1c1e0801b16de00e40a786670c8e0d2461a816387a20e3c2ca828d071e0f4427784f100ea1b6c1e781b5079a090c1f1819c829f0f041518b6f076e31741df89a918cd05165648b4113522d2209fc037148a180c2f085fb0cc20af47d6911507fe38da090ca0b148903b6029857c8037006c03a8b8c803701d483d805300aa0b7c2778aff007a006c278821f044e089482e88bf01da15f41328651062503b603a898681c32d5c1af8de881b701d4081849321da124403a8043024206d406d8075202207f426989771611036e02181ef026639342658bde81b30bb42cf8b60813f036404f83bf068606f204fc07520ce027c86940d9883e036a060c299217901ce28e8072814f385c485407380e606340c7824880e7140404181c501de1bfc083858106060b442a2819d060e029c039813f1d49029e580880a80e703bc37f8501060601d4178822d00e6369a041c083014e140451181330491029e28082b11ff241942648083802a020c18c80b48107140400a903280ef0304795406584ce101426d4015814e020c032801500ee0bc406c831b01c203b4360880b0d0644cc0159081032228e2076c0150106166c06c40e18f1e166c2e840d9802a020c178806500ee03643c785d101b7117438c40d981060bc4405806500ee212438b404b99aa301c15b8b88800b00140254093800a1a32041c08301b63ca2041c01500ca29ec06c8077073e005406c80db00ee06c43ae863d01da020c032850f01c243844b384810a4205041f4884901260ee417689a111860d640a2907b11fd038649487c901c220720a0c56d0ace0f32076c0db01b201dc0d880650eba18f43428f551652239c24388d681b7019406c807711b2020400a87cd0a1e036c7aa86810d6e14c43ce80e30ff5036e0408bda81b3005428d851d010601dc0d880650db600ac240849108f6148406c808109161afa06cc07700ca036457c8a6b12f6069c59440d9810600ac15180830b760054015849100ee1b6c03480d9039e0bb206cc0d900ee1b6c00a80830056146c28e849108f616ec208870106860194114819102ce05bc70e83d303390366041802b0822107c11b40a780ca29ec00a40978466268c1164083812e020c237801508ba16642c9859d0712134204bc097002a020c22e806502be01dc1f9840f0ae229ec0ba89c1014e3b0c1f48a890de61f4c1ec40a780ca005403b86db1f1612b4812849f09b5020e041809780ee1b6c00a84d909aa280a041c065002a29ec03b90c900ca057c00a807701060fcc2078571078a1f4c7c581691d8629ec0cd86f307d20f62041c01500ee3b2c554816702de020c04b8c7881073b2c0b78167002a2aa403b80a7045a020c0d740a780ee3b2c04fc16702de025e1f8907a810708b486884cb01b501f603e80ed17f901f601d8037170501960bc80770106027a00ac09f0b76005403b86db00ca1b940e48aa080cb16ec39d8e4509e50056032807d002a16ec24e4015863a0cdc00a807d05e2025c2b98541010e0c6c8128190812f05dc19b407d866e005403e85bb1d12025c04084310865025e19b816702de0c7418d801500fa15bc74485bb010201dc75d8ff3204a383c21a843d012e029c2c040978b52025c13781fb0afa0b543a54097841201ea03ec077002a0cdc0bb8097063a0c6c0b780d9029e3a9c2b9808102820bdc753808100fa070c3b68706829f00540408097063a3a9c03b8337063605bc0bb80d90e1205062d482cf0df103667538081041240842b984f30a6e150c17b827901b216a437c829d0bbe02ec0a0889b1142222c4ab88768283020453786350c5605047f08788828305ec73b887281b321f4442817b10d9025e04b8e45066d025e00a8081066e0c6c18e84e909e644642a1854101b2082404b82791d4e16a4441887d1102255c43640978b2e093404b827c81b30c7419b831b00ee05bc0b3902504b207d200ac31d002a01dc72080c38f360a544324015866e) (ReplayFast.packedGroup 6 0x2d3c1af8de28017002c0ff80071c9200fc006c007006a006c24984910d9e2b3c04a838709e20032005c1ff000e0e8c30086a10c06178401a801b1c92002c0278379006204fc0418d4b07922c62041c67b080e1d12027c3a30c021a8430185e10bf6188401d8e051a9e19ec22187450502182c0cf85a70be500c65af83ed1bfd00361e7857a8017044c0038035092612440ff83c71c92043c337850b099a003400582bd0da60ac46dd8d9109e20c02006c007006a006c1e4812306f201d436d80350dca006c1d68bc50f8a01bc27884ab16a5002e00381ff1c9200d408983c70746180c2f080750db61b9400d811907920eb44968122800f001c044800b001a13c46b6821d191e377c1518c412272044c01a8493092201d436d8555088e2f141e684ab096237241058cc2805f005405a400d800e0a8c0058c41006e00d46eb804f022607fc00783b90da234fc4818dd11fba17ec30186610bc2266c1fe811c801707fc248804f001600340038037005e007410e849300ea1b6c7b583b2803b01d436d84e10aa6280c250830e801f00d4397808306850036005802f043a022489c804f000e00d4151801b092612440ff80750db6138461e8adf0c2a2f8401880951e2613c400e806908fa30dc25084b317de022c12b81e50c1a003c2f08669049e01bc1dc80db022e108c203800c81b730f47f18c3a801700bc10e80892272013c0038113006a0a8c00d849309222d1c0058c3d15be18546218be10ab213c400e8c370aaa003603a86db09c2111c76884a117de1304728808a80170a8c5a3802f043a0224027800703fe426c2fd8e33001644e408980350546006c24984910e1a0af46ec8b4919220df46e584f1003a10a46e08ed101163312005c00703fe0a8c5a3804f2136180435085fb1c6606dc017821d011200d400d807509c2036c07884b70016322c6ec8d99001a022c51381e704b632fc13382c509f2098469d89c10569003601a801d1b79002e25b82a3168e08740278007006a07fc2ac800d080e3244327801d001e03ec07c8dc103ca374c00589e1198903c600381ff05462d1c027909b0c021a8401b802f043a022489c8493092201d436d84e1061e109c25084a5094e14646e58cc5012a3c4c74088e504c205242a3865109e217f2017c04f000e00d415181ff09c200bc5a38d69183a35bc2ac803721360af41878601084e171a06dc0371692036c5a1402f811244e402782a3092207fc03a86db09c206f42a985bb039200540348247094200bc1878c1c8113013c0038113006a0a8c0ff84e119fe2ff4681807d08aa072c2fd866101e202240038113054601f46818bfd009e00d40ff807509c2154c00a8343061e141c2538c9a811333fc1dc80890e5e33f44d88cd081e32ff422a811300fa072c30086a11a0a03c406dc5590d9a109c187408997fa044c1dc872f05222bc2027c0350546124c12a808105ba340c02790ed19b5013e67f88e50c1d001e1518075009e001c12a808105ba2e0c021906a809f0a8c01f8b66801b15646cf4007807e2efc00d803f159200cc01a86cf092607fc22a81cb051a00342fd8381176e001c02790ed1735013e5ba846d0af100fe151801b00ea1b6c06d80cb02061e1486680d91e7900d602783c1007e00d41df8bbf00362b2401981ff05462d1c03a817503962ea42fd8e331706138414684ef09e2124c24886db02c6144c1308177176e2de475a9011094e022c1878b750aa607f420985470a4e0f32027c03f00ea013c12a80810a2633aa027c035006e13840ff83b7077e00fc14684ef0926124403a86db029e377c0278dcb02c612941c9830f0402154c20981771b3d013e01f83b7077e053c6e980fb0682377c0ff803509c2006c15183c1006e2d1c0e585fb0cc2051414681b709de13c4249849100ea1b6c1f6838b1b82013c2df808907be0f340bd83d706de06041d5414f89c207fc15183b7077e00d401f828d006e2d1c0e586030bc217ec3308169029e0e2c6e884ef09e2124c03a86db02d5053e01f83b71ba200d40ff84e1051a13bc249849100ea1b6c6e184a5061e154c6cb816302ee0e4c0ca84be807f006c1e0803f03fe00d403a81751c92053c1f68acf051a0e2c01d84ef09e2124c36d84e102d702541ef83cd02d605ea0a7c1ff006a01d41e0803f02ea006c0b1814e82eb09542898050829f39240a7837b159d053e565835f178500fe01a83bf076e0f04151801b03fe01d401f80811c92053c0ba816316be0dec6f3835f16a905d600d83b7077e00d401d81ff00ea0a8c1e0803f0102392414683a3029e05d42fd866109de13c424984910db613841f6838b16be02541ef83cd02f60f5c1b78711030313d4223417b812a07fc1bb84a1061e154c20983d30b2905d65ac8e0306be0dec6f583871bed053e01a81ff00ea006c15183c1076e0efc01f8081051a13bc2788493029e058e0b1828c829f00ec1d185fb0cc2180c2f081691c92053c0ba835f169a0dec5ab41759bd20dec6f0414f80760e8c2fd86610c0617840b48e4900ea1b6c270814f06be37a404a83df079a05ac74084a1061e154c3ab8da0829f00ec1d185fb0cc2180c2f0816900ea1b6c2708b57012a0f7c1e6821b09420d6c18785530eae2cd201fc03b168e00fc2fd86030cc217843248349051a053c1c38ae102d2341c1af8b0c82d3)))) (q (q (q (ReplayFast.packedGroup 6 0x44ac6c1837b1b2103de040801f21e207fc84d86010d4217ec33087470bca046423a81fd04ce03dc0f08481057a046c0868121020e3924695810f133e359a090cb17021e26a4592410d888626f48048744820f020407b82bd0236426c2ff861f03c21204037829b0b6e04840838d67021e34ac22186071379041e07b864f02aa00dc1af8107021a09244bb41079ae244ac6bd837b1b0d017e03b8bf919d229142fd866100be43a44d483c919c1017e37c872a806f00dc02f8475026607ea01bc1071236048c0f48007006e017c09381e1038212040958523059a189435a812d20b614cc48c412d9236120431488128257243c00389110b5e203c093812d0dce1ecc7a7890c8247086400381ff101a04fc01b85c5024601dc083805f031e064c23a81c108ee0b1409582d90dce1ee45828ccd17f22c3c6744037826200dc043c007010d00de406847500be04c400381fb05b20b1401780750246041c2e28b0500ee333407c8bf9006e020c67480ed102226f2098c133101a0f4408385c503c2120448d81310102339c87484bd122904c63f788c91cae22f2091c1c10b8a017c07f83c100861c2c016410782460b6423a818f0332041c158842f01b5048e09882190b8a04fc19280ff024504fe23a80828247048c1924131929e1714098847500be07ec16c904f064904c623a8e6500be07ec16c812b0b8a0f0c091cf571c210196032827a823b05940b6819c823300e401b8c52822f10d421680da81fb16cc2d6893481e3001c17840ed8eda43ea071c6db0fda286c808401b87ea006c44f40e182561b9a06dc49b000e1252063c075086e3b642ea40c381022c12045c15303f501de5cd8ba500ee031c0458897158a2e8c1b186410c8a1a545bf8a2d0185031e0458ac506f62e7c5bf80db16c6117c125808b158a0dec5cf80c716fe025419540db810208340638e4881170b7c04540c786be030e1f68b9c81172e845cd837f174902262398083a226001c78a407786f62e7a034c00701f9011e0bf8585058d00be01780751c82011a017c02f0102031c034878110d21f7407180c280d3031c03480770912020414a876921261e5a03bc081065d01a614a879e80930f4402440558aca15ac1e64053893a348a027ce351a05013639b8b8f0f1900ee003822c806311bc03a80f501de00ec0af80ab0152028c14684dd00620e1409c804d0e1e33e42af404d80760a3426e83ae806300ec0af828d09ba11bc05180a9015603d47c480310b261674079807516f6026c82588d5128e05843778f1700520d1413f8390807701d424e803b006203cc04d894719b1012e66c803f81a21be201dc0311c4e03cc31680750ac2342c24e81ff01ba33748748b051316336a01ac4d5051900c603a88f8803b04c4317401b88022262008d01100aa03b2007c0530725003647d80770f79002e0ed8c1c800f002c0de8075002a441c003800f00760034005849103fe0072007c2a3001e001c006803506fe308a007c00b001e0874003800d08a600d4151849100ea1b6c1bf84ef18062f8c60984f1037a02040dc83b900d202241f38c5b09421a641e784fb04b63122006c00b006a0a8c00d849100ea1b6c277800d180e309c30a821d012a3c4c27881bd00d20f9c1e78c35049d00362778011007e002c00380350546006c0ff800f167e012c1bc80811c92003415b8b191a8e13c40de8387079e0dc2008c08b0106002c027800f043a00c400381ff1c92002c1dc83a30bf6198401d803f067600d400d800d01c20a341c380db1926353c6fd8b5b1c02013407c899b06d6004206dc45b06f2351c06d8df481c3116c0918b1901c2036e07c899b07fa193a045c03103fe001c04183a30bfe1a6c22d800b092213bc04481bc8107022c00d82a3000e013c10e800b006a124403a86db09e213bc034837f0c2a2b9c04a84ab079e31241af80828117013c10e800b006a0a8c00d849100ea1b6c6038be72272185404a8f1309e201a425584b317ea09a41e78c3511e5013e02782a3184e013c01a82a318460dfc003404f800e013c1bf801b019600d40458ae9070e0c4a045c007006207fc724801b019d013e01a8d89007e00c40ff80070036032c01a837b1c92013c295912b1795013e00381ff0062013c89c800b0922116c1d185ff0d36022401a8493077236142fd86610e6a13d428f408980ea1b6c270808a809f006c0658007006a0a8c027808919c5022e2a985bb00d212842604089800e006c0ff837f01a644ac6868e48809f022460140318102002c00380350546124403a86db09e213bc0348031011207fc1518035000e002c24880750db613bc27880690062006c04540318102135c68f84b306f6344a005c007006a0a8c00d81ff00ea002c040803109ae300c68f8d2119e240545c282bd13b60dec39e900d1a2500c60058007003607fc03a8031009e022e040825513b60dfc0698d0d0e7e0c2a027c49109260a8c00584f109de020412a80750db6013c2d486f913820b4c60b84e2809f01d408140318016020400382a30111002e15180070016013c0449139006a00c2044c37f180d020e1958c02809f0a8c0058035180644e4018c493092201d436d861509e200fc2aa8447178a12aa005c03f006a0f1c00381ff001639241bf837b006a006c249849100ea1b6c27884ef0946111c1e483cb0956) (ReplayFast.packedGroup 6 0x246414f892e80bf020401340599c82020403a8931024e047c48384c31f31011e03a8f350216011c0a5814300b2009c47440598b0e1572023c07500b2027c07b805f0356011a085c0751e6a12e404f81428207016c04d40f198ea247206fc37f1dc90366720881281a712ac02740c980321b9a04fc07500ba0432049c075064d022e37180750a1902260ee826480c7010c1ed405b8112020c237843b022e0efc02d80750e820ee422e916915ee064c0ec8e8080b70e84078808308ea027a00bc37f164d002e23a80db00160874178400b801610b40698007002e07a41308eb51d160c4c04580311e45005e0058261002e018c049401780b6034c10f800703fe117c217855304aa0aac37c90e90bea005c40140638192002c13080d3006e018c217842d075e03d412480ef0b02409c401812a8193016c01b806302f208dc049824906260f941e3409380b6034c003806308be10bc3dc832501920aba02dc0370016018c217847515b20f0476b82e303fa016c04940d3893a002c0bc826100ea40441868f328193001c21780171c99022e2b78569020a0e6c75a87e08017117c045821d085a018c1328a7703d207ac00383a10382123c00586e68117117c132842d00c629dc13790cd00121c6c217847502f2034c06480f501521604057840b01150326004871b085e11d4082897703f60acc06440d381a603c41d040d388be09940bc8fe90bd5032601b82e280c711d406483191c2a00242168f17026a07047ac83a101ea03bc0548385204e05340319168802f07bc0e082d905b6034c00b86e70741034e159810b04920e82064c545063215d204fc09f019503060608007101603c406540c180ea005405a8475010604d4003801509de16ec03a901112ee07ec27180f11c99013e06480d3009d02ce1d088a1003602cc41485b90182062a059c0b31e522282060c71f110902e6060877c814301d41b388090abd024e08e875080a7099c20286ed0281006e050801500a602e4200878d035a220c00d858501b1006e05c83f30142014c200801b0742037c2d6878d035a039c751863501263cfc290852310ea221c2698faf075a04cc1ea81470d4e11fc89340df8b1202e4200888300a61e340d680d9984a039a05cce411149014e050805301661b5a029c0a1080202cc073807511222284590848300a502ce055802e81431f6c1f980a1016623ac3f280b90f1a036445082991e5e18f42ec82e901c903663f2854301b2080c0738319110616cc4448115040903662a18203063e0eb47e940b98fca067c03a88a1017200bc797863d0be2036409c8ffd02ad03661d681d88173039c03a88a10b6e1f940cf88910906137c387828d1d6a08d411e888902760cd4743848a8167209c050c3f3080620942a187d10356039c2d880b31052304434086550d6e208c2f180a113ca0dfc4108365075a433a059c0e70dea397c10189810a1e050429080b902f9028641480e70bc60b82047c1730032023c1e181030142037c2f5408f814a05cc00c80d8810f2b04699407980ea02d40a2804500ea423409e8087002a38bc0eb842f04da270483580b3128a023c12e90570afa01e409f414580ea011409e906b13822514091ce41024504fe38190651e8a0b44118413d810e01d42c985ee80bf04f402f40fd8a9a2ed203cc0f31719004e00981f2806716dc07e401180f20042012c0330d0d005e0128016827b017447a413183fe00ba096c395112504ae03a8acc824f0a244594123810215fa04ec4ab01390486269884e8237010c1f540e791460484093812b10d20c6407388a7024604b4144887904d63f3c08d82f102163c6c5cc412d81ce048c41581a50eba18f43428f548257048c415840301ce14d44538123105606940958689083904ae31f9028824f2234091882b0276039c29a840302360562073c123105601d43c885b9024e039c2dc80750f22048c41585450632080c205889d027a3c3a093c6d51119039e03a8791024620ac201802f034a049c77580e6824f048c41581850e65048e00a8121a16a22aa08dc7e9115220aa076c0ed102221fa08ccbfd15ae0d8c602410f800e08ca086c0810e590426084810d04c22c72086c0cb08ea001c03a9011061a07e2084c007005e2c12083ca651add001615d800480b3020447687cd00b222e207bc07500b2131a066c0810fe643e446d808111ae3e7446e40c5805e0bb4461805d073102e676e852e80bf020483b87fa80bb00bc0af913501e6017410e821518f10176017815f1f323c8c89a81e103da016402f80b9010601d48948081018a00541968ed700b90316040801502be0f3c02ec10917d629cc500885b04e20dfc02e405f80b20054079802f02be0314791405981ee057c0178059226a07ac0f080cd0d76041c03a80810a12158c02f88b70c2e23c2083c15f005e3e6489a81e1064103de04080590ffa148c0af802f226a07ac0f080cd0d7614243ff856310ce18e431e86270be20b340c18fcd0ff10316062823280b302040af802f1f3223440af802f1f3202043f881a91cce18f43428f55119d003e02c800e81bb09dc127405f91ce42c4477401f9c823a6a005c13f003e1d1c2f290f103fe017c040800701ee30740058c5f0f5203741d0400b8e8e44ac00540f7803e1d1c2f290f103fe017c0408077072e03dc6b78e491af2)) (q (ReplayFast.packedGroup 6 0x169400481ad067218f42ec800701d2019c63c404f8f7a1ed428a85390db900fe03a803e8093029c087403f80120fec01f404780122a0419881ad0f810106794892a807f3ca4006c009001900e600283a0806b01245854033800a0d841318079006612140028bdc8067098c00280450a26423418940199b3636dc05b837f1b6600641f68032803300146798db706fe36cc05b8095076a01440408019006a36e200cc019100a30c201ac00519e636dc1bf8db3016e02541da80510072114c1a4864b0c0a00fc00a8034807f434c0588b39008a0094618403586a61ca200ccdb7000a0d840018051008a143c05b837f012a36cc058817107be3ec400c8087081a0ddc04c843d0b010066002809501620554028845700320a341c3838b0b2a1b7c01983f70e7234cc07d90051b5d00ce16f8420806301d40428033006201e2019c075010a001c02b403180ea001c7ea804100fe3d2c1db82630fc500860038ef8803f001c899401d800e08c2004c005003e00740048295185d007e72087bc803b1e2c1d08009849e001c269800900560332004c24f047e093c003826d1faa1b6c26982a51c82197c79c823d032a066406a8f36800b0074002859d0b2200242a48117079e0f4c2ce811b049204ac8138bc4800b001401f80350042007c021812501fe132200fc03f000a00cc00e859d0012007c07982f1004201dc79d80a11cda33a466d8ce1078e247c321866122ce4452002c01f015600c40798035013601d40238077000a35ac0838cdb1ada139440a403181e600742cb8591006a026c1108031040e007c0e9850505b6140c2bb8ffe800b00c400f803501e6026c023807704c635846af8b1d1a5235741b18004808f00c400f81d1024a040407f8248806b00c400e859d0b22002428b4031803a03cc04b8009007e03cc00e803509fa00c4364850f21b214844d280e6807f02ac00f403588c600742ce801f01e601d417881e300423cec03d801f01522fdc068803f014201da010c009064603cc03a85eb00423362019c3cb003900c61788eab012d008637b8058803b0084018843d01ea03bc004801f015600741918261085a0194220854d0c661b9c0198075062616f4255402185da002400f80ab003a0c8c0188441014602a436f824905fe0084057403380120c8c0798413105a05442f386fd00c2212a018c01f003a00240558323014602a4018841302a210fc2344031803e00741308263001202ac19180ef01ea03cc03a80311d021bc417685a300420704173804f08f2040c86840218012007c055801d064603bc07a80a3015203cc36f85a304921324275814d13720082018c01f02a210fc2a78249006216d200ec01d006a011c00c801f014602a4004807505da0efc2de86df005200cc1244047806a0efc3f14035803e028c0048075008e1f8c49983df1f1200d2023c01f0152006405180f3032e1b7c12480ef015603d40318009008e0fcc3e583c702a20f940144047803e02a400c80a301e6065c36f82490272026c00f80ef015603d4031805121b2002403a8f5310a23e1c31e85f102ba215441384b9052e33d200ec00906a610f421680ef003a176c21a80f3008e026c06d8230808f10b400f80ef015603d4031808909660144050825c803b007c051800900ea00741328245095a09047af80358b7a0f3200ec01d087a10b421a801f01de02ac07a80a301520024079807503ba026c1f08385032616f401a84ab086a0f3407e854b0612054c0fe401d86a6002600e82ed0a5a00241df801f003a0f0c02a801505e20bb4023805b00e603cc0298141042a0b540f780c90de603bc07a846709da04b202ac01d00120bc4176859d00a607c40e08593008e280c1df80d280a7007c00e82f105da002402d807301e60b9c11681bf0061011e00e82f105da0024039801f0a3614742bb83af008e050402a801900620b9c10a81f104ca280c2598028808f2adc00ec00900ea0074023851d00a611c424b4053808e01d400e805308f2002428e821b0b3a03cc1e7828d059645a41b780dc80a708dc1df8008808f002402386bb00a61bb402a4053846e011c00e800901e601d428e8053018e01640ee868280b33e940594047803a007c3928009008e015402c8236808f007400f87250012011c02cc0a1078601da023cf8922d50076004805b008e007c07988d5001208c41198461003a44ac574838d06ae3eec501825f096900767e2801d003d011e004801f0e4a011c03b8591003e03cc2cb822109fa167446a8075051a020c11882330a5a11842bb8447202e45a4165836f049e0ca4888404787860026720808d001100c609780e08013011c004801500ea0c4c1469111006245a449983cf04e100c60798031071a0b2a023c0090226011c20584ce808f002400a80f30bd603cc03a8e911d020e1c21a842d222212541654009811a002403b4033813a2d1200fc047003e00cc004c3c101a20022019c05d00ee0164019801f00ea00546738cdb10a212f41bf85b7118e1fe438f856280bb011c046405980663ca2023c04700660efc11b4047851a0bb400f8073006614b4632851d077e070428d86ef028201aa00fc01f00670174049401f803e339c03a801f1d36037c66d401f81e601d42f5850f008e007c04080f30bd6143c17682f100ea016402f8033066618dc35184bb1036) (ReplayFast.packedGroup 5 0x13144d682f1045a1b8403e81ff04aa026404a8b0b124e046457487cf0792072c16282d7059e17ec3108661011205041df80470f960e52044c92103460a844d48cd280e70bc40038038809f0a9c52f40498092009c01c404980e600f417886e100ea098c04c80950646022410e808d09c209b489c801f18f2035c2a783150b4a1f2c09c8049045609d406c40498092013c72080a68093332441e8f3f0091013e29f8e41009e3cfc41c408d8b56024c05180a1012e1e540464089807608b402d85ab0126028c05080970c620222039c07b00e63dac2654005800a03b2055c00501c50136002804c815300140fb40a7800a201a051c0050171000e00280028083010408840a1800a186a04fc0050ecd02760028360813700142e14099800a141a04bc0050f7102560029010812700143b9408d800a1f1a044c0051211021e0028512810b00148334081800a25da03fc0410dbd01ee00280b080eb001405a4073800a06d2036c0050f4d00b6020802c80d700143c14069800a1dda033c0050f110196020844680c700143bc4061800a1e9202fc0050f45017600287b080b300143d54057800a1dd202ac0050ed5014e00287ae80a300143c9404f800a1dea024c0050efd011e0208fd3045a0c8c2a1856d1442147428d82e51085010600286da807f001481d8031074100660238019007e2b7459d8b07165e0f74024403f963a001401f836115f500fe0208af3007e2cec0238019160e13941348b2f05d601261bd8b3107da2cca020c005042a1d6c597804115f500fe023803f0411011e01c8047000e2c1c0178b2f219a2cec08b8add000a0dfc1bd8b3716660f7c80583b51d0201a459a805107ae1aac59e4047929e088c58e403f807e07fc0028b2f160e04c4020825f15f5010659d823506fe2cdc1bd810502522cca01fc01915ba083c583402781821a5a005ce5f001609b2011c075018a048a00fc007009100360008009000a0d1c00f876511221ef440b806d001a175c31d8330803f00041a38891000a1ef440b806d001200544959165030e04da006c00901c900060048f29003e005449583fb001201d43de81ad067218e431189290042071c489851505860afc07c83fb001201d43de81ad067218f42ec89290e9e1d340ff800d01ca3cac00080bb017a02fc304836901e2008a00fc847004e0bbc1fd8075003e0032013c3fb001201d43de81ad0672068431e402180ea002401f801f0042011c31e82ef1dca1ef40d08846804300fc00f80090082002401080271251008601f80210b1e169403a8009009e06b419c86390c4e014c05d81870c120da40f08fc1004e2472029c03f0042))) (q (q (ReplayFast.packedGroup 4 0x1c165401f89c23d4c1154019803e418a00bcb1f1656005c019801900562c7c131837f010e2c9a015c0c3163e01dc015801715b62c7c1df8b2d100a0dec591912b059600dc14680390716165408440338136429a015c0cb0071008626a84b48037023c370401580ae01c43f5401390ae3024021801317bd002e005828700160a1419f865a8017006c02c801b0cb6002c00a805d018200ac85f8eca802b006c0298009002a1224363805e80370a5400ac009001601ac40587df00de0062005c08b00160a14017801b00160c5c00a82f1052a0174036805305f21d0c030401b80160a5400d802100a600cc02e85150b4e363431c86b7006a0fbc030403580a601742d38d8d0c720bc43118055022a217c1604033804e196a010c2850015006e005828500c5002e005802f0042005418b801a8043207c14380688037027c01980210a76039c28a801b0c31002e178865b01ce00bc02685b11016027c0ad81151b5a00cc03b83f30786002c065403390f60a1c028402190de0a1c033401f84ca00461788035004200e4019828d00e6059c047816f05da004400f802321a200ec05680a50afa13fc02083b1005900d601c800d00e60084008803516160d5c146404780fe0bb2008c0110d59008603a826305e2011c0108038808f01d4131804900e6) (ReplayFast.packedGroup 3 0x36736800c800f001400b400380263842000c0010006001c00d810e800f0ab4000c0010022021401f8031003226b401e802d000e09b414680a9001e3d6c50f4011927e0006003801d003e00442928000803f043c03c826319b100760038001003a007c0088420803f0074011828d00220e1c1c7801f015a029401480470b29007e1468387003a0044014800704da009c000828d003a0e1c0108045012a02041f983bf000e08b463c804f0dd2007a010c01100f602442e6828f1b2900761468001004e001c136801d021e01e404e804503a63ad40158387202e11fc401802100ca238433782a901d602ac05284128057)) (q (ReplayFast.packedGroup 2 0x11d4000800b005e134c02d904900120484130823d04be000c0034009802e032c000800b09a64124006805b04ce009c2708ee10012112422f800f18be35e4067820d004a17fc30f829b00de005421c867c801f00bc00580d504c208f40018004801b032c000800d001600bc1468eb500120984165912b1265) (ReplayFast.packedGroup 1 0x720004405800300020bc2001c0030196003423a8001002e3b84041845f00960012001c0cb001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25104 : (runProg 6 (evenMask 217) (s25104,get4 s25104 0) p25104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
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
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h28 h30 h32 h38 h70 h76 h88 h90 h96 h98 h100 h102 h104 h108 h112 h118 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u107 := (R (R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112) u124 124)
  have u106 := (R (R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112) u124 124)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u107 (R u79 Z2446 79) 107) 127)
  have good : Claims4 f s25104 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4952 u76 76) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,(R (R Z6359 u30 30) u88 88),Z971,Z971⟩,⟨(R u38 Z2362 38),(R Z7207 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3493,(R Z7838 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R Z190 u100 100),(R Z5230 u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1185,Z6590,Z1185,Z1185⟩,⟨Z2647,(R Z7345 u30 30),Z2647,Z2647⟩,Z3760⟩,⟨⟨(R u65 Z437 65),(R Z5499 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1480,Z6790,Z1480,Z1480⟩,⟨(R u113 Z2947 113),(R (R Z7528 u88 88) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4190⟩,⟨⟨(R u15 Z730 15),(R Z6130 u98 98),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,(R (R Z7084 u30 30) u88 88),Z1977,Z1977⟩,⟨(R u63 Z3233 63),(R (R Z7665 u28 28) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4768⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5060,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1010,Z6414,Z1010,Z1010⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7230 u28 28),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3553⟩,⟨⟨(R u70 Z275 70),(R Z5307 u112 112),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1259,Z6662,Z1259,Z1259⟩,⟨Z2700,(R Z7411 u28 28),Z2700,Z2700⟩,Z3820⟩,⟨⟨(R u106 Z492 106),(R (R Z5668 u100 100) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6820 u28 28),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z3018,(R Z7563 u88 88),Z3018,Z3018⟩,Z4301⟩,⟨⟨(R u15 Z760 15),(R Z6186 u28 28),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R Z7114 u28 28),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨(R u127 Z3261 127),(R Z7699 u30 30),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4798⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5110 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1053,(R (R Z6486 u28 28) u118 118),Z1053,Z1053⟩,⟨(R u113 Z2536 113),(R (R Z7255 u98 98) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3620⟩,⟨⟨(R u15 Z308 15),(R (R Z5330 u90 90) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6734 u88 88),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2775,(R Z7450 u98 98),Z2775,Z2775⟩,Z3868⟩,⟨⟨(R u79 Z645 79),Z5971,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6842 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3152 127),(R Z7596 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4460⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6230,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z7136 u98 98),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3318,(R Z7740 u98 98),Z3318,Z3318⟩,(R (R Z4866 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5198 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u70 Z1110 70),(R Z6535 u98 98),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u113 Z2576 113),(R Z7288 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3697⟩,⟨⟨(R Z374 u6 6),Z5396,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1389,Z6755,Z1389,Z1389⟩,⟨Z2859,(R (R Z7506 u28 28) u88 88),Z2859,Z2859⟩,(R Z4064 u76 76)⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z6015,(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨Z1828,(R Z7039 u88 88),Z1828,Z1828⟩,⟨(R Z3201 u30 30),(R (R Z7642 u28 28) u30 30),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4724 u124 124)⟩,⟨⟨Z917,(R Z6310 u98 98),Z917,Z917⟩,⟨Z2330,(R Z7178 u98 98),Z2330,Z2330⟩,⟨Z3418,Z7770,Z3418,Z3418⟩,(R (R Z4923 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4963 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z977,(R Z6370 u88 88),Z977,Z977⟩,⟨(R Z2371 u42 42),(R Z7214 u88 88),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3500⟩,⟨⟨Z194,(R Z5254 u112 112),Z194,Z194⟩,⟨(R u32 Z1191 32),Z6598,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2667,(R Z7352 u30 30),Z2667,Z2667⟩,Z3764⟩,⟨⟨(R u65 Z447 65),(R Z5506 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1492,(R (R Z6796 u88 88) u98 98),Z1492,Z1492⟩,⟨(R u113 Z2956 113),(R Z7535 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4238 u112 112)⟩,⟨⟨(R u15 Z739 15),Z6139,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2006 104),(R (R Z7093 u88 88) u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3241 63),(R (R Z7683 u28 28) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4772⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5070,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1017 u88 88),Z6446,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u49 Z2524 49),(R Z7237 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3579⟩,⟨⟨(R u70 Z285 70),Z5311,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1277,Z6690,Z1277,Z1277⟩,⟨(R u49 Z2719 49),(R (R Z7423 u28 28) u30 30),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3832⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5784 u100 100) u112 112) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6826 u28 28),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 (R u107 Z3061 107) 127),(R (R Z7567 u28 28) u30 30),(R u127 (R u107 Z3061 107) 127),(R u127 (R u107 Z3061 107) 127)⟩,Z4322⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z6198,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z2107 u42 42) u43 43),(R (R Z7118 u30 30) u98 98),(R (R Z2107 u42 42) u43 43),(R (R Z2107 u42 42) u43 43)⟩,⟨(R u63 Z3266 63),(R Z7709 u30 30),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4803 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5156 u100 100),Z88,Z88⟩,⟨Z1063,(R (R Z6494 u30 30) u98 98),Z1063,Z1063⟩,⟨Z2541,Z7261,Z2541,Z2541⟩,Z3639⟩,⟨⟨(R u15 Z320 15),(R Z5337 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,(R Z6738 u98 98),Z1356,Z1356⟩,⟨(R u63 Z2826 63),(R Z7459 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3879⟩,⟨⟨(R u79 Z656 79),(R Z5983 u28 28),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u42 42),(R Z6847 u98 98),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 Z3163 127),Z7611,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4500 u112 112)⟩,⟨⟨Z885,(R Z6255 u98 98),Z885,Z885⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7144,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3325,(R (R Z7746 u98 98) u118 118),Z3325,Z3325⟩,(R (R Z4899 u112 112) u124 124)⟩⟩,⟨⟨⟨Z153,(R Z5206 u124 124),Z153,Z153⟩,⟨Z1130,(R Z6555 u98 98),Z1130,Z1130⟩,⟨(R u49 Z2597 49),(R Z7296 u30 30),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3704⟩,⟨⟨(R Z378 u40 40),(R (R Z5413 u112 112) u124 124),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6761,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2880 u40 40),(R (R Z7511 u28 28) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u70 Z706 70),(R Z6023 u118 118),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u38 Z1873 38),Z7044,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3213,(R (R Z7648 u28 28) u98 98),Z3213,Z3213⟩,(R Z4735 u76 76)⟩,⟨⟨Z948,Z6318,Z948,Z948⟩,⟨(R Z2342 u111 111),Z7187,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3437,(R Z7785 u118 118),Z3437,Z3437⟩,(R (R Z4935 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,(R Z6390 u88 88),Z986,Z986⟩,⟨(R u106 Z2393 106),Z7218,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3517⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5273 u100 100) u112 112),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1197 32),Z6615,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2680,(R Z7361 u98 98),Z2680,Z2680⟩,Z3774⟩,⟨⟨Z455,(R Z5518 u90 90),Z455,Z455⟩,⟨Z1496,(R Z6803 u88 88),Z1496,Z1496⟩,⟨Z2969,(R Z7540 u88 88),Z2969,Z2969⟩,Z4254⟩,⟨⟨(R u79 Z744 79),Z6155,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2013 104),(R Z7097 u98 98),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3249 127),(R (R Z7687 u28 28) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5074 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1021 u88 88),(R Z6458 u28 28),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u113 Z2528 113),(R Z7245 u30 30),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3595⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z5315,(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨(R Z1285 u90 90),Z6699,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2744 113),(R Z7436 u30 30),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3849⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z5870 u112 112),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R Z6830 u30 30),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7577 u28 28),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,Z4358⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z6210,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u107 (R u106 Z2113 106) 107),(R Z7125 u30 30),(R u107 (R u106 Z2113 106) 107),(R u107 (R u106 Z2113 106) 107)⟩,⟨(R u63 Z3270 63),(R (R Z7721 u30 30) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4812⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5187 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1074,(R Z6518 u30 30),Z1074,Z1074⟩,⟨(R u49 Z2546 49),Z7266,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3649⟩,⟨⟨(R u79 Z340 79),(R Z5350 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,Z6747,Z1370,Z1370⟩,⟨(R u127 Z2840 127),(R (R Z7491 u88 88) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3885⟩,⟨⟨(R u79 Z660 79),(R Z5991 u98 98),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,Z6860,Z1788,Z1788⟩,⟨Z3175,Z7629,Z3175,Z3175⟩,(R (R Z4576 u100 100) u112 112)⟩,⟨⟨Z902,Z6279,Z902,Z902⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7151,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3357,(R (R Z7757 u98 98) u118 118),Z3357,Z3357⟩,(R Z4904 u76 76)⟩⟩,⟨⟨⟨Z160,(R Z5212 u100 100),Z160,Z160⟩,⟨Z1168,(R (R Z6563 u98 98) u118 118),Z1168,Z1168⟩,⟨(R u113 Z2622 113),(R Z7317 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3739⟩,⟨⟨(R u70 Z390 70),(R Z5417 u124 124),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R Z6767 u28 28),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u104 Z2902 104),(R (R Z7518 u30 30) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u70 Z712 70),Z6107,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1918 u102 102),Z7052,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3222,(R Z7654 u28 28),Z3222,Z3222⟩,(R (R Z4747 u76 76) u112 112)⟩,⟨⟨Z952,Z6338,Z952,Z952⟩,⟨(R Z2347 u111 111),Z7193,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3456,(R Z7796 u118 118),Z3456,Z3456⟩,(R Z4939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5047 u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,(R Z6399 u88 88),Z1000,Z1000⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7226,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3536⟩,⟨⟨(R u65 Z233 65),(R Z5303 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1202 32),(R Z6623 u118 118),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2696 u100 100),(R (R Z7400 u30 30) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3810⟩,⟨⟨(R Z482 u42 42),(R (R Z5581 u90 90) u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1535,(R Z6816 u118 118),Z1535,Z1535⟩,⟨(R Z2990 u42 42),(R Z7545 u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4282⟩,⟨⟨(R u79 Z751 79),Z6166,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R Z7107 u28 28) u30 30),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨(R u127 Z3254 127),(R (R Z7693 u30 30) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4789 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5098 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R Z6470 u28 28),Z1046,Z1046⟩,⟨(R u113 Z2532 113),(R Z7249 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3616⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R Z5325 u124 124),(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨Z1297,Z6707,Z1297,Z1297⟩,⟨(R u38 Z2767 38),(R Z7443 u30 30),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3861⟩,⟨⟨Z618,Z5962,Z618,Z618⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),(R Z6836 u30 30),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u63 Z3127 63),(R Z7591 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4408 u90 90) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6222,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z7129 u98 98),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7731 u30 30),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩,(R Z4823 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5191,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1080,(R (R Z6527 u30 30) u118 118),Z1080,Z1080⟩,⟨(R u49 Z2550 49),Z7271,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3665⟩,⟨⟨(R u79 Z346 79),(R Z5379 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,Z6751,Z1381,Z1381⟩,⟨(R u127 Z2849 127),(R (R (R Z7501 u28 28) u30 30) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3990⟩,⟨⟨(R Z693 u6 6),Z5999,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u107 Z1809 107),Z6873,(R u107 Z1809 107),(R u107 Z1809 107)⟩,⟨Z3194,(R (R Z7635 u28 28) u30 30),Z3194,Z3194⟩,(R Z4712 u112 112)⟩,⟨⟨(R Z912 u90 90),(R Z6294 u88 88),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2319,(R Z7172 u118 118),Z2319,Z2319⟩,⟨Z3397,(R Z7765 u98 98),Z3397,Z3397⟩,(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨Z173,(R Z5220 u124 124),Z173,Z173⟩,⟨(R Z1177 u88 88),Z6571,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2633 113),(R (R Z7332 u28 28) u30 30),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3749⟩,⟨⟨(R u1 Z414 1),(R Z5450 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z6779 u88 88),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2921 49),(R (R Z7522 u88 88) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4136 u90 90)⟩,⟨⟨Z720,(R Z6115 u88 88),Z720,Z720⟩,⟨(R u38 Z1929 38),(R Z7072 u98 98),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z3227 u118 118),(R Z7659 u28 28),(R Z3227 u118 118),(R Z3227 u118 118)⟩,Z4753⟩,⟨⟨Z966,Z6347,Z966,Z966⟩,⟨Z2352,(R (R Z7203 u28 28) u88 88),Z2352,Z2352⟩,⟨Z3467,Z7812,Z3467,Z3467⟩,(R (R Z4948 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4956 u76 76) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R (R Z6362 u88 88) u98 98),Z973,Z973⟩,⟨(R u38 Z2363 38),(R Z7211 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3495,(R Z7842 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5231 u90 90) u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1186,Z6591,Z1186,Z1186⟩,⟨Z2664,(R Z7349 u30 30),Z2664,Z2664⟩,Z3761⟩,⟨⟨(R u65 Z440 65),(R Z5503 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1481,(R Z6791 u118 118),Z1481,Z1481⟩,⟨(R u113 Z2952 113),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4194⟩,⟨⟨(R u15 Z731 15),(R Z6131 u98 98),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2001 u40 40),(R (R Z7085 u88 88) u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3235 63),(R Z7666 u28 28),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5063 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1011,Z6434,Z1011,Z1011⟩,⟨(R u49 Z2511 49),(R Z7234 u28 28),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3566⟩,⟨⟨(R u70 Z276 70),(R (R Z5308 u112 112) u124 124),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1260,Z6663,Z1260,Z1260⟩,⟨(R u49 Z2701 49),(R Z7412 u30 30),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3823⟩,⟨⟨(R u106 Z503 106),(R (R Z5764 u100 100) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6821 u28 28),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u63 Z3025 63),(R (R Z7564 u88 88) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4302⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6190 u30 30),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2083,(R Z7115 u28 28),Z2083,Z2083⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7702 u30 30),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩,(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5111 u90 90) u112 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1057,(R (R Z6487 u28 28) u118 118),Z1057,Z1057⟩,⟨(R u113 Z2537 113),(R Z7256 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3632⟩,⟨⟨(R u15 Z309 15),(R Z5332 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6735,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2806,(R (R Z7451 u98 98) u118 118),Z2806,Z2806⟩,Z3874⟩,⟨⟨(R u79 Z646 79),(R Z5975 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6844 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z3153 127),(R Z7603 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4468⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6231,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7137,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3319,(R Z7742 u98 98),Z3319,Z3319⟩,(R Z4894 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5200,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1119 70),(R Z6539 u98 98),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z7290 u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3699⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R Z5408 u112 112),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1390,Z6756,Z1390,Z1390⟩,⟨Z2860,(R (R Z7508 u28 28) u88 88),Z2860,Z2860⟩,(R (R Z4068 u76 76) u90 90)⟩,⟨⟨(R u70 Z702 70),Z6018,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1834,(R Z7041 u28 28),Z1834,Z1834⟩,⟨(R Z3203 u30 30),(R (R Z7643 u28 28) u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4732 u124 124)⟩,⟨⟨Z922,(R Z6311 u98 98),Z922,Z922⟩,⟨Z2331,Z7184,Z2331,Z2331⟩,⟨Z3420,Z7772,Z3420,Z3420⟩,(R (R Z4927 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4964 u76 76) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R Z6378 u88 88),Z980,Z980⟩,⟨(R u106 Z2380 106),(R Z7215 u28 28),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3501⟩,⟨⟨(R u1 Z206 1),Z5255,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1192,Z6599,Z1192,Z1192⟩,⟨Z2669,(R Z7358 u98 98),Z2669,Z2669⟩,Z3765⟩,⟨⟨(R u65 Z449 65),Z5507,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,(R Z6797 u88 88),Z1493,Z1493⟩,⟨(R u113 Z2958 113),(R Z7536 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4240 u112 112)⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z6146,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u104 Z2007 104),(R Z7094 u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3244 63),(R Z7684 u28 28),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4774 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5071 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1018 u88 88),(R (R Z6450 u28 28) u30 30),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u113 Z2525 113),(R (R Z7238 u30 30) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3589⟩,⟨⟨(R u70 Z287 70),(R Z5312 u124 124),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1280,Z6691,Z1280,Z1280⟩,⟨(R u113 Z2738 113),(R (R Z7432 u28 28) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3842⟩,⟨⟨(R u79 Z550 79),(R (R Z5785 u100 100) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6827 u28 28) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z3062 127),(R (R Z7568 u28 28) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4350⟩,⟨⟨(R u15 Z765 15),Z6199,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2108 u42 42),(R Z7119 u30 30),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3267 63),(R (R Z7710 u30 30) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5168 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1070,(R (R Z6495 u30 30) u98 98),Z1070,Z1070⟩,⟨(R u49 Z2542 49),Z7262,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3641⟩,⟨⟨(R u79 Z331 79),(R Z5339 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6740,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2829,(R Z7486 u118 118),Z2829,Z2829⟩,Z3880⟩,⟨⟨(R u79 Z657 79),(R Z5986 u30 30),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z6854 u118 118),Z1765,Z1765⟩,⟨(R u127 Z3164 127),(R Z7621 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4502⟩,⟨⟨Z887,Z6259,Z887,Z887⟩,⟨(R u108 (R u107 Z2218 107) 108),Z7148,(R u108 (R u107 Z2218 107) 108),(R u108 (R u107 Z2218 107) 108)⟩,⟨Z3328,(R Z7747 u98 98),Z3328,Z3328⟩,(R Z4900 u112 112)⟩⟩,⟨⟨⟨Z154,Z5207,Z154,Z154⟩,⟨Z1148,(R Z6558 u98 98),Z1148,Z1148⟩,⟨(R u49 Z2598 49),(R (R Z7308 u28 28) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3706⟩,⟨⟨(R (R Z379 u6 6) u40 40),(R Z5414 u112 112),(R (R Z379 u6 6) u40 40),(R (R Z379 u6 6) u40 40)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z6762 u118 118),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R Z2883 u40 40),(R (R (R Z7512 u30 30) u88 88) u98 98),(R Z2883 u40 40),(R Z2883 u40 40)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u70 Z708 70),Z6027,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u38 Z1880 38),Z7045,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z3215,(R (R Z7649 u28 28) u98 98),Z3215,Z3215⟩,(R Z4736 u76 76)⟩,⟨⟨Z949,Z6319,Z949,Z949⟩,⟨(R Z2343 u111 111),(R Z7190 u28 28),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3451,Z7786,Z3451,Z3451⟩,(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R (R Z6394 u88 88) u118 118),Z989,Z989⟩,⟨(R (R Z2398 u102 102) u112 112),Z7223,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3519⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5274 u100 100),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1198,Z6618,Z1198,Z1198⟩,⟨Z2686,(R Z7393 u118 118),Z2686,Z2686⟩,Z3793⟩,⟨⟨Z459,(R (R (R Z5547 u90 90) u100 100) u112 112),Z459,Z459⟩,⟨Z1497,(R (R Z6804 u88 88) u118 118),Z1497,Z1497⟩,⟨Z2972,(R Z7542 u88 88),Z2972,Z2972⟩,(R Z4258 u90 90)⟩,⟨⟨(R u79 Z747 79),Z6159,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2029 u111 111),Z7098,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3250 127),(R (R Z7688 u30 30) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5084 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1022 u88 88),(R Z6459 u28 28),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u113 Z2529 113),(R (R Z7246 u30 30) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3613⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z5317 u100 100),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R Z1286 u90 90),(R Z6702 u118 118),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2745 113),(R Z7440 u30 30),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3854⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R Z5871 u112 112) u124 124),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32),(R Z6831 u30 30),(R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7585 u30 30),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,Z4360⟩,⟨⟨(R u79 Z786 79),Z6211,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z2115 106),(R (R Z7126 u30 30) u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7727 u30 30),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩,(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5188 u112 112) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1075,(R Z6519 u30 30),Z1075,Z1075⟩,⟨(R u49 Z2547 49),Z7268,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3651⟩,⟨⟨(R u79 Z341 79),Z5351,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,Z6748,Z1371,Z1371⟩,⟨(R u127 Z2841 127),(R Z7495 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3886⟩,⟨⟨Z669,Z5994,Z669,Z669⟩,⟨(R Z1789 u43 43),(R Z6861 u118 118),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z3177,Z7631,Z3177,Z3177⟩,(R Z4636 u112 112)⟩,⟨⟨Z903,Z6283,Z903,Z903⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7168 u118 118),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3359,(R Z7758 u98 98),Z3359,Z3359⟩,(R Z4905 u76 76)⟩⟩,⟨⟨⟨Z161,Z5217,Z161,Z161⟩,⟨Z1171,(R Z6566 u98 98),Z1171,Z1171⟩,⟨(R u113 Z2623 113),(R Z7320 u28 28),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3742⟩,⟨⟨(R u104 (R u70 Z392 70) 104),(R (R Z5421 u90 90) u100 100),(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨Z1447,(R Z6768 u30 30),Z1447,Z1447⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7519 u30 30) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u70 Z714 70),Z6110,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1919 u102 102),(R Z7057 u30 30),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z3224 u118 118),(R Z7656 u28 28),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R Z4748 u76 76)⟩,⟨⟨Z960,(R Z6342 u118 118),Z960,Z960⟩,⟨Z2348,Z7199,Z2348,Z2348⟩,⟨Z3458,Z7805,Z3458,Z3458⟩,(R (R Z4942 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5051 u76 76) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,(R Z6402 u28 28),Z1004,Z1004⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7227 u28 28) u30 30),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3538⟩,⟨⟨(R u65 Z237 65),Z5304,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1205,Z6626,Z1205,Z1205⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z7401 u88 88) u98 98),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3813⟩,⟨⟨(R Z483 u42 42),(R (R (R Z5582 u90 90) u112 112) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1536,Z6817,Z1536,Z1536⟩,⟨(R u106 Z2997 106),(R (R Z7555 u88 88) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4294⟩,⟨⟨(R u79 Z754 79),Z6174,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z7108 u28 28) u98 98),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z3256 127),(R (R Z7694 u30 30) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4795 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5099,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1048,(R Z6478 u28 28),Z1048,Z1048⟩,⟨(R u113 Z2533 113),(R Z7251 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3617⟩,⟨⟨Z300,Z5326,Z300,Z300⟩,⟨Z1298,(R Z6710 u118 118),Z1298,Z1298⟩,⟨Z2768,(R Z7444 u98 98),Z2768,Z2768⟩,Z3863⟩,⟨⟨(R u15 Z621 15),Z5963,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6837 u30 30) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z3128 63),(R Z7593 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4432 u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6223,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7133 u98 98),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3292 127),(R (R Z7732 u30 30) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R Z4863 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5193,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1083,(R Z6530 u30 30),Z1083,Z1083⟩,⟨(R u49 Z2551 49),Z7279,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3680⟩,⟨⟨Z349,(R (R Z5380 u100 100) u124 124),Z349,Z349⟩,⟨Z1382,(R Z6752 u28 28),Z1382,Z1382⟩,⟨(R u127 Z2850 127),(R (R (R Z7502 u28 28) u88 88) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4034 u112 112)⟩,⟨⟨(R Z694 u30 30),Z6006,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1814 u100 100),(R Z6879 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3198,(R (R Z7639 u28 28) u30 30),Z3198,Z3198⟩,(R (R Z4714 u112 112) u124 124)⟩,⟨⟨Z913,Z6298,Z913,Z913⟩,⟨Z2321,(R Z7174 u88 88),Z2321,Z2321⟩,⟨Z3399,(R (R Z7766 u98 98) u118 118),Z3399,Z3399⟩,(R Z4920 u76 76)⟩⟩,⟨⟨⟨Z179,Z5221,Z179,Z179⟩,⟨(R Z1179 u88 88),Z6578,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2634 113),(R Z7340 u28 28),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3756⟩,⟨⟨(R u1 Z415 1),(R (R Z5469 u100 100) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z6782 u30 30),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2932 49),(R (R Z7523 u88 88) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4140⟩,⟨⟨(R u15 Z726 15),Z6118,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1930 38),(R Z7080 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z3228 u118 118),(R Z7661 u28 28),(R Z3228 u118 118),(R Z3228 u118 118)⟩,(R Z4764 u112 112)⟩,⟨⟨Z967,(R Z6350 u88 88),Z967,Z967⟩,⟨(R u38 Z2356 38),(R (R Z7204 u30 30) u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3488,(R Z7813 u118 118),Z3488,Z3488⟩,(R Z4949 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4961 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R (R Z6363 u88 88) u98 98),Z974,Z974⟩,⟨Z2364,(R Z7212 u88 88),Z2364,Z2364⟩,⟨Z3496,(R Z7851 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z5232 u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u32 Z1187 32),(R Z6594 u118 118),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2665,(R Z7350 u30 30),Z2665,Z2665⟩,Z3762⟩,⟨⟨(R u65 Z441 65),(R (R Z5504 u112 112) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1482,(R (R Z6794 u28 28) u88 88),Z1482,Z1482⟩,⟨(R u113 Z2953 113),(R (R Z7530 u88 88) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4196⟩,⟨⟨(R u15 Z732 15),Z6135,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2002 u40 40),(R Z7091 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3237 63),(R Z7674 u28 28),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4770 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5068,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1012,Z6438,Z1012,Z1012⟩,⟨(R u49 Z2515 49),(R Z7235 u28 28),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3572⟩,⟨⟨(R u70 Z281 70),(R Z5309 u112 112),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1273,(R Z6667 u118 118),Z1273,Z1273⟩,⟨(R u49 Z2706 49),(R Z7421 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3829⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5779 u100 100) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1550 u96 96),(R Z6823 u28 28),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u127 (R u107 Z3056 107) 127),(R Z7565 u88 88),(R u127 (R u107 Z3056 107) 127),(R u127 (R u107 Z3056 107) 127)⟩,Z4303⟩,⟨⟨(R u15 Z762 15),(R Z6194 u98 98),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2104 u42 42) u43 43),(R (R Z7116 u28 28) u118 118),(R (R Z2104 u42 42) u43 43),(R (R Z2104 u42 42) u43 43)⟩,⟨Z3264,(R (R Z7703 u30 30) u118 118),Z3264,Z3264⟩,Z4800⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5152 u100 100),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1058,(R Z6490 u28 28),Z1058,Z1058⟩,⟨(R u113 Z2538 113),Z7257,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3633⟩,⟨⟨(R u15 Z315 15),(R Z5335 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,(R Z6736 u28 28),Z1341,Z1341⟩,⟨(R u63 Z2814 63),(R Z7452 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3875⟩,⟨⟨(R u79 Z647 79),Z5978,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6845 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z3154 127),Z7604,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4494⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6246 u28 28),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2181 106),Z7141,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3320,(R Z7744 u98 98),Z3320,Z3320⟩,Z4897⟩⟩,⟨⟨⟨Z139,(R Z5204 u112 112),Z139,Z139⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z6546 u98 98),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2594,Z7291,Z2594,Z2594⟩,Z3701⟩,⟨⟨(R (R Z376 u6 6) u40 40),Z5411,(R (R Z376 u6 6) u40 40),(R (R Z376 u6 6) u40 40)⟩,⟨Z1392,Z6758,Z1392,Z1392⟩,⟨Z2872,(R (R Z7509 u28 28) u88 88),Z2872,Z2872⟩,(R Z4072 u76 76)⟩,⟨⟨Z703,Z6019,Z703,Z703⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z7042 u30 30),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z3209,(R (R Z7644 u28 28) u98 98),Z3209,Z3209⟩,(R Z4733 u76 76)⟩,⟨⟨Z940,Z6314,Z940,Z940⟩,⟨Z2339,Z7185,Z2339,Z2339⟩,⟨Z3432,Z7773,Z3432,Z3432⟩,(R (R Z4933 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4965 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z982,(R Z6379 u88 88),Z982,Z982⟩,⟨(R u106 Z2381 106),(R Z7216 u30 30),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3505⟩,⟨⟨(R u1 Z213 1),(R Z5256 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1193 32),Z6607,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2670,(R Z7359 u98 98),Z2670,Z2670⟩,Z3767⟩,⟨⟨(R u65 Z450 65),(R (R Z5511 u90 90) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,(R Z6800 u88 88),Z1494,Z1494⟩,⟨Z2961,(R (R Z7537 u88 88) u118 118),Z2961,Z2961⟩,Z4242⟩,⟨⟨(R u79 Z742 79),Z6147,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2009 104),(R Z7095 u28 28),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7685 u28 28) u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩,(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5072,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1019 u88 88),(R (R Z6454 u28 28) u98 98),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u113 Z2526 113),(R Z7239 u30 30),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3591⟩,⟨⟨(R u70 Z290 70),(R Z5313 u90 90),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R Z1282 u90 90),(R Z6694 u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2739 113),(R Z7433 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3847⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z5865 u112 112),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6828 u28 28),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u107 Z3063 107) 127),(R Z7574 u28 28),(R u127 (R u107 Z3063 107) 127),(R u127 (R u107 Z3063 107) 127)⟩,(R Z4354 u112 112)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6202,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u107 (R u106 Z2110 106) 107),(R Z7120 u30 30),(R u107 (R u106 Z2110 106) 107),(R u107 (R u106 Z2110 106) 107)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7711 u30 30),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩,Z4810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5183 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1071,(R Z6499 u30 30),Z1071,Z1071⟩,⟨(R u49 Z2544 49),(R Z7263 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3642⟩,⟨⟨(R u79 Z334 79),(R Z5342 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1366 u28 28) u31 31),Z6744,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u127 Z2834 127),(R (R Z7489 u28 28) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3881⟩,⟨⟨(R u79 Z658 79),(R Z5987 u30 30),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1786 u43 43),Z6857,(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨(R u127 Z3165 127),Z7622,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4573 u100 100) u112 112)⟩,⟨⟨Z888,Z6263,Z888,Z888⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7149,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3351,(R Z7755 u98 98),Z3351,Z3351⟩,(R Z4901 u124 124)⟩⟩,⟨⟨⟨Z158,(R Z5208 u90 90),Z158,Z158⟩,⟨(R Z1153 u31 31),(R Z6559 u98 98),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u49 Z2610 49),(R (R Z7309 u30 30) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3733⟩,⟨⟨(R u70 Z380 70),(R Z5415 u124 124),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z6763,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R Z2884 u40 40),(R (R Z7513 u30 30) u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨Z709,Z6102,Z709,Z709⟩,⟨Z1897,Z7050,Z1897,Z1897⟩,⟨Z3216,(R (R (R Z7650 u28 28) u98 98) u118 118),Z3216,Z3216⟩,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨Z950,Z6326,Z950,Z950⟩,⟨(R Z2344 u111 111),(R Z7191 u30 30),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3452,(R Z7792 u118 118),Z3452,Z3452⟩,(R Z4937 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4976 u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,(R (R Z6395 u88 88) u118 118),Z998,Z998⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7224,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3521⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5276 u100 100),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1199 32),Z6619,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7395 u118 118),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3794⟩,⟨⟨Z471,(R (R Z5548 u90 90) u100 100),Z471,Z471⟩,⟨Z1499,(R Z6805 u88 88),Z1499,Z1499⟩,⟨Z2978,(R Z7543 u88 88),Z2978,Z2978⟩,Z4262⟩,⟨⟨(R u79 Z748 79),(R Z6162 u118 118),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2066 104),Z7104,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3252 127),(R (R Z7689 u30 30) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4784⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5085,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z6462 u28 28),Z1023,Z1023⟩,⟨(R u113 Z2530 113),(R Z7247 u30 30),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3614⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R Z5323 u112 112),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨Z1287,(R Z6703 u118 118),Z1287,Z1287⟩,⟨(R Z2750 u118 118),(R Z7441 u30 30),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3858⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5872 u124 124),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32),(R Z6833 u30 30),(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7586 u30 30) u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,Z4366⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6218,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u107 Z2125 107),(R Z7127 u30 30),(R u107 Z2125 107),(R u107 Z2125 107)⟩,⟨(R u63 Z3272 63),(R (R Z7728 u30 30) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R (R Z4816 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5189 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1076,(R Z6522 u30 30),Z1076,Z1076⟩,⟨(R u49 Z2548 49),Z7269,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3654⟩,⟨⟨(R u79 Z343 79),(R Z5359 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,Z6749,Z1375,Z1375⟩,⟨(R u127 Z2846 127),(R (R Z7499 u88 88) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3976 u76 76)⟩,⟨⟨Z671,Z5995,Z671,Z671⟩,⟨(R Z1791 u43 43),Z6862,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z3182,(R Z7632 u118 118),Z3182,Z3182⟩,(R Z4696 u112 112)⟩,⟨⟨Z906,(R Z6287 u118 118),Z906,Z906⟩,⟨(R (R u107 Z2241 107) u111 111),Z7169,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3392,(R Z7763 u98 98),Z3392,Z3392⟩,(R Z4906 u76 76)⟩⟩,⟨⟨⟨Z164,(R Z5218 u112 112),Z164,Z164⟩,⟨Z1174,(R Z6567 u98 98),Z1174,Z1174⟩,⟨(R u113 Z2624 113),(R Z7321 u30 30),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3745⟩,⟨⟨(R u104 (R u70 Z394 70) 104),(R (R Z5427 u90 90) u112 112),(R u104 (R u70 Z394 70) 104),(R u104 (R u70 Z394 70) 104)⟩,⟨Z1464,(R Z6769 u98 98),Z1464,Z1464⟩,⟨Z2912,(R (R (R Z7520 u30 30) u88 88) u118 118),Z2912,Z2912⟩,Z4122⟩,⟨⟨(R u70 Z715 70),Z6111,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1920 u102 102),(R Z7058 u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z3225 u118 118),(R Z7657 u28 28),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R Z4750 u76 76)⟩,⟨⟨Z964,(R Z6343 u118 118),Z964,Z964⟩,⟨(R u38 Z2350 38),(R Z7200 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3460,(R Z7806 u118 118),Z3460,Z3460⟩,(R Z4944 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R Z6406 u30 30),Z1005,Z1005⟩,⟨(R Z2477 u44 44),(R (R Z7228 u28 28) u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3545⟩,⟨⟨(R u65 Z238 65),(R Z5305 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,Z6627,Z1235,Z1235⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7407 u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3816⟩,⟨⟨(R Z484 u42 42),(R (R Z5613 u100 100) u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1546,(R (R Z6818 u28 28) u30 30),Z1546,Z1546⟩,⟨(R u106 Z3008 106),(R Z7561 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z4298 u112 112)⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z6178 u88 88),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z7109 u28 28),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3257 127),(R (R (R Z7695 u30 30) u98 98) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4796⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5101,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1051,(R Z6482 u28 28),Z1051,Z1051⟩,⟨(R u113 Z2534 113),(R Z7253 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3618⟩,⟨⟨(R u15 Z302 15),(R Z5327 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1308,(R Z6711 u118 118),Z1308,Z1308⟩,⟨(R u38 Z2769 38),(R Z7445 u98 98),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3864⟩,⟨⟨(R u15 Z622 15),Z5967,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6838 u30 30),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z3140 63),(R Z7594 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4452⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6226 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2168 106),(R Z7134 u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7737 u98 98),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,(R (R Z4864 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5194 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1089,(R Z6531 u30 30),Z1089,Z1089⟩,⟨(R u113 Z2569 113),(R Z7281 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3682⟩,⟨⟨Z353,(R Z5381 u100 100),Z353,Z353⟩,⟨Z1387,(R Z6753 u30 30),Z1387,Z1387⟩,⟨(R u127 Z2852 127),(R (R Z7503 u28 28) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4036 u112 112)⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z6007,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨Z1821,(R Z6881 u118 118),Z1821,Z1821⟩,⟨(R Z3199 u30 30),(R (R Z7640 u28 28) u30 30),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R (R Z4716 u112 112) u124 124)⟩,⟨⟨(R Z914 u90 90),(R Z6302 u28 28),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2326,(R Z7176 u28 28),Z2326,Z2326⟩,⟨Z3412,(R Z7767 u98 98),Z3412,Z3412⟩,(R Z4921 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5223 u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1180 u88 88),Z6579,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2635 113),(R Z7342 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3758⟩,⟨⟨(R u1 Z426 1),(R Z5470 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,(R Z6783 u98 98),Z1478,Z1478⟩,⟨(R u113 Z2940 113),(R (R Z7525 u88 88) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4176 u112 112)⟩,⟨⟨(R u15 Z727 15),Z6119,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1932 38),(R Z7082 u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z3229 u118 118),(R Z7663 u28 28),(R Z3229 u118 118),(R Z3229 u118 118)⟩,Z4765⟩,⟨⟨Z969,(R (R Z6354 u28 28) u88 88),Z969,Z969⟩,⟨(R u38 Z2357 38),(R (R Z7205 u88 88) u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3489,Z7816,Z3489,Z3489⟩,(R (R Z4950 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4962 u76 76) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,(R Z6367 u88 88),Z976,Z976⟩,⟨(R u38 Z2368 38),(R (R Z7213 u88 88) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3498⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z5243 u112 112),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u32 Z1190 32),(R Z6595 u118 118),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2666,(R (R Z7351 u30 30) u118 118),Z2666,Z2666⟩,Z3763⟩,⟨⟨(R u65 Z446 65),(R Z5505 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R (R Z6795 u30 30) u88 88),Z1490,Z1490⟩,⟨(R u113 Z2955 113),(R Z7533 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4198 u90 90)⟩,⟨⟨(R u15 Z735 15),Z6138,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2004 104),(R Z7092 u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3238 63),(R (R Z7676 u28 28) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4771⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5069 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1016,(R Z6442 u118 118),Z1016,Z1016⟩,⟨(R u49 Z2518 49),(R (R Z7236 u28 28) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3575⟩,⟨⟨(R u70 Z284 70),(R Z5310 u124 124),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1274,Z6671,Z1274,Z1274⟩,⟨(R u49 Z2707 49),Z7422,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3830⟩,⟨⟨Z512,(R (R Z5783 u100 100) u112 112),Z512,Z512⟩,⟨(R Z1551 u90 90),(R Z6825 u28 28),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u127 Z3057 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4314 u90 90)⟩,⟨⟨(R u15 Z763 15),(R Z6195 u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z7117 u28 28),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R u63 Z3265 63),(R Z7708 u30 30),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4801⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5153 u100 100) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1059,(R Z6491 u28 28),Z1059,Z1059⟩,⟨(R u113 Z2540 113),Z7259,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3637⟩,⟨⟨(R u15 Z318 15),(R (R Z5336 u90 90) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1355,(R Z6737 u30 30),Z1355,Z1355⟩,⟨(R u63 Z2815 63),Z7458,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3878⟩,⟨⟨(R u79 Z648 79),(R Z5982 u28 28),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6846 u98 98) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z3162 127),(R Z7610 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4498 u112 112)⟩,⟨⟨Z864,(R Z6251 u30 30),Z864,Z864⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z7143 u118 118),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3324,(R Z7745 u98 98),Z3324,Z3324⟩,(R Z4898 u112 112)⟩⟩,⟨⟨⟨Z141,Z5205,Z141,Z141⟩,⟨Z1129,(R Z6547 u98 98),Z1129,Z1129⟩,⟨(R u49 Z2595 49),(R Z7292 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3703⟩,⟨⟨(R (R Z377 u6 6) u40 40),(R Z5412 u112 112),(R (R Z377 u6 6) u40 40),(R (R Z377 u6 6) u40 40)⟩,⟨Z1393,Z6760,Z1393,Z1393⟩,⟨Z2874,(R (R (R Z7510 u28 28) u88 88) u118 118),Z2874,Z2874⟩,(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u70 Z705 70),(R Z6022 u118 118),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1871,(R Z7043 u98 98),Z1871,Z1871⟩,⟨Z3210,(R (R Z7646 u28 28) u98 98),Z3210,Z3210⟩,(R Z4734 u76 76)⟩,⟨⟨Z941,Z6315,Z941,Z941⟩,⟨Z2341,(R Z7186 u118 118),Z2341,Z2341⟩,⟨Z3434,Z7775,Z3434,Z3434⟩,(R Z4934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4966 u76 76) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,(R Z6386 u88 88),Z983,Z983⟩,⟨Z2384,(R Z7217 u98 98),Z2384,Z2384⟩,Z3506⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5269 u100 100),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1196 32),Z6614,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2671,(R (R Z7360 u98 98) u118 118),Z2671,Z2671⟩,Z3773⟩,⟨⟨(R u65 Z452 65),(R (R Z5517 u90 90) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,(R Z6802 u88 88),Z1495,Z1495⟩,⟨Z2965,(R Z7538 u88 88),Z2965,Z2965⟩,Z4244⟩,⟨⟨(R u79 Z743 79),Z6154,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2010 104),(R Z7096 u30 30),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3248 127),(R Z7686 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4781⟩⟩,⟨⟨⟨Z35,Z5073,Z35,Z35⟩,⟨Z1020,(R (R Z6455 u28 28) u98 98),Z1020,Z1020⟩,⟨(R u113 Z2527 113),(R Z7240 u30 30),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3593⟩,⟨⟨(R u70 Z294 70),Z5314,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R Z1283 u90 90),(R Z6695 u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2743 113),(R (R Z7434 u30 30) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3848⟩,⟨⟨(R u79 Z555 79),(R (R Z5869 u112 112) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6829 u30 30) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7576 u28 28) u118 118),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4356 u112 112)⟩,⟨⟨(R u15 Z767 15),Z6203,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u107 (R u106 Z2112 106) 107),(R Z7124 u30 30),(R u107 (R u106 Z2112 106) 107),(R u107 (R u106 Z2112 106) 107)⟩,⟨(R u63 Z3269 63),(R Z7720 u30 30),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5186,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1072,(R Z6503 u30 30),Z1072,Z1072⟩,⟨(R u49 Z2545 49),Z7264,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3644⟩,⟨⟨(R u79 Z335 79),(R Z5348 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R Z6746 u118 118),Z1369,Z1369⟩,⟨(R u127 Z2837 127),(R (R Z7490 u30 30) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3882⟩,⟨⟨(R u79 Z659 79),(R Z5990 u98 98),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1787 u43 43),Z6859,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u127 Z3166 127),(R Z7628 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4575 u100 100) u112 112)⟩,⟨⟨Z889,Z6271,Z889,Z889⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7150 u118 118),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3352,(R Z7756 u98 98),Z3352,Z3352⟩,Z4902⟩⟩,⟨⟨⟨Z159,Z5210,Z159,Z159⟩,⟨Z1167,(R (R Z6562 u98 98) u118 118),Z1167,Z1167⟩,⟨(R u113 Z2621 113),(R (R Z7310 u88 88) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3735⟩,⟨⟨(R u104 (R u70 Z383 70) 104),Z5416,(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z6765 u88 88),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u104 Z2891 104),(R (R Z7514 u30 30) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,(R Z4112 u76 76)⟩,⟨⟨(R u70 Z711 70),Z6103,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1911,(R Z7051 u118 118),Z1911,Z1911⟩,⟨Z3219,(R (R Z7651 u28 28) u98 98),Z3219,Z3219⟩,(R (R Z4741 u76 76) u100 100)⟩,⟨⟨Z951,Z6327,Z951,Z951⟩,⟨(R Z2345 u111 111),(R Z7192 u98 98),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3454,(R Z7794 u118 118),Z3454,Z3454⟩,(R (R Z4938 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5017 u76 76) u100 100) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R Z6398 u88 88),Z999,Z999⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7225 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3525⟩,⟨⟨(R u65 Z232 65),(R Z5288 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1200 32),(R Z6622 u118 118),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2695 u124 124),(R (R Z7399 u28 28) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3799⟩,⟨⟨(R Z481 u42 42),(R (R Z5577 u90 90) u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1534,(R Z6806 u28 28),Z1534,Z1534⟩,⟨(R Z2989 u42 42),(R (R Z7544 u88 88) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4266⟩,⟨⟨(R u79 Z749 79),(R Z6163 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R Z7105 u118 118),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨(R u127 Z3253 127),(R (R Z7691 u30 30) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4785 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5086 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z6463 u28 28),Z1025,Z1025⟩,⟨(R u113 Z2531 113),(R Z7248 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3615⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z5324,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1296,Z6706,Z1296,Z1296⟩,⟨(R u38 Z2761 38),(R (R Z7442 u30 30) u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3860⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5959,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),(R Z6835 u30 30),(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨Z3124,(R Z7587 u30 30),Z3124,Z3124⟩,(R Z4404 u90 90)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6219,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z7128 u98 98),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7730 u30 30) u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩,(R (R Z4822 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5190 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1077,(R (R Z6526 u30 30) u118 118),Z1077,Z1077⟩,⟨(R u49 Z2549 49),(R Z7270 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3661⟩,⟨⟨(R u79 Z344 79),(R (R Z5378 u100 100) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,(R Z6750 u88 88),Z1376,Z1376⟩,⟨(R u127 Z2847 127),(R Z7500 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3986⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z5998,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R u107 Z1808 107),(R Z6872 u118 118),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z3188,(R (R (R Z7633 u28 28) u30 30) u98 98),Z3188,Z3188⟩,(R Z4704 u124 124)⟩,⟨⟨(R Z911 u90 90),Z6291,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2295,Z7171,Z2295,Z2295⟩,⟨Z3395,(R (R Z7764 u98 98) u118 118),Z3395,Z3395⟩,(R (R Z4907 u76 76) u90 90)⟩⟩,⟨⟨⟨Z165,Z5219,Z165,Z165⟩,⟨(R Z1176 u88 88),Z6570,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2632 113),Z7331,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3747⟩,⟨⟨Z406,(R Z5428 u90 90),Z406,Z406⟩,⟨Z1465,Z6776,Z1465,Z1465⟩,⟨(R u49 Z2920 49),(R (R Z7521 u30 30) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4130⟩,⟨⟨(R u70 Z717 70),(R Z6114 u88 88),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1922 u102 102),(R Z7071 u30 30),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3226,(R (R Z7658 u28 28) u118 118),Z3226,Z3226⟩,Z4751⟩,⟨⟨Z965,Z6346,Z965,Z965⟩,⟨Z2351,(R Z7202 u88 88),Z2351,Z2351⟩,⟨Z3465,Z7807,Z3465,Z3465⟩,(R Z4947 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5058,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,(R Z6410 u98 98),Z1006,Z1006⟩,⟨(R Z2478 u40 40),(R Z7229 u28 28),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3547⟩,⟨⟨(R u65 Z239 65),Z5306,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,Z6659,Z1236,Z1236⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7408 u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3817⟩,⟨⟨(R Z485 u42 42),(R Z5647 u112 112),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6819 u28 28) u98 98),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7562 u88 88) u118 118),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R Z4300 u112 112)⟩,⟨⟨(R u15 Z759 15),Z6182,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z7110 u28 28),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z3259 127),(R (R Z7696 u30 30) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5105 u90 90) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1052,(R Z6483 u28 28),Z1052,Z1052⟩,⟨(R u113 Z2535 113),(R Z7254 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3619⟩,⟨⟨(R u15 Z305 15),(R Z5328 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6731,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u38 Z2773 38),(R Z7449 u98 98),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3866⟩,⟨⟨(R u15 Z634 15),Z5970,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6840 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z3151 127),(R (R Z7595 u98 98) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4456 u112 112)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6227 u118 118),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z7135 u98 98) u118 118),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3317,(R (R Z7739 u98 98) u118 118),Z3317,Z3317⟩,(R Z4865 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5195,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1108 70),(R Z6534 u98 98),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R u113 Z2571 113),Z7287,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3686⟩,⟨⟨Z359,(R Z5393 u112 112),Z359,Z359⟩,⟨Z1388,(R Z6754 u98 98),Z1388,Z1388⟩,⟨Z2855,(R (R Z7504 u28 28) u88 88),Z2855,Z2855⟩,(R Z4062 u76 76)⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z6014,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨Z1822,(R Z6883 u118 118),Z1822,Z1822⟩,⟨(R Z3200 u30 30),(R (R (R Z7641 u28 28) u30 30) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4720 u112 112)⟩,⟨⟨(R Z915 u90 90),(R Z6306 u30 30),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2329,(R Z7177 u30 30),Z2329,Z2329⟩,⟨Z3417,(R (R Z7768 u98 98) u118 118),Z3417,Z3417⟩,(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5225 u90 90) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u32 Z1184 32),Z6587,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u113 Z2636 113),(R (R Z7343 u30 30) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3759⟩,⟨⟨(R u65 Z434 65),(R Z5484 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1479,Z6784,Z1479,Z1479⟩,⟨(R u113 Z2943 113),(R (R Z7527 u88 88) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4184 u124 124)⟩,⟨⟨(R u15 Z728 15),(R Z6122 u28 28),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1941 38),(R (R Z7083 u28 28) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z3232 63),(R Z7664 u28 28),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4767⟩,⟨⟨Z970,(R (R Z6358 u30 30) u88 88),Z970,Z970⟩,⟨Z2358,(R Z7206 u88 88),Z2358,Z2358⟩,⟨Z3491,(R Z7817 u118 118),Z3491,Z3491⟩,(R Z4951 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25104 ok25104)
