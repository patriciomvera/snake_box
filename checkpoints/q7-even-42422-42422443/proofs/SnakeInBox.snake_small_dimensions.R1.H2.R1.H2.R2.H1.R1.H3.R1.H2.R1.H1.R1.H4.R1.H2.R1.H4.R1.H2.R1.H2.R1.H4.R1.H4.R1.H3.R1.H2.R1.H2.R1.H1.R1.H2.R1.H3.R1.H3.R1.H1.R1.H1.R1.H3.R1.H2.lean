import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s18364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117024659453181980) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 6936741458422261956616) (lf 15772016811) (lf 15772016811)) (node (lf 1126021967331868874) (lf 114356189265988) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3342661)) (node (node (lf 13624500363) (lf 927847082797678656) (lf 13624500363) (lf 13624500363)) (node (lf 450601) (lf 846753701934104588) (lf 450601) (lf 450601)) (lf 16040943819) (lf 107214866432024)) (node (node (lf 5704491029) (lf 1004411578487455764) (lf 5704491029) (lf 5704491029)) (node (lf 1597507) (lf 945837291782946836) (lf 1597507) (lf 1597507)) (lf 16577781943) (lf 7895963147455695224848)) (node (node (lf 1564833) (lf 122609103093828) (lf 1564833) (lf 1564833)) (node (lf 14027448465) (lf 108857825738800) (lf 14027448465) (lf 14027448465)) (lf 8658067553) (lf 1135007169977434136))) (node (node (node (lf 873778601320824964) (lf 1080969474959999016) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 855780147877691534) (lf 801715507442368520) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778331) (lf 972888583474593862) (lf 778331) (lf 778331)) (lf 3318163)) (node (node (lf 1187981) (lf 1135023662652194900) (lf 1187981) (lf 1187981)) (node (lf 8120705065) (lf 1098955282677825548) (lf 8120705065) (lf 8120705065)) (lf 16040943823) (lf 878307492130979886)) (node (node (lf 12282159239) (lf 105014501277734) (lf 12282159239) (lf 12282159239)) (node (lf 963883583311200390) (lf 91265639677990) (lf 963883583311200390) (lf 963883583311200390)) (lf 8255135803) (lf 9150449830861283524624)) (node (node (lf 4362346521) (lf 118760813355082) (lf 4362346521) (lf 4362346521)) (node (lf 133605361344659) (lf 7248609328) (lf 133605361344659) (lf 133605361344659)) (lf 3293443) (lf 954876376337989656))) (node (node (node (lf 10134560903) (lf 7822257252446690033710) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 74773770567688) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990885) (lf 1098997070428012626) (lf 1990885) (lf 1990885)) (lf 3178861)) (node (node (lf 13892968591) (lf 105012487651336) (lf 13892968591) (lf 13892968591)) (node (lf 4094124061) (lf 891794094777827348) (lf 4094124061) (lf 4094124061)) (lf 16443662547) (lf 131954483134528)) (node (node (lf 12550627467) (lf 12818350128) (lf 12550627467) (lf 12550627467)) (node (lf 12175328513094792527882) (lf 936842186350690346) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 114852675792889672658288700) (lf 954848888546885656)) (node (node (lf 88859811084653856798556166) (lf 14966128732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135043605) (lf 1098976173398786098) (lf 64327135043605) (lf 64327135043605)) (lf 3391773) (lf 1135043453861691416))) (node (node (node (lf 756683911430455428) (lf 1117024660661141550) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 958525) (lf 74773770764296) (lf 958525) (lf 958525)) (lf 1892455) (lf 3391869)) (node (node (lf 3422724115) (lf 1004406080392364044) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 846758101054357524) (lf 532543) (lf 532543)) (lf 139104664461525) (lf 954842291477086224)) (node (node (lf 86322065875085) (lf 1098976173398679602) (lf 86322065875085) (lf 86322065875085)) (node (lf 100949364644900102929465358) (lf 103358656905264) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105583) (lf 819750793317302296)) (node (node (lf 57727649128487) (lf 6272559592575707807752) (lf 57727649128487) (lf 57727649128487)) (node (lf 135804250415303) (lf 118759873118268) (lf 135804250415303) (lf 135804250415303)) (lf 3244337) (lf 864776896805077020)))) (node (node (node (node (lf 155659) (lf 1080959579355201576) (lf 155659) (lf 155659)) (node (lf 1548459) (lf 801715503818473480) (lf 1548459) (lf 1548459)) (node (lf 9224371956382669815962) (lf 115454895603780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244363)) (node (node (lf 1206973497100812292) (lf 963875879816708160) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4362526745) (lf 936825693676273676) (lf 4362526745) (lf 4362526745)) (lf 1126030764498567338) (lf 113262784528408)) (node (node (lf 85771907383428) (lf 105013293416468) (lf 85771907383428) (lf 85771907383428)) (node (lf 680003) (lf 118757188796436) (lf 680003) (lf 680003)) (lf 8658034793) (lf 9297915697060171284496)) (node (node (lf 1564827) (lf 12818645060) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 111056849027120) (lf 1728595) (lf 1728595)) (lf 17249050865) (lf 981886979388424216))) (node (node (node (lf 4630618117) (lf 1080980470076440616) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622121) (lf 7305757404690416893960) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827031) (lf 118760544206918) (lf 1827031) (lf 1827031)) (lf 3473761)) (node (node (lf 1286285) (lf 131956025851994) (lf 1286285) (lf 1286285)) (node (lf 33539064487979) (lf 972868788909555732) (lf 33539064487979) (lf 33539064487979)) (lf 16040714415) (lf 878307492667850806)) (node (node (lf 1677893641) (lf 105014501408806) (lf 1677893641) (lf 1677893641)) (node (lf 5436399685) (lf 1098997067475222566) (lf 5436399685) (lf 5436399685)) (lf 16980598971) (lf 1080980468465827856)) (node (node (lf 6510092321) (lf 122610043732050) (lf 6510092321) (lf 6510092321)) (node (lf 8929206032956583854226) (lf 846774593460338738) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3195149) (lf 116554675683352))) (node (node (node (lf 13355835527) (lf 1080969475362652206) (lf 13355835527) (lf 13355835527)) (node (lf 102266796662930) (lf 972886380290555912) (lf 102266796662930) (lf 102266796662930)) (node (lf 1892547) (lf 14496399464) (lf 1892547) (lf 1892547)) (lf 3342701)) (node (node (lf 44533509398541) (lf 1004411577682149384) (lf 44533509398541) (lf 44533509398541)) (node (lf 8389140541) (lf 81370034864148) (lf 8389140541) (lf 8389140541)) (lf 16309182643) (lf 117660831187030)) (node (node (lf 1286173) (lf 12818645040) (lf 1286173) (lf 1286173)) (node (lf 13893197963) (lf 1098971775351947306) (lf 13893197963) (lf 13893197963)) (lf 140754468946164) (lf 1116978477548142616)) (node (node (lf 127005338443943) (lf 12818677864) (lf 127005338443943) (lf 127005338443943)) (node (lf 134704470319253) (lf 118759872823356) (lf 134704470319253) (lf 134704470319253)) (lf 3490079) (lf 9297915703657241051164))) (node (node (node (lf 92368641532036) (lf 1080969475899523126) (lf 92368641532036) (lf 92368641532036)) (node (lf 1499191) (lf 666609713886167052) (lf 1499191) (lf 1499191)) (lf 16040911047) (lf 3383707)) (node (node (lf 12013707411) (lf 122604942491660) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 945837291111743508) (lf 1564859) (lf 1564859)) (lf 1135041812513980628) (lf 1134986279256260624)) (node (node (lf 6936696433977169445004) (lf 118760075132988) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 131405666967751) (lf 103361072824368) (lf 131405666967751) (lf 131405666967751)) (lf 2056431) (lf 954858784151683096)) (node (node (lf 3288670217) (lf 666607516205088776) (lf 3288670217) (lf 3288670217)) (node (lf 9076798002144061472918) (lf 1098981670956892220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359035) (lf 9150512887853136592924)))) (node (node (node (node (lf 1204357) (lf 7822239234749645635624) (lf 1204357) (lf 1204357)) (node (lf 12617859212) (lf 936823494652854280) (lf 12617859212) (lf 12617859212)) (node (lf 68725718605909) (lf 14496399428) (lf 68725718605909) (lf 68725718605909)) (lf 3539279)) (node (node (lf 86321394720907) (lf 1117024661869101120) (lf 86321394720907) (lf 86321394720907)) (node (lf 8120623129) (lf 1098955282677530636) (lf 8120623129) (lf 8120623129)) (lf 1639378441399517284) (lf 16107724824)) (node (node (lf 954848892909928580) (lf 860280998456541222) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11953940565910645915652) (lf 1098959680724238356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1153058410315284696) (lf 1080959577744588816)) (node (node (lf 1826959) (lf 134153237332036) (lf 1826959) (lf 1826959)) (node (lf 102157552558725185994768402) (lf 114356189265968) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17248952513) (lf 1135009369000722456))) (node (node (node (lf 1122437) (lf 1117024660258488360) (lf 1122437) (lf 1122437)) (node (lf 11215908654132681310224) (lf 846751502910849032) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 106390194929471084095471648) (lf 108858899759174) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3162467)) (node (node (lf 9731956875) (lf 9298276025712291807322) (lf 9731956875) (lf 9731956875)) (node (lf 102816351084699) (lf 765693303735009300) (lf 102816351084699) (lf 102816351084699)) (lf 140753663541456) (lf 1116999922186387510)) (node (node (lf 6107144219) (lf 105014769516586) (lf 6107144219) (lf 6107144219)) (node (lf 5436399625) (lf 891806189405732906) (lf 5436399625) (lf 5436399625)) (lf 16846250171) (lf 1135039057157390352)) (node (node (lf 105563922071696) (lf 14497079388) (lf 105563922071696) (lf 105563922071696)) (node (lf 64327672045651) (lf 97863514751026) (lf 64327672045651) (lf 64327672045651)) (lf 3326221) (lf 119853210615832))) (node (node (node (lf 7305658333200028598407) (lf 9150512897748741242926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089973376620322962) (lf 9002902895471056437256) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1089999768121016514) (lf 3277173)) (node (node (lf 114908697059465) (lf 122604674154504) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685107357) (lf 801722102096216084) (lf 12685107357) (lf 12685107357)) (lf 8389566549) (lf 136355549569144)) (node (node (lf 51129237020685) (lf 122607492431922) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478159274122) (lf 1098971775352274986) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139105000128700) (lf 837761893560287256)) (node (node (lf 819750800968704134) (lf 134155384815724) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1098997070630109332) (lf 1098981670956597308) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3326247) (lf 9150368772665060474908))) (node (node (node (lf 5033517067) (lf 1117024661198012470) (lf 5033517067) (lf 5033517067)) (node (lf 100617327796375) (lf 765688907030675468) (lf 100617327796375) (lf 100617327796375)) (lf 15503777959) (lf 107212047581200)) (node (node (lf 12013756563) (lf 1098983321835044876) (lf 12013756563) (lf 12013756563)) (node (lf 4362575921) (lf 1098959680724041748) (lf 4362575921) (lf 4362575921)) (lf 7986667575) (lf 1080949682139791376)) (node (node (lf 846763051944411276) (lf 105015977771068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8781650092566125265038) (lf 115454224400432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023647) (lf 1135002771930857496)) (node (node (lf 11342766217) (lf 7748299118475156291592) (lf 11342766217) (lf 11342766217)) (node (lf 136354006221012) (lf 108857825738820) (lf 136354006221012) (lf 136354006221012)) (lf 3350935) (lf 9298113862040845713436)))) (node (node (node (node (lf 1597575) (lf 1080966176425066536) (lf 1597575) (lf 1597575)) (node (lf 61026184060967) (lf 1098953083654111240) (lf 61026184060967) (lf 61026184060967)) (node (lf 53332555767837) (lf 134148203970628) (lf 53332555767837) (lf 53332555767837)) (lf 3359063)) (node (node (lf 86321394720901) (lf 9298276019115222040654) (lf 86321394720901) (lf 86321394720901)) (node (lf 335897) (lf 9002902897670079692812) (lf 335897) (lf 335897)) (lf 16175194347) (lf 878307490923020316)) (node (node (lf 5838675991) (lf 122606687125542) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821735768159698950) (lf 9002812839971183280166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140754200461528) (lf 1080966174814453776)) (node (node (lf 2214830097) (lf 108864469794886) (lf 2214830097) (lf 2214830097)) (node (lf 118211795902611) (lf 14496366640) (lf 118211795902611) (lf 118211795902611)) (lf 3219847) (lf 105559559241752))) (node (node (node (lf 1105927) (lf 7822239238048180518958) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 891787497708224520) (lf 1466419) (lf 1466419)) (node (lf 942187) (lf 118761215295568) (lf 942187) (lf 942187)) (lf 3178857)) (node (node (lf 11745222795) (lf 1135043461646352504) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150619963546) (lf 9002776801278559600660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7852679219) (lf 954870336271843392)) (node (node (lf 12550643867) (lf 105014769811498) (lf 12550643867) (lf 12550643867)) (node (lf 7046995977) (lf 9002812842170206535722) (lf 7046995977) (lf 7046995977)) (lf 68727329366109) (lf 819740897712504856)) (node (node (lf 1876137) (lf 14497079404) (lf 1876137) (lf 1876137)) (node (lf 64327135158293) (lf 9002947954557074407474) (lf 64327135158293) (lf 64327135158293)) (lf 3178773) (lf 136347495694360))) (node (node (node (lf 2751668233) (lf 9150539919346505515054) (lf 2751668233) (lf 2751668233)) (node (lf 4094058517) (lf 9002947931467330224136) (lf 4094058517) (lf 4094058517)) (lf 7852630117) (lf 3449251)) (node (node (lf 936828446616682632) (lf 1004393985764278284) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16980123837) (lf 7305757411287486660628) (lf 16980123837) (lf 16980123837)) (lf 139104664576213) (lf 819734300642705424)) (node (node (lf 85837127663781805736280084) (lf 105015306584114) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1654924) (lf 936846584397054000) (lf 1654924) (lf 1654924)) (lf 1007735) (lf 92365419511832)) (node (node (lf 1035927981531652230) (lf 7305541231908302716936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1761367) (lf 909830484996472892) (lf 1761367) (lf 1761367)) (lf 3326251) (lf 9150422815860589019164))) (node (node (node (lf 11476787339) (lf 1080980471284400186) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220161174) (lf 936825693676109836) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 8255283307) (lf 107212852920344)) (node (node (lf 1220629) (lf 860290892853379092) (lf 1220629) (lf 1220629)) (node (lf 106115624304800) (lf 9002902902068126203924) (lf 106115624304800) (lf 106115624304800)) (lf 16712130743) (lf 6715371526736136437776)) (node (node (lf 86441664369572614215221262) (lf 1098983325056270396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436465169) (lf 7248314416) (lf 5436465169) (lf 5436465169)) (lf 1827007) (lf 981884780365135896)) (node (node (lf 10994736874783047434250) (lf 747672308155727880) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133398278219) (lf 936859778536783940) (lf 51133398278219) (lf 51133398278219)) (lf 3195205) (lf 9298140883638609985564))))) (node (node (node (node (node (lf 90117) (lf 1135039057962696732) (lf 90117) (lf 90117)) (node (lf 12550758539) (lf 765686708007419912) (lf 12550758539) (lf 12550758539)) (node (lf 999919527894007962) (lf 114356457701444) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162439)) (node (node (lf 7453250302387237781643) (lf 9150512907644345892928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 450585) (lf 846753702739410956) (lf 450585) (lf 450585)) (lf 16040943787) (lf 105557411520536)) (node (node (lf 83418980732527781374738436) (lf 118760074805268) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 565315) (lf 9002956945263654748180) (lf 565315) (lf 565315)) (lf 16577650871) (lf 756683908678221840)) (node (node (lf 1826977) (lf 122609640030276) (lf 1826977) (lf 1826977)) (node (lf 132505178595473) (lf 108858631045168) (lf 132505178595473) (lf 132505178595473)) (lf 8658034785) (lf 864793387331960856))) (node (node (node (lf 872488965) (lf 9150449844055423057960) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260774) (lf 801715507710803976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778327) (lf 972891882009526342) (lf 778327) (lf 778327)) (lf 3375457)) (node (node (lf 10537246853) (lf 1117024663211278420) (lf 10537246853) (lf 10537246853)) (node (lf 8120705049) (lf 1098955282677858316) (lf 8120705049) (lf 8120705049)) (lf 16040943791) (lf 131954482987054)) (node (node (lf 14429642887) (lf 122606687322150) (lf 14429642887) (lf 14429642887)) (node (lf 1035941177349128326) (lf 91266713419814) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16980599027) (lf 9298023783451228373008)) (node (node (lf 6509830169) (lf 111063493050442) (lf 6509830169) (lf 6509830169)) (node (lf 8929206034056162730178) (lf 134148204068912) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3350935) (lf 113256140750872))) (node (node (node (lf 11208302727) (lf 1080966176827719726) (lf 11208302727) (lf 11208302727)) (node (lf 133603213631667) (lf 74774039003144) (lf 133603213631667) (lf 133603213631667)) (node (lf 1876163) (lf 1098993765584699474) (lf 1876163) (lf 1876163)) (lf 3195245)) (node (node (lf 7600842263877932630150) (lf 105012487815176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389107771) (lf 936830091722620948) (lf 8389107771) (lf 8389107771)) (lf 16443662515) (lf 1116999922857476160)) (node (node (lf 14698111115) (lf 108864469516336) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519691862294538) (lf 118758664863786) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 114852675792886373586534460) (lf 981870486713761816)) (node (node (lf 88859811120682653817520134) (lf 14966161500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12544308438262509879316) (lf 891816085010546748) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3490077) (lf 7084306414808068325404))) (node (node (node (lf 79174032212100) (lf 1135039059170656302) (lf 79174032212100) (lf 79174032212100)) (node (lf 958485) (lf 1098953083654471688) (lf 958485) (lf 958485)) (lf 7047274567) (lf 3416479)) (node (node (lf 5570207763) (lf 122604942295052) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 9002857866071852417044) (lf 516155) (lf 516155)) (lf 1135043461982863588) (lf 79171279847440)) (node (node (lf 103914386186389) (lf 1099000916571226162) (lf 103914386186389) (lf 103914386186389)) (node (lf 100949364644900102929432590) (lf 936852081955274800) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105567) (lf 837765192095219736)) (node (node (lf 2751782921) (lf 666607514862911496) (lf 2751782921) (lf 2751782921)) (node (lf 119311441649815) (lf 103361073086524) (lf 119311441649815) (lf 119311441649815)) (lf 3309873) (lf 1080969474154692636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150368779262130241576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400973) (lf 846751500763267080) (lf 1400973) (lf 1400973)) (node (lf 53332555817045) (lf 1098993765584617540) (lf 53332555817045) (lf 53332555817045)) (lf 3359055)) (node (node (lf 1206980094371930122) (lf 9150548936441364922432) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8120705079) (lf 118756651597836) (lf 8120705079) (lf 8120705079)) (lf 1639378441399517284) (lf 117660831105048)) (node (node (lf 954848892909928580) (lf 122605479460884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1630403) (lf 1098997066267262996) (lf 1630403) (lf 1630403)) (lf 13872528070710259515496) (lf 7084333429808762830864)) (node (node (lf 1826971) (lf 14966128708) (lf 1826971) (lf 1826971)) (node (lf 50033618231379) (lf 945870276460675120) (lf 50033618231379) (lf 50033618231379)) (lf 17249050817) (lf 102261024309272))) (node (node (node (lf 4630683653) (lf 1080983768611373096) (lf 4630683653) (lf 4630683653)) (node (lf 26941189333009) (lf 7674692286165279014920) (lf 26941189333009) (lf 26941189333009)) (node (lf 1827023) (lf 118760544239686) (lf 1827023) (lf 1827023)) (lf 3490145)) (node (node (lf 3154255887) (lf 1117012562409160794) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550665754) (lf 747678908178284564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8855513644349823500462) (lf 927848737836482614)) (node (node (lf 10330320810210796666888) (lf 1098983323579875366) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7047012421) (lf 1098969576328986662) (lf 7047012421) (lf 7047012421)) (lf 16846315739) (lf 131951059795984)) (node (node (lf 10805813393) (lf 122609640112210) (lf 10805813393) (lf 10805813393)) (node (lf 8929206034056095482002) (lf 9002857882564526833714) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3244301) (lf 131955623100440))) (node (node (node (lf 11208417415) (lf 9150449847353957941294) (lf 11208417415) (lf 11208417415)) (node (lf 133053390700723) (lf 891787499184635912) (lf 133053390700723) (lf 133053390700723)) (node (lf 1990891) (lf 134154915053672) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 82209907356971112272592904) (lf 122610043125768) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 68723839311901) (lf 81370840170516) (lf 68723839311901) (lf 68723839311901)) (lf 2007157) (lf 1117012567442522202)) (node (node (lf 33537051025421) (lf 134153237332016) (lf 33537051025421) (lf 33537051025421)) (node (lf 15772377291) (lf 891806191687614506) (lf 15772377291) (lf 15772377291)) (lf 1153060609606975676) (lf 1134992876326060056)) (node (node (lf 100616656707719) (lf 14966161512) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704738771093) (lf 103360267583548) (lf 134704738771093) (lf 134704738771093)) (lf 3162407) (lf 7084333436405832597532))) (node (node (node (lf 1138699) (lf 9150449851752004452406) (lf 1138699) (lf 1138699)) (node (lf 3691405351) (lf 972858892767887372) (lf 3691405351) (lf 3691405351)) (lf 16040911015) (lf 3408255)) (node (node (lf 14161191059) (lf 105012756545548) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 118757188468756) (lf 1564855) (lf 1564855)) (lf 1135043461982748884) (lf 6862891436130552741904)) (node (node (lf 720662262378037388) (lf 122610043551804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 131405532717255) (lf 1098981670956531760) (lf 131405532717255) (lf 131405532717255)) (lf 2056415) (lf 95663954444312)) (node (node (lf 7046832169) (lf 7305577260705321746440) (lf 7046832169) (lf 7046832169)) (node (lf 9076798001593970114710) (lf 1098981670956924988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391803) (lf 8043735265026314502172)))) (node (node (node (node (lf 1597573) (lf 819747497601056808) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 118756382998536) (lf 1433647) (lf 1433647)) (node (lf 51133398294557) (lf 134154915053636) (lf 51133398294557) (lf 51133398294557)) (lf 3227987)) (node (node (lf 9731940491) (lf 1135039060378615872) (lf 9731940491) (lf 9731940491)) (node (lf 532521) (lf 972886380558991372) (lf 532521) (lf 532521)) (lf 200119438647396) (lf 136352529055768)) (node (node (lf 116558702747780) (lf 860285396503117862) (lf 116558702747780) (lf 116558702747780)) (node (lf 1630279) (lf 1098959680724336660) (lf 1630279) (lf 1630279)) (lf 140754200477940) (lf 9150368766067990708240)) (node (node (lf 8191210140627507527822) (lf 134155384815684) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020455122562727954) (lf 114356457701424) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1157563659344281792) (lf 927847081589604376))) (node (node (node (lf 10000375941) (lf 1135039058768003112) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381430824) (lf 846751503716155400) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12987084341976450596896) (lf 1098987168515031110) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3228003)) (node (node (lf 9731956871) (lf 136355548954720) (lf 9731956871) (lf 9731956871)) (node (lf 7010609527555859234970) (lf 6936741465019331723284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 17181843664) (lf 878307492936286266)) (node (node (lf 6107389979) (lf 122606955561002) (lf 6107389979) (lf 6107389979)) (node (lf 7047012361) (lf 936842186350526506) (lf 7047012361) (lf 7047012361)) (lf 16846119099) (lf 9298275985030361579536)) (node (node (lf 319523) (lf 14967046236) (lf 319523) (lf 319523)) (node (lf 51132995624981) (lf 1098976173398458418) (lf 51132995624981) (lf 51132995624981)) (lf 3375377) (lf 1117012562409111576))) (node (node (node (lf 1122313) (lf 7896161322331974303790) (lf 1122313) (lf 1122313)) (node (lf 499763) (lf 972891877848776712) (lf 499763) (lf 499763)) (lf 7315726437) (lf 3309941)) (node (node (lf 114908697043081) (lf 860268902083624972) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091067) (lf 801722104512135188) (lf 16980091067) (lf 16980091067)) (lf 112434676557187077582389332) (lf 1135043458626453624)) (node (node (lf 51131384569877) (lf 1004418177570586674) (lf 51131384569877) (lf 51131384569877)) (node (lf 14027415693) (lf 846774590507466800) (lf 14027415693) (lf 14027415693)) (lf 140754468896956) (lf 864783491727163416)) (node (node (lf 1035927981531660455) (lf 5460866824533992112136) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1098997070630109332) (lf 7674737350748855124028) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162411) (lf 9150404801462079504412))) (node (node (node (lf 9597722763) (lf 9298276005921082507318) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 765688908641288204) (lf 135801968418983) (lf 135801968418983)) (lf 1108016365720617126) (lf 878301992559493136)) (node (node (lf 14161240211) (lf 1099000914021089292) (lf 14161240211) (lf 14161240211)) (node (lf 4362477601) (lf 7674737328758622568468) (lf 4362477601) (lf 4362477601)) (lf 16712130803) (lf 9150287701274697891856)) (node (node (lf 846764701413179532) (lf 122608163815484) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8781650092016033906830) (lf 14496071728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023615) (lf 837769590141796376)) (node (node (lf 11342758024) (lf 666607517815701512) (lf 11342758024) (lf 11342758024)) (node (lf 16644776150) (lf 108858631045188) (lf 16644776150) (lf 16644776150)) (lf 3506497) (lf 981870487116922908)))) (node (node (node (node (lf 1204363) (lf 9150422822457658785832) (lf 1204363) (lf 1204363)) (node (lf 91277957943849737030778894) (lf 6936777487219280986120) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725987057693) (lf 7248609348) (lf 68725987057693) (lf 68725987057693)) (lf 3424599)) (node (node (lf 9731940485) (lf 981901273442500692) (lf 9731940485) (lf 9731940485)) (node (lf 991273) (lf 118756651892748) (lf 991273) (lf 991273)) (lf 16175194343) (lf 1116999920441557020)) (node (node (lf 5838921751) (lf 1004411579695415334) (lf 5838921751) (lf 5838921751)) (node (lf 127008023109831) (lf 846767996390572070) (lf 127008023109831) (lf 127008023109831)) (lf 8389615731) (lf 9150422809263519252496)) (node (node (lf 4362346525) (lf 122608834904134) (lf 4362346525) (lf 4362346525)) (node (lf 133605361361107) (lf 134154915053616) (lf 133605361361107) (lf 133605361361107)) (lf 3227907) (lf 131954280759320))) (node (node (node (lf 4764803079) (lf 1080963977804431406) (lf 4764803079) (lf 4764803079)) (node (lf 3959873587) (lf 936823494653018120) (lf 3959873587) (lf 3959873587)) (node (lf 106994141370981130044981282) (lf 114356189364304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211625)) (node (node (lf 13892706443) (lf 1004379691844468744) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 801722100888240148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7718199347) (lf 963877535526600768)) (node (node (lf 14698127515) (lf 122606955855914) (lf 14698127515) (lf 14698127515)) (node (lf 7047094281) (lf 846770192997908522) (lf 7047094281) (lf 7047094281)) (lf 68727329366077) (lf 837755296490422296)) (node (node (lf 15302197380) (lf 14967046252) (lf 15302197380) (lf 15302197380)) (node (lf 64327672045637) (lf 118759202029618) (lf 64327672045637) (lf 64327672045637)) (lf 3326229) (lf 138546787385368))) (node (node (node (lf 79790579942186610048679940) (lf 9298113871936450363438) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7852236851) (lf 945830695518486536) (lf 7852236851) (lf 7852236851)) (lf 7315693637) (lf 3187075)) (node (node (lf 936836693155233932) (lf 1004396184787566604) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 139101174472861) (lf 7453331363877431509012) (lf 139101174472861) (lf 139101174472861)) (lf 139104933028069) (lf 837748699420622864)) (node (node (lf 85837127663781805736280076) (lf 105015306682418) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1704076) (lf 97862709297200) (lf 1704076) (lf 1704076)) (lf 115457138689183988937637950) (lf 131952669949976)) (node (node (lf 1384489) (lf 630578720796672008) (lf 1384489) (lf 1384489)) (node (lf 12618104422856248573974) (lf 909830485801779260) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3359023) (lf 9297996768450533867548))) (node (node (node (lf 13624270987) (lf 1116994970223116346) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974220062870) (lf 118756651433996) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7315742795) (lf 107213658325016)) (node (node (lf 1946361877) (lf 1004406080929234964) (lf 1946361877) (lf 1946361877)) (node (lf 140750441922748) (lf 936830093333495828) (lf 140750441922748) (lf 140750441922748)) (lf 16577880279) (lf 7084306408210998558736)) (node (node (lf 1319067) (lf 1099000917242314812) (lf 1319067) (lf 1319067)) (node (lf 53331750412305) (lf 134148203774000) (lf 53331750412305) (lf 53331750412305)) (lf 9445859000902036996286) (lf 100062001020952)) (node (node (lf 10994736881380117200906) (lf 6936723444023752441864) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133398212635) (lf 945870276460675140) (lf 51133398212635) (lf 51133398212635)) (lf 3227973) (lf 131951865102364))))) (node (node (node (node (node (lf 286725) (lf 9298275991627431346204) (lf 286725) (lf 286725)) (node (lf 15772115115) (lf 7305676339897124077576) (lf 15772115115) (lf 15772115115)) (node (lf 1126021967331868826) (lf 1098992666072973380) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3457353)) (node (node (lf 1155085) (lf 1080980471687053376) (lf 1155085) (lf 1155085)) (node (lf 991287) (lf 9002857861673805905932) (lf 991287) (lf 991287)) (lf 16846250187) (lf 105557613084696)) (node (node (lf 117108525670547) (lf 122610043224084) (lf 117108525670547) (lf 117108525670547)) (node (lf 581699) (lf 118757188665364) (lf 581699) (lf 581699)) (lf 2039929) (lf 1080956279209656336)) (node (node (lf 1269911) (lf 14967046212) (lf 1269911) (lf 1269911)) (node (lf 16174948497) (lf 108858899480624) (lf 16174948497) (lf 16174948497)) (lf 8657838145) (lf 927843783054671896))) (node (node (node (lf 4630585349) (lf 9298023796645367906344) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 9002812823478508863496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778319) (lf 936857581124190278) (lf 778319) (lf 778319)) (lf 3408225)) (node (node (lf 10537246853) (lf 1135039061720793172) (lf 10537246853) (lf 10537246853)) (node (lf 8120508441) (lf 747678905225494548) (lf 8120508441) (lf 8120508441)) (lf 16040911055) (lf 1116999921649516590)) (node (node (lf 14429905047) (lf 105014501376038) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575395639430) (lf 1098969576328691750) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980599019) (lf 1080977169930895376)) (node (node (lf 4362346513) (lf 122609103339594) (lf 4362346513) (lf 4362346513)) (node (lf 8043744303020015894674) (lf 134148204101680) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211529) (lf 131955220398104))) (node (node (node (lf 13355786375) (lf 7822284274044454305838) (lf 13355786375) (lf 13355786375)) (node (lf 133602945163411) (lf 1098953083654275080) (lf 133602945163411) (lf 133602945163411)) (node (lf 1925351) (lf 14496366684) (lf 1925351) (lf 1925351)) (lf 3244397)) (node (node (lf 1187857) (lf 122604673859592) (lf 1187857) (lf 1187857)) (node (lf 68723570860061) (lf 945837291111579668) (lf 68723570860061) (lf 68723570860061)) (lf 16577880243) (lf 1135014321366990912)) (node (node (lf 14698373275) (lf 14497079344) (lf 14698373275) (lf 14698373275)) (node (lf 14698537163) (lf 93464662933546) (lf 14698537163) (lf 14698537163)) (lf 139105067245757) (lf 85768349646872)) (node (node (lf 100617059377319) (lf 134153237332060) (lf 100617059377319) (lf 100617059377319)) (node (lf 134704738771155) (lf 909830483788464188) (lf 134704738771155) (lf 134704738771155)) (lf 3522845) (lf 1080956280014962716))) (node (node (node (lf 92368171745412) (lf 9298276001523035996206) (lf 92368171745412) (lf 92368171745412)) (node (lf 7852236821) (lf 74774039298056) (lf 7852236821) (lf 7852236821)) (lf 7047274535) (lf 3539325)) (node (node (lf 10134659219) (lf 1004411577950584844) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 891794094777991188) (lf 516143) (lf 516143)) (lf 1135043461982863572) (lf 131951059206160)) (node (node (lf 88521223348365) (lf 105015977476156) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912858300615) (lf 118759872757808) (lf 114912858300615) (lf 114912858300615)) (lf 2105535) (lf 864786790262095896)) (node (node (lf 7046766631) (lf 6567707497755597504520) (lf 7046766631) (lf 7046766631)) (node (lf 9076798002144061571270) (lf 1098981670956793916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326257) (lf 9150449837458353291292)))) (node (node (node (node (lf 1106053) (lf 9297942731852075089960) (lf 1106053) (lf 1106053)) (node (lf 12684976269) (lf 74771354484744) (lf 12684976269) (lf 12684976269)) (node (lf 68725987057755) (lf 14496268356) (lf 68725987057755) (lf 68725987057755)) (lf 3440975)) (node (node (lf 1206980094170578948) (lf 1080983770221985856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3691323417) (lf 76972793823244) (lf 3691323417) (lf 3691323417)) (lf 200118431989860) (lf 119859854393368)) (node (node (lf 116558702747794) (lf 122605479493652) (lf 116558702747794) (lf 116558702747794)) (node (lf 1663171) (lf 81370840530964) (lf 1663171) (lf 1663171)) (lf 136905775554777) (lf 7822203192758487072784)) (node (node (lf 1237135) (lf 12818677828) (lf 1237135) (lf 1237135)) (node (lf 63228026200147) (lf 118761215098928) (lf 63228026200147) (lf 63228026200147)) (lf 17249018097) (lf 131953878056984))) (node (node (node (lf 9463472261) (lf 131952670408744) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622097) (lf 7748479262460251439112) (lf 35737416622097) (lf 35737416622097)) (node (lf 12986944728738600452128) (lf 108858631225414) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3514795)) (node (node (lf 5301739535) (lf 1135026961187078234) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648923) (lf 747678908983590932) (lf 103916399648923) (lf 103916399648923)) (lf 17181843694) (lf 107214598307894)) (node (node (lf 1269787) (lf 1099000915765919782) (lf 1269787) (lf 1269787)) (node (lf 4765294601) (lf 1098969576329019430) (lf 4765294601) (lf 4765294601)) (lf 16846315707) (lf 1116971880478933008)) (node (node (lf 12953329821) (lf 122609640210514) (lf 12953329821) (lf 12953329821)) (node (lf 1744981) (lf 891810587452407858) (lf 1744981) (lf 1744981)) (lf 3260685) (lf 1117009263874179096))) (node (node (node (lf 13355901063) (lf 7822347324439237607470) (lf 13355901063) (lf 13355901063)) (node (lf 133053122240658) (lf 891787499989942280) (lf 133053122240658) (lf 133053122240658)) (node (lf 1925315) (lf 134154915053676) (lf 1925315) (lf 1925315)) (lf 3482023)) (node (node (lf 82209907429036952849072140) (lf 122604674056200) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107741) (lf 1098959680723877908) (lf 8389107741) (lf 8389107741)) (lf 8389599349) (lf 16107724896)) (node (node (lf 33537319477261) (lf 1004406082942500914) (lf 33537319477261) (lf 33537319477261)) (node (lf 14698504331) (lf 1098997067743658026) (lf 14698504331) (lf 14698504331)) (lf 1153060609606975676) (lf 783718697226534936)) (node (node (lf 127005875314855) (lf 134153237332072) (lf 127005875314855) (lf 127005875314855)) (node (lf 134154915848402) (lf 103361072889916) (lf 134154915848402) (lf 134154915848402)) (lf 3211559) (lf 7822203199355556839452))) (node (node (node (lf 2885787659) (lf 8043708257722201391158) (lf 2885787659) (lf 2885787659)) (node (lf 3691307031) (lf 747674508521160716) (lf 3691307031) (lf 3691307031)) (lf 16577781959) (lf 3506559)) (node (node (lf 12013723795) (lf 122604942589964) (lf 12013723795) (lf 12013723795)) (node (lf 1564847) (lf 81370035027988) (lf 1564847) (lf 1564847)) (lf 8121147479) (lf 7084252365015470014480)) (node (node (lf 846764701413228692) (lf 105015977672764) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8781650092566125297862) (lf 108856349327408) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056383) (lf 131953072652312)) (node (node (lf 57727649128457) (lf 7453151213295266594824) (lf 57727649128457) (lf 57727649128457)) (node (lf 136903762043093) (lf 936857579513495620) (lf 136903762043093) (lf 136903762043093)) (lf 3506491) (lf 954848889352650780)))) (node (node (node (node (lf 1138823) (lf 1080963977401778216) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 74773770403848) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725718605853) (lf 6980075588) (lf 68725718605853) (lf 68725718605853)) (lf 3277139)) (node (node (lf 10537246859) (lf 9298276011418640646208) (lf 10537246859) (lf 10537246859)) (node (lf 532505) (lf 891789699013197836) (lf 532505) (lf 532505)) (lf 1957999) (lf 138551552344088)) (node (node (lf 1237015) (lf 860290894061338662) (lf 1237015) (lf 1237015)) (node (lf 5839118407) (lf 91266444820518) (lf 5839118407) (lf 5839118407)) (lf 136905708437720) (lf 1080963975791165456)) (node (node (lf 1318945) (lf 122610043633734) (lf 1318945) (lf 1318945)) (node (lf 120410953392339) (lf 1098992666072973360) (lf 120410953392339) (lf 120410953392339)) (lf 3187075) (lf 954868679756480536))) (node (node (node (lf 1155205) (lf 9298275998224501112872) (lf 1155205) (lf 1155205)) (node (lf 1369121227842846736) (lf 846751503984590856) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 876645) (lf 1098987168515063878) (lf 876645) (lf 876645)) (lf 3309923)) (node (node (lf 11745239183) (lf 138554572243040) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150620029098) (lf 972870987932844052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1990771) (lf 1116999922454822970)) (node (node (lf 10537361555) (lf 1004411579963850794) (lf 10537361555) (lf 10537361555)) (node (lf 7047094341) (lf 118758664699946) (lf 7047094341) (lf 7047094341)) (lf 9298289549712696230074) (lf 756690501989793816)) (node (node (lf 352291) (lf 14497079400) (lf 352291) (lf 352291)) (node (lf 64327135158341) (lf 891810589734125618) (lf 64327135158341) (lf 64327135158341)) (lf 3408145) (lf 1135026961187029016))) (node (node (node (lf 1677860873) (lf 954858784957300782) (lf 1677860873) (lf 1677860873)) (node (lf 417813) (lf 936823495458422792) (lf 417813) (lf 417813)) (lf 7852597349) (lf 3252619)) (node (node (lf 114909770817673) (lf 1004384090159480844) (lf 114909770817673) (lf 114909770817673)) (node (lf 139100906021021) (lf 9002812830075578630164) (lf 139100906021021) (lf 139100906021021)) (lf 139104933028083) (lf 702640708586242064)) (node (node (lf 51131384569869) (lf 118760075051058) (lf 51131384569869) (lf 51131384569869)) (node (lf 1704138) (lf 97861098684464) (lf 1704138) (lf 1704138)) (lf 1056887) (lf 954855485616750616)) (node (node (lf 1035923583082487942) (lf 6936606350433440595976) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134154714497172) (lf 891816086486958140) (lf 134154714497172) (lf 134154714497172)) (lf 3195179) (lf 7084387479601361141788))) (node (node (node (lf 10403029131) (lf 1080969476167958586) (lf 10403029131) (lf 10403029131)) (node (lf 855784546461073558) (lf 76970377740300) (lf 855784546461073558) (lf 855784546461073558)) (lf 8121032745) (lf 878307490117713936)) (node (node (lf 14161436819) (lf 860278798225293332) (lf 14161436819) (lf 14161436819)) (node (lf 8657575985) (lf 891794096254402580) (lf 8657575985) (lf 8657575985)) (lf 16712130791) (lf 9297861653864642740240)) (node (node (lf 270363) (lf 105015977803836) (lf 270363) (lf 270363)) (node (lf 1712209) (lf 6174572592) (lf 1712209) (lf 1712209)) (lf 1958111) (lf 864791188308672536)) (node (node (lf 1400875) (lf 666607518621007880) (lf 1400875) (lf 1400875)) (node (lf 16644776148) (lf 108858899480644) (lf 16644776148) (lf 16644776148)) (lf 3547567) (lf 1080983767806066716)))) (node (node (node (node (lf 1597579) (lf 7822284270745919422504) (lf 1597579) (lf 1597579)) (node (lf 96218744414351) (lf 801715505026449416) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718556701) (lf 134148204068932) (lf 68725718556701) (lf 68725718556701)) (lf 3473751)) (node (node (lf 10537279629) (lf 9298140914424935563348) (lf 10537279629) (lf 10537279629)) (node (lf 991257) (lf 76972794019852) (lf 991257) (lf 991257)) (lf 16175194319) (lf 131954482937896)) (node (node (lf 12282159251) (lf 909832139229970470) (lf 12282159251) (lf 12282159251)) (node (lf 118211393151111) (lf 936839987327434790) (lf 118211393151111) (lf 118211393151111)) (lf 8389615707) (lf 864770299735310352)) (node (node (lf 6509830173) (lf 122608834936902) (lf 6509830173) (lf 6509830173)) (node (lf 133605361377491) (lf 6980075568) (lf 133605361377491) (lf 133605361377491)) (lf 3260675) (lf 1116998268757737496))) (node (node (node (lf 4765048839) (lf 9150404811357684154414) (lf 4765048839) (lf 4765048839)) (node (lf 3959840787) (lf 118756383162376) (lf 3959840787) (lf 3959840787)) (node (lf 1892581) (lf 1098992666073170000) (lf 1892581) (lf 1892581)) (lf 3228009)) (node (node (lf 11745222791) (lf 1004384089891045384) (lf 11745222791) (lf 11745222791)) (node (lf 1548349) (lf 846758097833033748) (lf 1548349) (lf 1548349)) (lf 16577896691) (lf 981891934036115520)) (node (node (lf 12550627475) (lf 105015306240048) (lf 12550627475) (lf 12550627475)) (node (lf 1477237857751449608) (lf 846770195413827626) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 68727329235005) (lf 864776894657298456)) (node (node (lf 1368103) (lf 134154915668084) (lf 1368103) (lf 1368103)) (node (lf 51132995510293) (lf 1098976173398655026) (lf 51132995510293) (lf 51132995510293)) (lf 3408153) (lf 136355548954648))) (node (node (node (lf 92918464454791) (lf 131953073061934) (lf 92918464454791) (lf 92918464454791)) (node (lf 7852154901) (lf 118756383457288) (lf 7852154901) (lf 7852154901)) (lf 7852564549) (lf 3219847)) (node (node (lf 936836693155217544) (lf 122604942131212) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16980091037) (lf 846758099980615700) (lf 16980091037) (lf 16980091037)) (lf 139104933028053) (lf 864770297587499024)) (node (node (lf 85837127663780156267462668) (lf 122607492726834) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1695823) (lf 97863514603568) (lf 1695823) (lf 1695823)) (lf 2105595) (lf 1116985074618007576)) (node (node (lf 3288670247) (lf 630578721601978376) (lf 3288670247) (lf 3288670247)) (node (lf 119311441748167) (lf 936852083566051388) (lf 119311441748167) (lf 119311441748167)) (lf 3178801) (lf 7600923335263932383260))) (node (node (node (lf 11476885643) (lf 1117024661466447930) (lf 11476885643) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 76972793659404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315742763) (lf 107214061027352)) (node (node (lf 46731190542357) (lf 105013293121556) (lf 46731190542357) (lf 46731190542357)) (node (lf 1153027620231151776) (lf 9002947938064399990804) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16577880247) (lf 7600815242275805528080)) (node (node (lf 1319063) (lf 108864469516356) (lf 1319063) (lf 1319063)) (node (lf 6510223377) (lf 936857579513495600) (lf 6510223377) (lf 6510223377)) (lf 2105473) (lf 131953609588760)) (node (node (lf 12550791339) (lf 972868788104249352) (lf 12550791339) (lf 12550791339)) (node (lf 104576584825608357357961242) (lf 118761215098948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260741) (lf 1116978477548699676))))) (node (node (node (node (node (lf 90119) (lf 783718700582027304) (lf 90119) (lf 90119)) (node (lf 1053944579064422538) (lf 765686710423339016) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1126021967331803290) (lf 118761349333060) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162443)) (node (node (lf 15944059559941) (lf 9150539929242110165056) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362526761) (lf 891789696731480076) (lf 4362526761) (lf 4362526761)) (lf 15772246187) (lf 107215269134360)) (node (node (lf 117108525670533) (lf 122605479362580) (lf 117108525670533) (lf 117108525670533)) (node (lf 614467) (lf 118757188763668) (lf 614467) (lf 614467)) (lf 8121131113) (lf 9150341744470226436112)) (node (node (lf 1269903) (lf 14966030404) (lf 1269903) (lf 1269903)) (node (lf 131955422773392) (lf 1098987168514752560) (lf 131955422773392) (lf 131955422773392)) (lf 17249050873) (lf 954865381221548056))) (node (node (node (lf 1409392645) (lf 9150512894450206359592) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 846751501300236296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827035) (lf 118760544108614) (lf 1827035) (lf 1827035)) (lf 3440993)) (node (node (lf 1155205) (lf 9298276023513268551766) (lf 1155205) (lf 1155205)) (node (lf 1531963) (lf 6936723450620822208532) (lf 1531963) (lf 1531963)) (lf 16040911023) (lf 878304194132918326)) (node (node (lf 963870385950048390) (lf 122606687420454) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466157489704943750) (lf 118758396723238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980599003) (lf 9150512881256066826256)) (node (node (lf 6509830161) (lf 122609505992784) (lf 6509830161) (lf 6509830161)) (node (lf 8929188018558074372242) (lf 846774591044419634) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3178765) (lf 1135020364117164056))) (node (node (node (lf 11208351879) (lf 864786792409727022) (lf 11208351879) (lf 11208351879)) (node (lf 133603213598867) (lf 7674737322161552801800) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990887) (lf 134154915053660) (lf 1990887) (lf 1990887)) (lf 3309933)) (node (node (lf 26939175837705) (lf 891817738707189768) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362575901) (lf 118757188304916) (lf 4362575901) (lf 4362575901)) (lf 16846315699) (lf 1117005970372755534)) (node (node (lf 8043618171440365453450) (lf 12818546736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15772278987) (lf 93465468239914) (lf 15772278987) (lf 15772278987)) (lf 141304224719037) (lf 131951864545304)) (node (node (lf 96218610196615) (lf 134155384815708) (lf 96218610196615) (lf 96218610196615)) (node (lf 119311307530389) (lf 936852081955340348) (lf 119311307530389) (lf 119311307530389)) (lf 3359007) (lf 9150341751067296202780))) (node (node (node (lf 92368641532038) (lf 7822284278442500816950) (lf 92368641532038) (lf 92368641532038)) (node (lf 1387172460931465236) (lf 1098953083654569992) (lf 1387172460931465236) (lf 1387172460931465236)) (lf 6912794663) (lf 3359103)) (node (node (lf 10403094675) (lf 118760074739724) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 936830091722784788) (lf 1581247) (lf 1581247)) (lf 1117027414004498644) (lf 1116971880478343184)) (node (node (lf 103914654638229) (lf 122608163520572) (lf 103914654638229) (lf 103914654638229)) (node (lf 131405666967755) (lf 103360267518000) (lf 131405666967755) (lf 131405666967755)) (lf 2056439) (lf 927837185984806936)) (node (node (lf 57727112241161) (lf 6936642379230459625480) (lf 57727112241161) (lf 57727112241161)) (node (lf 9076798002144061571222) (lf 103361341620284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391797) (lf 9298023790048298139676)))) (node (node (node (node (lf 1138821) (lf 7084369471799921393704) (lf 1138821) (lf 1138821)) (node (lf 1548429) (lf 891787497708060680) (lf 1548429) (lf 1548429)) (node (lf 53332555816989) (lf 14496366660) (lf 53332555816989) (lf 53332555816989)) (lf 3457359)) (node (node (lf 1206980094371930116) (lf 1116998268757999680) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8120623145) (lf 76973062258700) (lf 8120623145) (lf 8120623145)) (lf 200119438647402) (lf 13087014936)) (node (node (lf 116558232961156) (lf 1098983322371915796) (lf 116558232961156) (lf 116558232961156)) (node (lf 1728707) (lf 81371108966420) (lf 1728707) (lf 1728707)) (lf 141303956283609) (lf 783705506442493968)) (node (node (lf 1826967) (lf 14966161476) (lf 1826967) (lf 1826967)) (node (lf 50033483997203) (lf 114355383959600) (lf 50033483997203) (lf 50033483997203)) (lf 17249018049) (lf 1116994970222805016))) (node (node (node (lf 10000343173) (lf 1116985074618466344) (lf 10000343173) (lf 10000343173)) (node (lf 35737416572945) (lf 972880882732335112) (lf 35737416572945) (lf 35737416572945)) (node (lf 12987084341976450695200) (lf 108858899660870) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3539297)) (node (node (lf 5301985295) (lf 1135039062123446362) (lf 5301985295) (lf 5301985295)) (node (lf 138001394393267) (lf 9002758786880050085908) (lf 138001394393267) (lf 138001394393267)) (lf 16175186128) (lf 131954483052598)) (node (node (lf 3959660571) (lf 105014769352746) (lf 3959660571) (lf 3959660571)) (node (lf 7047094343) (lf 846770192460939306) (lf 7047094343) (lf 7047094343)) (lf 16846250203) (lf 1117024658647875600)) (node (node (lf 12953329809) (lf 1099000918718709842) (lf 12953329809) (lf 12953329809)) (node (lf 51132995625029) (lf 936846584397201458) (lf 51132995625029) (lf 51132995625029)) (lf 3293453) (lf 1135023662652096536))) (node (node (node (lf 13356032135) (lf 927837187193028654) (lf 13356032135) (lf 13356032135)) (node (lf 133053390676114) (lf 891787500258377736) (lf 133053390676114) (lf 133053390676114)) (node (lf 1990851) (lf 134148204101736) (lf 1990851) (lf 1990851)) (lf 3228021)) (node (node (lf 82209907429036952849072136) (lf 105012488110088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12953559227) (lf 6936777493816350752788) (lf 12953559227) (lf 12953559227)) (lf 8121131093) (lf 136352529055840)) (node (node (lf 33537050976269) (lf 105015306387506) (lf 33537050976269) (lf 33537050976269)) (node (lf 15772246155) (lf 1098971775352242218) (lf 15772246155) (lf 15772246155)) (lf 140754468946108) (lf 819747494782369816)) (node (node (lf 127005875364007) (lf 134155384815720) (lf 127005875364007) (lf 127005875364007)) (node (lf 118761551708308) (lf 103361341325372) (lf 118761551708308) (lf 118761551708308)) (lf 3227943) (lf 1080959578549895196))) (node (node (node (lf 5033271307) (lf 1116992771199860790) (lf 5033271307) (lf 5033271307)) (node (lf 7986405415) (lf 747674510131773452) (lf 7986405415) (lf 7986405415)) (lf 16577781927) (lf 107214597963811)) (node (node (lf 14161207443) (lf 122604942622732) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 81370840334356) (lf 1581121) (lf 1581121)) (lf 8121147447) (lf 7822122127965194256400)) (node (node (lf 846764701413228684) (lf 122608163717180) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8191291231262545068174) (lf 114354578554928) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023663) (lf 1116988373152940056)) (node (node (lf 7046766601) (lf 7674512142180183867400) (lf 7046766601) (lf 7046766601)) (node (lf 14564376788) (lf 118760543928388) (lf 14564376788) (lf 14564376788)) (lf 3522875) (lf 1080980469271134236)))) (node (node (node (node (lf 1204359) (lf 9150404808059149271080) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 74774038839304) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725987057749) (lf 7248511044) (lf 68725987057749) (lf 68725987057749)) (lf 3424597)) (node (node (lf 1155211) (lf 131955220545614) (lf 1155211) (lf 1155211)) (node (lf 991297) (lf 891789699281633292) (lf 991297) (lf 991297)) (lf 7449731119) (lf 878301993364799516)) (node (node (lf 3691192343) (lf 105014501081126) (lf 3691192343) (lf 3691192343)) (node (lf 6912860231) (lf 1098969576328527910) (lf 6912860231) (lf 6912860231)) (lf 140754200477912) (lf 9150404794865009737744)) (node (node (lf 2214830105) (lf 122608834805830) (lf 2214830105) (lf 2214830105)) (node (lf 133605092925651) (lf 115454895603760) (lf 133605092925651) (lf 133605092925651)) (lf 3195139) (lf 963875879145439256))) (node (node (node (lf 1220741) (lf 7084369475098456277038) (lf 1220741) (lf 1220741)) (node (lf 1369129474381381648) (lf 9002857859474782650376) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 876647) (lf 118760812642378) (lf 876647) (lf 876647)) (lf 3342691)) (node (node (lf 13892722831) (lf 1135043453861691488) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029082) (lf 765693306687799316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7852679251) (lf 927848738507571264)) (node (node (lf 10537361547) (lf 118760074985514) (lf 10537361547) (lf 10537361547)) (node (lf 5436383241) (lf 93464662769706) (lf 5436383241) (lf 5436383241)) (lf 2072701) (lf 783712100156669976)) (node (node (lf 1384581) (lf 14967046248) (lf 1384581) (lf 1384581)) (node (lf 46734814781461) (lf 9002902918560800620594) (lf 46734814781461) (lf 46734814781461)) (lf 3457297) (lf 16106913816))) (node (node (node (lf 2751602697) (lf 1080980470479093806) (lf 2751602697) (lf 2751602697)) (node (lf 958515) (lf 936823496263729160) (lf 958515) (lf 958515)) (lf 7047258181) (lf 3424633)) (node (node (lf 720655664502898824) (lf 860278797688422412) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953559197) (lf 846758098370002964) (lf 12953559197) (lf 12953559197)) (lf 136905641320661) (lf 756683904919994384)) (node (node (lf 85835946946058649289785356) (lf 122610043469874) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13960298636) (lf 891810587452260400) (lf 13960298636) (lf 13960298636)) (lf 1056879) (lf 981877083783626776)) (node (node (lf 1035927981128999046) (lf 630578719186059272) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 134154915848340) (lf 891816087292264508) (lf 134154915848340) (lf 134154915848340)) (lf 3309867) (lf 1080966175619760156))) (node (node (node (lf 11476770955) (lf 9298023806540972556346) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220161190) (lf 891789696731316236) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 13282196222757368004648) (lf 1116999919636250640)) (node (node (lf 7748434236364146507923) (lf 122605479002132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96718788228421268288176160) (lf 891794097059708948) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16712130775) (lf 6420223621556246741008)) (node (node (lf 221207) (lf 122608163848252) (lf 221207) (lf 221207)) (node (lf 6510223439) (lf 6979878960) (lf 6510223439) (lf 6510223439)) (lf 1958079) (lf 954863182198259736)) (node (node (lf 32438747488267) (lf 9002677715489687502856) (lf 32438747488267) (lf 32438747488267)) (node (lf 1794139) (lf 1098987168514752580) (lf 1794139) (lf 1794139)) (lf 3178821) (lf 9150566931048665137180)))) (node (node (node (node (lf 1597587) (lf 864783493874843688) (lf 1597587) (lf 1597587)) (node (lf 131403384971431) (lf 7305712368694143107080) (lf 131403384971431) (lf 131403384971431)) (node (lf 794719) (lf 134148204101700) (lf 794719) (lf 794719)) (lf 3391835)) (node (node (lf 10537279629) (lf 131955623198804) (lf 10537279629) (lf 10537279629)) (node (lf 4362412057) (lf 76973062553612) (lf 4362412057) (lf 4362412057)) (lf 16175194287) (lf 878301994572759086)) (node (node (lf 14429642899) (lf 122610043371558) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575865442498) (lf 118758396428326) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8389615675) (lf 1080969473349386256)) (node (node (lf 2214797329) (lf 1099000917913403462) (lf 2214797329) (lf 2214797329)) (node (lf 133605092909203) (lf 134148203970608) (lf 133605092909203) (lf 133605092909203)) (lf 3285391) (lf 1135012667535654936))) (node (node (node (lf 9597689991) (lf 7084387489496965791790) (lf 9597689991) (lf 9597689991)) (node (lf 7718002739) (lf 74772965261320) (lf 7718002739) (lf 7718002739)) (node (lf 1925349) (lf 118761349513298) (lf 1925349) (lf 1925349)) (lf 3342697)) (node (node (lf 13892706439) (lf 1004393985495842824) (lf 13892706439) (lf 13892706439)) (node (lf 4362575931) (lf 81368424251412) (lf 4362575931) (lf 4362575931)) (lf 16846332147) (lf 107215269396544)) (node (node (lf 14698111123) (lf 105015977410608) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 891806189405896746) (lf 1663051) (lf 1663051)) (lf 68726792364093) (lf 927827290380009496)) (node (node (lf 88859811120685952419553314) (lf 134155385634932) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327672045589) (lf 1098976173398753330) (lf 64327672045589) (lf 64327672045589)) (lf 3424537) (lf 138554572242968))) (node (node (node (lf 92918464454789) (lf 1116988373153349678) (lf 92918464454789) (lf 92918464454789)) (node (lf 499733) (lf 1098997065461956616) (lf 499733) (lf 499733)) (lf 2007269) (lf 3375485)) (node (node (lf 1204243) (lf 1004400582834143244) (lf 1204243) (lf 1204243)) (node (lf 1135012671898730652) (lf 846758100785922068) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 136905641205973) (lf 927820693310210064)) (node (node (lf 85837127663781805736230924) (lf 1098976173398417458) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535523139655) (lf 1098976173398310960) (lf 44535523139655) (lf 44535523139655)) (lf 2105591) (lf 1134999473395925016)) (node (node (lf 26940786663433) (lf 6124985639985762959368) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311441748119) (lf 945859282820808764) (lf 119311441748119) (lf 119311441748119)) (lf 3211569) (lf 7822284264148849655836))) (node (node (node (lf 13624369291) (lf 1135039059975962682) (lf 13624369291) (lf 13624369291)) (node (lf 532535) (lf 9002812825677532119052) (lf 532535) (lf 532535)) (lf 7181262891) (lf 107214597963800)) (node (node (lf 5704458261) (lf 122605479165972) (lf 5704458261) (lf 5704458261)) (node (lf 140750441922720) (lf 972892978165727252) (lf 140750441922720) (lf 140750441922720)) (lf 16577781975) (lf 7822176171160722800656)) (node (node (lf 1319055) (lf 122608834625604) (lf 1319055) (lf 1319055)) (node (lf 16174948559) (lf 118760543928368) (lf 16174948559) (lf 16174948559)) (lf 8658067577) (lf 1116992771199516696)) (node (node (lf 11745452171) (lf 747672311913824264) (lf 11745452171) (lf 11745452171)) (node (lf 138003407855819) (lf 114355383959620) (lf 138003407855819) (lf 138003407855819)) (lf 3293509) (lf 1134992876326617116))))))
set_option maxRecDepth 524288 in
private def p18364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196e24e83708cb3160420d842e8cab03d4264824e8ca30c34664424585d60912326c41f18ed192e1758cd8894f0bb4253462d8772304a310c459192117d62928c92854b0a9443545f1860632ea258c591096107ee0da81fa83f306d40fc41a5834a319a218c41f0861070e0d981c2837f06cc0df41c1836607021a0c3070681086e172821a86230c0c1884319860a0c621c8c30907210d8621283608bdf17d42f741798c5a05e22e1c62d0b8517962f885e48b6317c42d8400b8c42002a2d7c6210b5d183e326860e8c0b193430246178cb2185a30dc6590c3518de33186608c3f198c30f45eb8cc617aa2f3c6630bcd18c633486308b4319a42d046198cd21862305c6690c1517a633485e88c6b192c32846098caa18222f0c6550bc116ae32a85aa8bbf19742ef45c98cb617222adc66b0ab518ce336855a8c63199c2ad443b8c6610ea2e4c6310875171e31b843a8b8318d421d41798b9205e22d0c5c702f1002e2d0800a8b3b1674005459b8b36002a2cbc5970015108e0ce841f0862189433185c1025e0564330851f0a82188c33485e904ba0aae17182aa87fb10841fe43db88460f6a1b1c42506c50d0e183834287270c241c9442f883e10ba216c41f08590436213810c80c307c40304cdf861e337a65ec47f197932a62648ca898f70c0c63d452185c6148264dc4271935044e176811284470bb4111437388560dca200c42708010d46186835086df10ac1b7436d88560db21b8c42b06e109de175827684f70bac13d427d85d609f21d1c30f07450aee17482ba85670ba415943ab861e0eaa1d2c30f07490c96185832487d710a41f543e988520fa21f3c42907cd09d6175827484f30bac13c432386160c8a18fc30b063d0c86185832087530c3c1d443e588520f9217dc2e705f50be617382f88813109c2044405884e1012201c4270805101e2138406864f0c2c1934ceb88be32aa16dc1ad05b531e62148c7899030bac6404cdd805e33740844ce98c4e16fe32c85be99cf111c2714ce1893e12b2629c1d103a6003421e81ba980f06b417e4327809e11c419340b9817a02e40104aff8282314a1dccaff07720ed45754aff95fe0f0460343a7861e0e9a604c12f02b1276e1dc8c088c5f160c20c89db033a18bc0ac85c58bea1712219c41f0865310e24d849908a1195e32c865693b7107c0ce8419085d0a9615289db0ea60a2c3a749db85460a4440742a5854a0a3c150877493a7310c4ed815302aa274a4edc9f3029e276a621c9e713aa05445184c19962230641db8c42874f13241d3486b90d63382672c137012a05a21d3c0f5074d338e186848708a10ade17482b680c300c402180608bb317c42ec486b90d60a7c144881690d7208c146886a99c31dfc3ae82870f39337e07583a899bb005c030446f88de11ac2bd4c938b12324a66dc30f074d336613d812100c90ae617482b899af0ba429482b899ab15fc266854099a706ac04e80da844f0bb41134cd185ce06b417c4cc7998e333a253c2230947129c2518450999f06d403681fa999b3334607833317dd333619c832d1851332e13c81d899930d441b3835a998f18ec2d34cc5806e0422661c5670aba145a660c2e9097e130c15d4cbf805232ea15ac2e9097e130c15a4cbd836a01c40fd4cbb88b60c4265cc45b08fa0c0c0da806d005207ec2e983108bff18842ff4cb788be138a65ac6010b7717c42dd4535888a111c29a42f788e20bda659c58b0a9d0b6e16d8cb18b160bf2657c1af05f9185622c8614995b148c2c3857a81bb0c2c2158429064d036606e817f01b132ae01b81ba995303d41d54ca7804a008c5444ca5861601240608326848b0084634824504f1176e33485da99471894650c6630b81148e292852308a1327e24084aa85ff0b9c2c782fe993b0b9c17f4c9b8a560e6c2024c9985ba154264bc0b501b132562f9862b8c5a18aa290c52102660aaa649c4990af5323e26480f5049905ce05a81af01ad05c60b8817b02e5169621d8c8f0921146632e85a48a2b14642af8514992314e42484c8f8c82196c3184c8d818a018a645c47b0919322623e848c990f00c40314c858922320e2fd86458caa191263fc1490215174e63f85d29903140c092827898ff196c2fb4c7d802a003c0314c7b88ba00ac1e0831098f3140c09283e698ef06740bc842f0b8e19a431146078c0e196c2d34c75879601a2249c37f091f12742584113893e089a086c527080901a608980110219019e034800d00cd10d62498435091d12ce2e88108895f12bc2b084b298e711ec2484c7188a212ac25f857a8ba3039c0728192844b0bb41124553885612a41b945518aa215742a945a38b461742301c65b0c0d16562ca86028c77196c2e94005800a000c23e81f88c2b14ec248459f8b3e18522ccc5990c75173632e85cc84430bb41104c6f8b9a19742ea45cb8cb6172a636c6290b6f19342db4c6b823e048c0104c698242047401042fd85ce0bf2633c0ab045a033a17bc04f03ad0b8617082f698cb03a412644eb80ba017c01044e589d611042724c6398c6319414e82850ee93196631886b05061e72631c29704fe0a543bf4c6181d2317e261824c98bb05f40c2816e98b7115428384d298b3006422481d898af05fc0c3816e94930cac19c8a4898ab111c12181d898a715942ae82030571314614a82970d25) (ReplayFast.packedGroup 6 0x111c225801b002e332c1a88927134a09ac1fc87789b53158c0c18571084e36ac0798973041e23b40a8890b18ea331401b85170036007c00b8cb7048a32746314743938236a46d589730ac6060c213820f11da36bc48581510e8a1d0c205874109ba1d2414b8c9d0e7936be0c785630ae231d4662851701d20b646d6c27918c536ae12f82531216365c4ae4da98ad6158c6d3c2dd0a9d36960c1818b02db05ac107816c9b47144c1f94da18ad6158c26585489b3f10a41f789b6996b32d40814d9d936e232c19c89849b37010c0324d9981d60eaa6cac429084e36526cbc0e91989365607583a499530c3c65447f1808a0c823f5c7f1081a1faa6c9c533028a0ae2246c45b091903ce3a180f30e8936462c685169b1f149c2004d799af2122a6c6c06f0111362e1fa84f707dd0d06037847b0681165e2e685968bc3140c6aa45cf838208d42f085ce921f161421848f9842a2512478c47d0921234e69e8d8911a6243c478820f04be25e2469cd3d04c6234c107826111f112361888c830919362617482eb124134f617482eb1a79361e10a8232933311f4310494380de0fe41a148c38656250a32dc3c50a2d07ee32d8989118607ea48ac6470b5e24a2463c5d70b5e35d232dc1fb0cb607ec48a88c703f6245419c832d133125f629c8c728bb30f2c087447f88fe176465e48c3922a25f432d83331185196e0f8865a9b0b166423b4d8381a6351a6c0c4e909c60f2c28b48cf8896138a463c8cf0656231a6bdc00d002e043a495c24b0492111c00b81d880ef01dc103492980da0222492c2e905da24762438081040d245e23f8340922b0bac176891388e2013c0ec4911808a0c9247ac07108fe0d0a46bc0f5099209420fdc91d03f6235c014891683f7247400182e905d6082c10789291222245423e8d7b11ea34f448982a903f618ec49286411afd247648e892b11e935fe229848c92570ba4175825504c624aa6bdc2e905d6099412c892b9256244c490c4c30495247617482ed1af6248403481491afe244410588d7011a01ac037891c9aff05246ba80a911ad35d6036808c924324a46bd83ad122e116c2f885fb0c8a2484107820911ae2444036847d1ae935ee4948d7b0b621924490c915124214fc21a4d7d8036043a667c47d199d35ee1048911125211f42d88649091a116c48b491d923a121c1034d79886e11da6bbc0eb021d35d617482e7092202346b9c53702920b7a66fc4c119bd35c62b285730a2535be0188d6d88be06ea32dc2eb05da18c602181d087070e0c32d42e385c6147c3184d6b888e0c8c1cfc39f07d5131e2c684ac898b131c2624d29804202e46944d69844a089c10081c908a134060578d009a83157c2b784ac9a6f103428e8581033a33dc1668d368c3b069c0568d410865186604f816f835605ba307c0ad0c3a1864307862306c6155c6ad4d67828a14cc2024d398b0234e26b2c0b101660082155c12f0a3e0aaa6b1c2d319ad35862c0840d0861357e2c28d5a9abb0b5c17e4cf3834e0dec6794d5b834e0df42194d59835e0bfa6abc41b02b5198e5c1832d16ed150e33185429143105420988a090d70674098840f10d610ba6aac12507d503ce206874a81df03cc07781929aa7003c00a80649aa30ba409c81929a9f04e415c4d4d8e420dec44147b38e660dec44c41358f8210343d940a5814a04d4010459d86fa0ddc39343938986139a11fc35106b108f611f823d0b3a167c1c94d499a9204fc1244d2f895234ba6a4cc8f1a92092a6a5c0fb032e05622e1c5c302b1352626384049a8f00bc0314d45841205ba6a1c11d04e935061b08d3f8c1e18a209ac135020a05aa2f3c417034634e22dec5e70b7934f607482489a7704941f44d39885e34de33185409a6b02b405588509a6702e41134d31861e0c342014d2f8182089a696c02f00c633be00b81088c1b33bc30645ed8b8a056a2e1c5c30bd934ae0ea827a8847106c2114d2983fe0892693c2e30bd2168415581151a4b08e413c4d23838a088c110856f031a09ea690c471009e0c92678c2cf19e119a606086689a3f022468ec5b10c01334e05b8cd29a3714c410282b89a3300bc32e80208cdb06a43364d1781d2043a68ac43f0896139a687c2031a1d187e30f862499e702b406644b1893a12c2678ccf303fa0bf40bd817f19e1344e0bf82fc9a23188c2194d0f84820082686c135026e13aa685c135026e0082658c1af196134262af85670a9d341e2d886489a0b16242564d0389f615ea680c49706c11316262857a99ff164417e4cfd8052023267dc531057133e625e84e68ccb07f4332818719ad33de20d8581086133d62c88ce099e707f42ae85610572061c3324cf18cca15a415c46058c0a18a2089c1130abe3382089c1c504f606340894cef8c360f6a2f9c055019d0296052810702d50b862f982e099db31a413d45f38be618ac2194cd9815e0d8a664c533081132ee1c284ae8137026c0498020992b14b409e8247057519960fe82248b8b17143324c93816a334a648c04303a9101e0a28533080d31de05a822485c316141704c67806206ea435cca302b519b62c282e1192a10c21fec0a106b50e2e098851d07160ff2335c49f044919a625482248ccf00c403246638c6e18922e0c5ff0b8117662ec85c68cc306b464e465d807e01040c9400b801617020bcc1790c65)) (q (ReplayFast.packedGroup 6 0x108e1618422924700a4188491f88b631ca450c40f11410e2e209838a9237164464e48c982422322457c503115d0e7e27d839e85570b141554919833a33da486c303197d242e07c80dc920f0f2466f4383816e0e0a480c06d11f711f40fc48f7805e043a479c5031a7523be0fe8d92886310c469f836291d304ec20248e5809a0c82470c18502fa05aa44bc017023e35aa392c72511c20de444b48e18e4a1caa46ec48106a11c961be83770e49236e234832291b301240c948c9839609ea45fc1ab0166064a198c8d9117e23241998330917f236445f8a3b065e290246cc8db1192236419848db917e28e246cc8c906762fb2198c3311801232619b88c891ab11940e048c986720cb4612433186760cc45f948bf917e295c1958a46917f0cd41948a4c917b10ac05b819291770c2c2388522915f355409283c507d11a2e34584508fbf1f7c08080fb0f291f7e39e80ff0fbd21b616c8cb08fd7128422846098ac215a42a445c1833a05622d2c19d02b515ae214842709820eaa25dc4c309c50bf625d856b05fa122c19988c48af31fac3f6456b85fa0cac48c44bb86560bf625d82fd067210a4215892c8977369448d80dd0916098c491448b83e235ba17ec4290856232419388be83230cac4c240dd81ba04d42b585630852062c21584bb032214dc2a4854f19d6082410781db1ac6236c47788dd0ef211f422988df091619042e582fd11b20c9c0f888e5066622ea17ec465042a09ac0df41918976037417e85750322063c2b185710af209ec2d288e911de236429c853f11e62384630820911be089446d84ad11ba09ac10a883a8b4b15c42b185a50a26145c1e580a900d1169610785a50b8213941e589bb12d614fc4d945c193a2271c29f897a8af3158c0c185c108be3274304856308be15c428b83cb09d2111c26180370af215d40c8818f0306062c2b88069021e005c665822504163512304c18f0ae2138c2618dac8b83169447989d1138e14fc107897a8b4b169429c853d11de083c4bb45a591d2270c29d820f12dd167e12682ba85fb03742ba856b0ac6060c0c584ad0b4a167c474820f04160bf44b782b911260afc43f45a5884e22ba2cfc5630306167c6ae8893052a1efa2cfc95d1005134e4c588028977241c48680dd11aa15d42b581910ac6060c107820b014223ec2a788f7044a12b417e853f08c3224c431822d0e61037609a88bd131e167c6d080dd1266368409a832b0e8624d221dc53909a5037609a80dd087612d448585c1137e261425a890b135212ec4ab877913660ebc1538cb88877037409a898508761194231891e8877114c21d89b281bb06d409a84531b4218242e080dd08c2260c18489970c822402230c1350c12170406e847d08a60c0c014886d087612d423089af075e12ec65c8963054e184a230c45f0796267c27440dd9b4204d42bc85750322063c2b884270856118423284631246117c1e5899f09d2112c2618351002a037448d8225199510ee014830308fa06d421d85c90b4a16ac2fb8d75083a32fa436c1b5006e04d4213842b10da271c22f83cb133e13a425a844b08760d442d5801b18fe35d22e0c47d036a114c49d8303133221b44d583b5096e170465f493b88fa06d422989831276261c1848539096e16924ccc303077626646418cbe934b133c452499f8ad6158c2a782dd00d1263e09a898f0b3d267600d8110931f1d0c4ce832b131d266e30085b11251265e23e863b0b92333c25d84b7054e25443bc8992931722bc4aec40f116924064c78c89126523fe0748108811b0c4468e808c917b23fc4ae89011b4a0ce445e495d865623fa49dc42908561194231892d92320c9c4bf491f885210ac48f83271329248e214842b125a0c9c4cf490b8852109c6cc48ed88520fca468cda5132d21b6214842b08ca118c4918327132d1de6261861381d2093a2cfc08506b104d63bc898b026a23b41818d9f075a167c65f89ca8b3f04d430989c11216262c47680290c0216c42cf808d127601bc6ca46139b3e257430947799b3e184c3bc895d12151de609a88ed02a227022cfc13511da262c01481511ae90e466ba8d1d0be104d64c58d9f0c2604d44db83c5079626b44e0890b025223442cf80450722266c1fc8329134a0d4c4d3459f8c26367c4db83cb121604d4214812911a200b44c5842b0642018c4cd80d30652269a1c8c6131b3e26dc1e5890b026a04a44688391031e15c4213842b008a010c4cd827b062a0a0c4364391872226941a989a70ef2262a1c8c98b0c26367c4db83cb121627041e289ad01c60eb41fc83910b3e272a248c45b092136566d089a48c2726dc2b184290ae2368a304c3c71b29167e23d86130b3e18242fe8343000617c26d2c42908561fc26d0c42708563606040848706a132d6261824e8ef30ca43bc49cf804e038c18483b7196a32fa4b9c42907dd25761e589b6924f10a42138ca88ef3266c3a1c429084e10ac18f8321088a00541a841358e8604d46d089ce826b158c2b887430a26273c4e084270ef204d4266856303060a5c64e879e8ef31eec26687b881e703cc3bc87b108361ed23bcc40f082a1eea3a1c9c10e8636a40c785630ae2117c6d2877904f2130c6c04779806e117c6d485790aea06440c785630ae2109c2158c6112ba094c4b9820905ae0894631851707963654274810f135a) (ReplayFast.packedGroup 6 0x8e432a852108121fda285c1a30f190f6e24e85611b6615bc3d9828305f6327443982cf02fa232413c8655093a22640d1849511b617841ed88a6860f0a7418344638caa1782183c1a30ac2086c6d9856f0de61b6417d8c9d059e05f4692871a843736cc36e821b1b8636cc36e821b053a223a10dcdb3032a127436e81db092a36a43de858310e21dc414b87930e7a1d9434286831a8a02b41bd841b099a150c21189190862189c31186250cae176c305863706c2150428d82850a1611ec23184530b8e0c1c2d1821b10fb00f40e14871832a12746d986dd053a1ef23f2cc631b3e127424a888b0faf23cc0928c728f7b36a46e087e5125a0a546a6878d9492031c0bb41958ac20654330896a8b8b0b246e941959b6615a42b0856f10e236fc17d8c9d057a0b3c16c819502f605f413c82390caa36543eb87bd0f6e160c2e280c90e8e1e3421187be8faf21f440088030fae1fec266851f1a72103420287f490fb0a7407d887d116622e26cacd950f7a1b5436d86e90f6e133428f841b1a7136566ca829d0e35365614e86f28e371c6c3998db71b29376e1698cb89b7f36cc4e3cdbd053a36fa438cdb31bb6377416782d90db2271c3de8871033e200443e88b901f608ec459c8b30b8537766d98dbd1b7e0a446e34ddb8ac20bec6314dc79b8e1c523cfc2c105861f9a3b8c771045a1e7a427c0ad0156213a6ecc88f0e5937566ea88849baf224c11688629bab08b442b4dd3858621d26e3cdc710d1372e6e586768f1f108c3c78dd1859e0bea1e1c0ff09a20f0a3f2c7e5045a1f426e7cdb30db924b6432822d112917163a3878d0f7e04bc20d851f0b8a24b26e6c0f507511b766e68721053a1b726e6c295052e1b9a016c02d00c532ce16c8cb28deb0b2416386f49b971b0c11686a49b931a1c116867c9b8f08b441d4dc5969a08545944dc38f3208b43b5488f90be08b44474dc18f3a08b43b74dbf8e5e224411688609b7b1e6c372822d0ed936d66da849d1b4633da6ddcc9d1b7305f413d4db59b6a0fcc4d78469063e0dac1aa48b3916622e420d88009b6f1cb4399841b0de536d66d9838706d233de1f989ae91170a7414a8883111e212c4458cf7112936ce65d8db28b9f00f42e74db38ac2022c4b547178ad215846d346058406020a2acc1410e2d142e6d4873d0f3e3514266841b0a16156469c436f83e209ea19ec605067902de05b836e9ad335a443a82c10fc536c66cb82d10c2536be0258d549b570e641f34da9835206740d1873c98730b343f14a2f97c22f2419c8a2e94a7294c5fe83391871368e234831e9b4319541e7498b82fa262a6a2c73d059a1e7a64fc3591a8a327a122c8c90489308e1f28c229b3f3144361829d0d0d366636184cd0d891f6e15f82c705921f6a6cac0fb0b851f863cc81970fc131ce1f9856f18e606e462140d9814203626b5c211056e081a304c4e10c1135a616382bf0fad357616382c9100535562bb85690aea15846aa4d5785760b7a616cc2d065a305203ac4c3196d01ce03a80730325012602483229aab11bc0ec4d4588d607ca69dc1010e89036e0be80da8c9b103c098864c98e731cc1f54d1d8ad215842a54d119a22178418584a29a230c3c2514cf783461604674c377062a10cc69f8cd8823702bc1bb811a99bf069c1bd84328b8b171466a4ccd84f209dc09081d4997f136430440db831a036a639cc7307d1183620e860c997315a42b0854e8fd70c8c2f0460f806604222e1c2ab058a04bc2e14555894a1faa1edc119015a0c54307836307b6182c2aa8d109963106407e842d194b33a409543e5861e0c2c1f24c7f861e13242284c73872e0fd2611cc6b07d1030e06181928b4b169421644f198722ff41958c228237046c278460d8a8217140ac44f1862a13c4306439587e60e541fa4c6f871217821cac3950bc1292607d8a4898db160c21945bf824a09f20bbc0fb059a246420d86270c4a16fc650812b02ee1702524c2cd1491150e2c184cd083624641668542989703ec07f87ee9863068c0cf87028b4b328c2d24c258ac215bc289460d8c1a0d8a5ddc1ab11792c1e08c831509da0f6a4d7cccd135d2a7e2e88126952f03c40c94a8f87ea0e541f94a6587b20fca52fc145027a0ea252cc12504f5295e31d890094a323dc00b8062949b2a7c5268a8e855b299460d832d186105d60d3843318da032a0afc0f1055905760ae817502bd29361958a968c5f04043174a4988362464651815e948f16042114a39864e329411040bd864602f41104717827a13aa36cc717053a0a1436c47178e2e0a0c37349d1853a20c24e5c29d0dad270e4e189c7853a0a143be49c390e20a0c3de49c180820faa4ddc145057526de02781d49367297c62583391825269626689a4935f29745248a3c935b2944533832b148926ae02683e306490ab6156824e9353010c020827c934f160c4cfc1a30865265e63781c08c0b1814219498f98962c1c12e8bba9317063406b408f86660ce45fa408b835e3272001c08f0006022a4bdc33717b925de0d5809f01ad25be05a822092d725ac14b82950f7925ae448829d0f35258e10f84aa92bb05ec0c380d692770114191493586d2236a23fcc0506722962183c30708fd24ce2518d688ca312043284245889e091221dc4590875183e1bc860e8c3b0dec30e492d833a355a2f3c5810bcd))) (q (q (ReplayFast.packedGroup 6 0x1622d830305d20bb40028937123a268423d820b11ce24342fb84b9120609941048968897307ec0d98d3d12aa12e42e484651369001630a800511cd18564cc89b0800b116c0fd86150c82191c4a2863b0bfe085400283108c2b11f430a820f12d1213e2148d028f5f06b442747a18ba2043a3c3c9310f5a1eac3d489170dc2163c24987a106f6258c466874105b20b3c3d78a470f0d258e2c882fa929f1cec659493192821ebc4988787059e0bec2c887aa92830b643de4931919a1d0416087a9099a147c437492d8f1e23ca48bccbb0f5523f650c8ba306722dea46dc58f0cc1234621e844709d123360d682d719fe1eaa461c58f180d22e65e68bc7065e2f0a45aca9f032522ce22d845708ba313a454c2eb023a2a5c453c4f904f105a66858168912f310c25645978b2e070241dc8a911a6253c4a088a7112e0ba42bb856505d60bb42568843047620ea454c8a7126226344a08897120218ec320847d1afe2622453c20912ca22a4453894e9153362469e899104ca23f2453c20904a6259244cc01b001e042244bc1fb042a24c2445c987026a220c44588cc911f0a0c6e3400b8366002a445c32b11a1220e19c813490f7265c0fc48738eb603ec3e248718b2212b2437c41b033a34e2428c17d19391f8626f84d708a1050e0a187e0909f0b5c67f45ed86ea0d6a2a0c5ed0a811fa60d782f88fcb12fc26088e8828b051429982b68fb30c343ec47e1827e00823ecc34708a11f5e0a28cc88a5f14ac29784508fa7003c4ce47c18426244a3dec58b05f50d0e23d83428f77319c21e8c908f73135426d85548f6b0bac27c857a8f1f013c3c747b389ee144a3d3cb3f168e0ccc501479195162a4c1958a9a8f1f11c4191478d898a092a25ec4bf097a15ea3c4c45f09d113ce27a84f308a1181e24f84c68a2313dc1f685108683363430383408f0b161c2a44783886a341c001478194262e6419c8b728ef72024382822d10411dce6ea87288ee30c7c6d1876788da15ea021c0210172010c1134763861a0d6239cc73915f51d2622384e68bd317a45b94049888e012234ec69d16ea2e7c1e08ac88e8b0ef45b8473f9282230c4a4473d96ea2e5c1db8ac88e7715a42ae84ac85fb0bf409a473995ce0cac57946e986161ba2396c58111251c9e45488b5082a1fea32fcb9d17020cac5ba44838906197a27dc4fb112d1c8e2818a58873f11c44db4309823e0e7a11ec30904791c6e02289c08e2f011402086f387d60fca374c46908a11b8e0ee81eb164d1b7e0d18ca48dbb004400b80648db7011446d46d986520cd45eb46a38ad215bc1f5818508091a7634e8acd07762afa34ec3bf077a2dea342c22910ad1a0e05a80d68cc711ac0e9465f88d6258a32bc9d90656277231bc339065a30ca30ec071122d17ae565825d16b9002e01e800a8bd32e6c1e08ac68bb71a7436082290d45171e2e385cf94222e4419c8b6e8b8f171c19a833b1419171e50a833716ed170e2e18a15141e0cac50645c38cc60ccc19c8b6c8b832bbc19b89f48b47168c5198a27066a28aa2d1c5a306760ce45e345a392f62f322adc4c91b9910962ad842516ee0ca45c1455b96de2df41958b90834306842ad459d9a7e34022adcda90fc10ed658083b515d9150e5bf8b9906562dca28dc131081e1702212c32f066a2db2211cb990a0e2e6a204c32d15290e660d482e18b0a0b820d0cda90342066c3a2430787ea0e641f942ab88ce173a10dcdd71aba30e20cac21b0e2e086c2b08661032a127424a840905561dc46e084231b9215fc14b87650f32069c1bd8d5b19d2188c3cb860b19b20c4c3eb8c6285570a74204819f032a086c2b08661093a36cc24a8dd90b3a0aac1838d350b0210cc311860b06c60c4c3f24409843615843308dce843715a410d8cb31b9e086c0ca849b0932150c6e084251b92146c20481b9025e114416082970f3218bc65f87948a870a740ca849d1b6615bc6e581b718c6232446d80630fae36d228dcddb0435109639e822d0e6d108e3b3822d0f2510263c1822d0ec50f6e1668722860f1c9c428822d11050aae49687328437065424e8db30ac2086c18383db0f721b8c3a287a30ed6213c0cc842505ca37443dd8745059a15a42b084950ade1e2c097851f05561dec64e8d2702f605f432f827919aa195420280f28557147c2bf84ef0476156c2f582aa87b7086c18383db08120a740cf87fd01f615a42b0856f05060bec64e886f059e05ec0be887b04f208e432a85c3082a10144554409853a22da1edc3071b660a7439643078436065418383db0a36150c1be85810ac212742b484950ade108c39f84cd19be1874312833f050a18dc17d8c9d0e720af4167817b02fa1cec13c851f0caa150420480f2884716042b08569092a15bc48c86230c1613342118d370b4602b41b0833f050a0bec64e82cf02f605f43c4877304f2195420445a38ac237443c245438b0215840ca849d1b6616743c787488a370f6c2b08195093a15a424a856f0f821e9c2c18cdf0c3a188c19f82850bd20bec64e8781057a0b3c0bd817d0f2209e411c86550a4210243da43db832a12746d986d50dce1ba436f858306ee15842118dd10db50c1e14e83070346158410d8195093a36cc2b484950ade0f6c2c0859d0a161fa4219861d0c460cfc14185e905f632743e982bd059e05ec0be87d904f2) (ReplayFast.packedGroup 6 0xc3c00585e1085e0c5c0668291070a046433983750b060c343558359015a02140ba40cd86160c3c00585e10cfe0a3c33d81a3076e10bc18b838506ea107c31485b70ce2069c066849d1a0903363388375034616241868689015a0d64042838f019910be185830f0016178434882910d5d107e4d389310ce1002e22684490016110c227829d0d150ede00586c90d1e0c2c18785e105221ab21c7c95509590db600c801307e6018c1b6438d90da367a1a1c1ab013a1a0a005ca6500150d061958abe862f0c341aa41a383461b4c14e869483470c341878d9f06861a4c16b86cf0d3616040d182cd083603ec21786251942146c1a083168687133414e868f05ae19e4166886f0a3e14741a14363892e33a2060c30b01820e0c2ed4343861a0c3c3404341858a302218bc6b50fae1b2a180c4f904ed002e1b683b7001613b40f88b73181e2c7c1808c1304c20c5c5e4430180160db427681f1163e303c5b983b706020c5e608820905162d0a180c00b16e6113c5e4836305e20c02005c30b061a002c610832b186d0c0605b87bd196d002e005845b08ae3122005c36d0032004c20f84ed03e2323423d83b700de00a4180830b061e02241a085a70b62180c30086490686248c6bf8c3f18522c9c1c6838f062e002a20fc30b18560cac624413982720aca1dbc41f1516303c1db830b17de0db4069832f17f9107e1db836d06161e4406984f106520cd4614436397920d8c5b943e58b4e180c4a143b794560db21c5c58f195d0db618589ae86c70af417880b706bf163c17d42e388b6322a16ac24f03fa348a099c3f911e904c6233887c825b2c2c1db8c408217144c2b3854a816f0b8c05b83850d8103f616a81390c3102de35f830b05c60c3405b86b706ee056c35080af092e107c07e86c505ca0c3c52c812d02621af434c840f033a10b4311860b0b420d8c18a810b0d7504c604f835a825b03f43628a590d7a0b8c096813102661a6435982d50c310b8e36080fd0d8a162433a830d14b21d8c1aa86bd010a1afc1ba81a701521a64098840f0b4a0af42a7852905821aca08cc37f023103f607e8a130d3108ce103821082330c2c186836c81fb03f435f410b8bc21aa408b868681fb042c07e86c30afe08cc0ad86a105ca0c34187841f033a106c21786230c5618cc1718a568217056c350830b061a125424b86c114061ada07ec35f0d7e160407e810b0d7a0f9435d815b0d420b9432681190d0d0d7e0ad86a106160c3405580af0cea1adc1c080b682171afc185830d061e1f5c2008d310ad2061c1b986b70d660b1420d81490a6e0c2c18682df148e2f541af8bd881fb1afc0ce8581061a0c3c35c80fd0fae1acc09782c50a3e183207ec6b90d7e106c0ce8149003e004c185830f0d7a0e2c35d85e10d521a1c085811701fa2bd45768329065a32c21c5c41b033a16041c5861f085d1a361f78d8b07d5056e0ad830d01420d62340c68d0fae1a02321c6d10b061b321f2c3ed07c9056e321815a941f13742a8464381820c341aa8cf5070d13be18585c289db110c00981ba82b7056c24f86c087cb13dc1f2423386160c3c27784ed0d52178435d415b8d8219d406086b704260c3418786bf034e0dec1ac808501521a6411986c5141e106c3128ca102b6131c54a4233861a0c3c29b8233081e2a4a119c37b034e02b421686290b6e33cc0658057152e08cc21a85df0c852a5e1858c2f065a305a507c9191ac2283a54ac6b30fae1af46cc8d368c1b0404268860c9527363c35e4a59861a0c3c6c740c18952030252bc6b30a3a1f5c35e4a0f8d7a283c34c40c186160c34060837294570064009806294270c34054835886db12741b64a1187660ebc4f44a0f827634c2506c33317e1280e1bf836c8aa703042a949dd996a1954078810c93b313e413c817d05fd270621e8447112d26f61bf878e9373143c2c949b7923a0d62488c46d0a062442302c1410c0926d62c385130a2e13741f746db893a1b6a333c0450ccd203e14a80c38506203a039c0730185224e398822f112526c662581010e8d265e4cb875a934313e42c38516919f10fc467499d8de208b43e7497b82fe1584112477d8efa0a0c4bd49978dca08bc3cd499189820ea24c6c4f71b5526262b785610a2d261e26a84db08a10b5e16b8cd092f709fc3cd483d850620f2448c8310e5e08bc44848d58e5220a4117888490ef0b3443b486985be08423bec77d052a21a20fcc21508fa235400381f892d324340148d1e911f223c6de46858d0a2212481c44b120525964b2822b04521c7a4b2c711045e21223e9c0950fa5255624f81948f2b1e1c3ca49458caa320249bc0b5044d14463f085109263069c63645bf8a0616fa463c8c7199d245e10285310575240e10084a691f30d9447245cd8baa177c11a428b83c2119422985c9042a17542e685990bbe06fc23b828b1b0d239e1098900919b0d943c747d597ca0f045e5415b825e0b140ad446388c6320230ac43f089613a22e4c215120112e62b685650a9d0c0e3ed879f0fa9001641d8005137108361dd8922800b0ba41758005137a08344908954841b08341078302841b239c014820d126e116c25c8149042207ec17482e705be14dc47889450c82085452b44b983f635d42d3863b11f22402106c20d0607094c4b4420d85da0ba448e820d06b1001600283bb1361)) (q (ReplayFast.packedGroup 6 0x12e0258047032514760b08192876b00bc17e43b1876a0ec458183bb15d10ec61d783b115e10ed61da8b108a3701f40c9441389f2144a162c51f058a21ba06ec19308260bf2026c0dd0099110e06e8442867b037419e40cb81ba032a288c0dd0f1901ce06e807289e7037445a44ed81ba1e82275c0dd115112f606e84bc898b03743b844b381ba1ed2237c0dd117d10ae06e84c4885303746a840ef81ba03ba213c0dd0cb90f4606e85f487130374237430d81ba0c3217ac0dd05e90bf606e84b284d703742e841e781ba15ea0c9c0dd03250646097851f0a81063e06e81610965062e06e804d0645060e6de80ff0ee505b610a8450826b003467740dd9116242c06e813502da098c4df416d8ae2158c09a851311d904d609a8571031e0bf40de827b0aea158c214818307e60bfc256877c826b04d417e81e501ba05b40c883ad085210ac2758985071213b413585f70b9604c43f8899482db05b427988c50a220bf409a84f31216037428d81510316060c042816b03ca06441d68571031e06f413d802707a216e42e58da5084e25fc0f389508a37037427988e3041e097c4b3451181ba13cc131899289e713cc01580dc89e706442b184290ae2242c27982fd0a2113ce48581910ac610a42b881bd09e6144628983f307ad13ce2b8818f04f6037409a845703220eb418886010b760f440a4815102a6109c12a894d041e237a213c45f0ae2063c13d85750852062c213842b098609341258017064211cc16a82051ac603ca1e8c10301be0384071856b18be254a1c4c191079e249c4ab41e784d604c20b6c0dd0322158c2b8816d03ce0e2432d8512871305b40f3892708520fcc12a895683cf220c4c1416d8306014c07c81350852062c2b8842707120f4417e81e709e60fe4288851b136a05b4079451b826a10a41f9874306662652288c883130113ce17e81bd084e07cc3ab43d18322158c21485710a260fcc1e844f18142019a277c02f021113b622b802b062106464b98d9d026a06446d2899489d7232c0948904894f15bc26344a3845a08bc40344978a560e84474404d809a236219ec33d02d5027e0d5809f08d3104c0b540bf817e0082228c5cd1201113e231878f0e45113616e81708893130c22f8cb5049600440e281ba888711a43b3400b8016261a21cc00b138110d60058d32885f002c481442d80161442210c00b0fc1107e005852e883b002c44b41438016050a0b4c00b02d1010e00580428827002c68543fb801613ca1dcc00b19d90ede00587b8871f002c687438d801615621c2c00b1a190e0e005855486ef002c694436f801635921b6c00b1265029600580a486c3002c251433d8016346204dc00b01350c5e0058c42861f002c253430d801632b2185c00b0a450bd60058c7085e7002c63442e5801631aa170c00b09d50086005802085ab002c22842bf8a7210d2147c4390c4109d61698664848b149c2a441a5872e069211ec3ed1319083622e820c83ef07c43dd41a98b0a1cb205cc00b017105de0ce8176834f13f412241a5888e1faa0bac1971491056e15f879e82af19a451c412d8ac2344a08dc37d0cd9045e13b82750abe214207ec3dd1a41032e286850f0af5030627a8472816f0ee4096862c810f104c20e84191159007e4b2877a803b0074513833317990076196832b1465006600584d709be24ca009c4970235002e276800b0182021c00c801d089a004c05b8063062e0dd4069868f03520b8415e8211003e0b1c16482070cf203f434a40b7818213ba005c0b70016163c04581170183021c0058019002603040ad80b70b1e022c17d867100c619f4115867b059e07cc0658c588183021c34880c10c0e002a060c0870cfa0304043822d0ce10306177817501820bd41798087089e110c226844906160c3c33d86890d1e07ac0f4828706ee0cf433f831502ad05d617a82f3010e113c221844d08920c2c187801f04fe19f433f85e10d221a2c1c1868906c61a3a0abc5e10d15007e043800b089e007c13f867f038a0b541804087810e002c6ac81568233163428940cf89f20dba065c00b089e007c12789d8810f13b4065808702b60a2400581190016113c00f81c5019d021e0ba808683470ce45a541758196002c227801f049e27640abc295016d033e1278300810f032c0d180b70506006422481d9003e113c128801d089a081c00980630d4e05d4339869f034a033c2da8ca10d2e04bc0cf866f003e004c185830d061e042416080fb13c2352c4ef89ed13e227ac4f2815703ee28441fc803d010e08f20d2c8db0015033e055819f003e004c1858697021203ec4f089df13d227ac10a8329019d068e00c801300c60c2c14481750ce61a7c0d181a506ea0cc20d1c5b70c52357c35641198c0e1aba065c2950195045e00c80130616018c2e140cb801602dc2c780cb05f5033627c827a81970b3c05b40ad8ade0faa02aca3f14960cac530400b80161b3c00581a3061a03341ac8085015a19dc08c86c706f6155c628815b0d4a02ac1728693033e2964365842106160c3c1b685e100aa1ac406581170b6616dc2d0860b0c520d841fd842c8233033408c8642819b068c62880b700162964365830d196614a41ac86b5010a02a434d82c110d502b61c681a28017002c2178317019a02b41c2830b061e1784148817580aa19ca056c3b70616) (q (ReplayFast.packedGroup 6 0x1b74277835b00ce035401780650846043c0d682b1078e0f2c2e68d7111d2109c0b1838106b23604108442381861b740d684fe85631e7c27f40c39ade030a143c5270aae0d6211fcabf075e2b12061c0c3047e019c1ad83810562356434e828685630d6c17582b107de0494363872319021e3c37c85e085630d6c15887f10a850ac6175812518f216fc37c86c6818735bc1ad83950dba08fc1f68067070200c463380651b361104020815f049a356461280430bd61dec009c6cf0186004a0afc0d501a20bac27c86bd0d8e057c12782b104210e566b783d6847f08fc1fa8d6f0eae019c06285e90b2e2e6453d8b7304121aa4188899b166908fe6b7823e81e303c407686bb049508fe1ad806701aa08fc1ca8147806213fc17387e901160b5c167855f028d0e5621180310f4a366c3c3875c847f0d6c03383d70062319c032843f008a0e041ca823e85030a043bf47a585320a0c40b477591d20b7a149c29905260a043ba433d8b0e144a0d6c2e709de06b419e8cd08f43130c274479f98ce117c28a46c58b161b12242c48109090cf60b1833c8f3b0ff403347998aae237425947578eae00ac0148a688b0b11f42c246b588423092194c32915ed13fe27f86b5052a0a74411430d89b60c32355c6ab17191e462c784f91b751e363ee8d010f95195e17586568bd717ac5d147878ef62e8c1318aca8e8707740f58b2b04c62ab2100c2010e85148e222843f0a451e0e29f81550f051dee0f28aa504c62c5a342c68510511d56022893487370e6c48e44018eaa1f8a1cdc1451b010a36243835885130e6c200428785120a1c433828d0f291dc66228c0d0656309a23ac80108ea1f123b3c72f10611d8e398822b10c51cbe430822b0e5d1d861b082268eaf29d40138abe8eab1f1411487ce8c97366c3254743839e0b5239bc4fd0771055e1cf847102ad196665d8066816f0eb405b459796ca2e6c1328ac6885f10fc217439180520e420cec19d0cb108f608f823c871306f41c441b38366165a123c29913a104f609e82468e5b303460983bf15d5148e22585228133130c04c46bd93521af238ec12f1a951c3e17982788cfb0ecc33e8c0a8df3132452f8654834b0fcc0d283f48de70fcc18385e08ddf13f413d46e185a6368236fc29d110d1b6614b82950f591b561048d568da7080c15d4247848e0ae2368c0f103250a261448754850f0a7c14387768b3f006c0a0859e828f354c36e806507e6109c38d8a8f028d0e5e1cb871a8d9f09fc14a874e8d9b204c142882e8d9733043c446c989c20c5a123c205048e0ada0adc15b10ed19ee10582b50f11162602f82e105ca03bc1f543dd983219ec4ed83b080a30b941ee8050887329545ff833918750f462c4862b1a8210e430683d100150aae10a82aa8d8f035406881928cf3130c66641d58cf2079a07bc58d0871026626080f68097012c0ea40918122026401046c58a4e079a361c91519111b061a782d48c131824360438983f60e22360ccbf062d100e0a184028d7f061404182f2874f006c03f85b8816f0e9c05b46bd85d60bcc010819301e209f2009c0130f310a2640e8289102116e621385b889ff0a64149829b0f390e8627f8472821b0e8408646bb85d2064a2a5c00b0a95102e20587f88d7301fc0a183508643013419081928d6f2f3c51a833917cd16fe49685be8d6b1d4c14b875c8d671d7c14e88348d630ce450b46af96d2282c19c8b608d5b29f453a832b14ed1aae5cc833516e5049e27b812686832b2c1a08ac08d53115c2298b788d4f13f413c43c182520f041df8a3e8d4b04a453183bd14891a5e34b829d10791a5e34b876e8d43122416a469f81fe040439b4671857614b4338469b87a602dc3c3415d99460572269c4d3083610343fa46998a5a0aea34ac5670d29004e3ba87970eca004c3c94697850a1d8234ac48909f91a4e29989ba8d2304f40c980ed05751a3e37c82830dad190e00a86428d17320469045418a821e92344cc4b13621eaa343c94518f1104e2c784128cff012c0e8465789fa079a157c567055e09e22edc0150bb5102633f865706721022341c325135d1a0661282268cff2a1c546833313ad19f61de83b08cf70ec41e08c188bb700342ed4679909e13fc16a4677802e321a33ac3f50f660fba339cc770ac2022a338c53105a919be0778cda8ccb0f041df8c0c8cbb110c191465b8cb62bbc4fa832d15ed196e32d8339065627aa32dc9e906662b9227ec50109fa0b52242c48503cd193636f899e8c87006c093463399020fca316c2e106de020a315c5650aee12b2156c8b90db22f741958bd2811f0ab40478a430656293a0d1c7a70c56068c502462b86560cb4503461f860e1bca2dac3fb0a25007600e85b51785183661284c68b4b169454145f58b0e152a2edc017008517461f68d208b9b159c2ae85128b73049c0c945b597ae0ce45144247848e0b521f1c4bd05a90c861f183208b670f2c27245a58a0e2a12016c0450059168607480208b3b167407f81010da9167637080fb0ddd161666389288aff0fcc3918c628af70b941f5457580fe064a2b8c1430809100620f84008ad70ee463145638e1e08a438e45599192318a215c42b0499155e2428350880f19542038ca8869b050c1a680828aab050409e80208a83167448c452f817602c41c3452399c60d5a193c365064d) (ReplayFast.packedGroup 6 0x17342a44411863e17821e3ca23143614ec51243c3805e2942186cc8f1ace35220dec1bd03f60c32093c4b3024d0d8e1e38d768627155c27f42a399761df20f6c4f70af500f6233803c815f32ec38184af05461c1c2c681ed0e0203dc2568499085a1bfc1bf86fd19c21bdc057849506ea1cec36b8c3106c6104438486a50b0210c418986d718621c0c38486cf0c4e185c37f86a50d1e31bc1e1441185b210421b1ccbb052a1bea151ccbb139507b665d81ed06c621c415141ed8b1a12b465d81ed0df60a5436b436383da32ec15141ed99761b5c618894119761c0c24f86f7093a1bf4384858106c50786697838683bf077c0f681e113f51e6e1cd82108d631ac45bc47878956170a337c3df0cdd1d7e3af8abe807b085401e887a83670c1410a803d0365110e22183248eff1ae41ac439b87360d623bdc04f00411d2621e87488eeb196c12f801c8ec707541f5445991661d8c60e845918351d8e2298455183d1d7e565833913c51d5e49a85c28ea7009c0d184090b0a023a3a7c53b011d19fe173895d02e619fa3a2c09b13151d0e5bd825b16a909765e88ba704ba2b5a371c03503751b3e2c084328d8b282c50c825b141110ae367842a8d4b1c0c20b87088cf708ac425462d99820b7a0efca3303be2c6a0fcca31018e2a020c7c2410dc506260c4818e827f07840fc410d827e04321d0c4a5074116d617386c480a30034028457980be18b22a5c20f0cf50f061e086a4882b163c2da418f82f6063a208c5870a95102e2bc840b0821103620a87fd100a10343fb46f985f625ec17c46f5820e04140104415882a106c20788b0817302e41b0822483ab157c0ea46ed871209ea09ec24d027a092a33ec67d19011bae0e6827a8aa7154c566825f16d5154e130826315790bde0328248826f04dc041404785ee154c02346e395fe008236ec8931065087e0e3821e86ef071c1bb41d986ee0762368c16702c6109a194c33506511b3e17482488d9b07fc35d46bf9b2e0f5235ec2b302b512ae024891288ff0cac50f43378ec620ca0e8c47f03a20cd419b8a66809319a4024430f861e325435d43db89560fd2110cae715f60ce44f740bd85860b341ed86ea809301243c7843d017904b6110812d04450c2618783090d7702e4110421f843e0dda20ac415116d183e41a882f08361f1a1edc7cf04561f121e6c3d7079a03ac662421b84360f6a1d9c73d07661d12159c0330c1e23fc07382b28d530ce44f340498cd21e3c18780490441198e01b8d168a6b0d1429a427d9b2e3314072827c860719543bc83cc83a3291419d8c1c82b70c0c3ed815a808f0e7c0e88663008e0dca34dcc61191e0f3a34ac37d0e0912ae1f983c7063a0faa05fc4ab03cd02ee05d80be88ff11fc61e43a186360e8233ec57318f119760078d7c89570e24255414f829e2a7232cc7d515b910463ff84110fe515ce2ad8d930ca907562b3856f0ae60752078c0f10499192e425829d0ec918de1318631935a18dc5fb8333183917ae2f5826304ae2b3a2f5cae304aa2eaa2f4c8d70a66156a0c5c02b004a279a026c04d0326062c05d80208a370044127407980f2146a2edc7ad052e1e52277c91d04210a962ed81f3054a163407b8d41095a13bc289849908420a4c39183ee8bb70a9407b858d1a82144c2568499084212740f984ef0e7632740be896305b20b9c22f81bb0f12003426085d387de19741f542a583e60a9448d817d0502350413d42a5854a1c8c1f984ee892312442f843db8dea0f6c37645bf88fa12322cbc18d0d7d0a162e98cbc85030a0414244919906124220ac415115513be25784ef137a26ba277cd411b2212bc27782850e4609ec4d7837f11c9028e26c84e105a9025605180950771155e180829289e30dfc18f446d904608b440542938526051a18fc78f0e460c7c472846d04f513be27884ef13f913f652984fd14ba0cd451e44fd86760cdc60744f183ca078c52e44ef83de078c59342a38dae1c1c15186fa88eb33ec16a42b189fa09da142c2b10eba0a143a742b1853a1e920a3c2b1028d10a6032824e85030a6414d82808817021c20b840a883f172c0df43dd9ace1dd21dfc6050041004e27880128763107c202439585d601946a142f38ade1a52119c43d19cd06b61dc81778abe0bea0afcabd16d609745a9413b8eb61db4114879a81870084032c0ed0da1004e03280131aa61b740d64065802600bc06184ff06b6019c06a80d1002600bc6a986dd00ca13bc02084290f3e0f2c6b88c250d8e176c0b18c67042210fc10340c38dba043a021c3dd07620efc33e40139ade004c06183f500ce356400980c306b60fd436e8d531b160fbc0338667008600c463382e5087e11041f585131ae20ea42c386c70276297c16f82328087004c061804307e9030e6b785150026019c06182f309c9030e0af835b0cb2004c03380c30cce0dd402984ff10da022c3f4855f1aa61b7416b82cf049200c46338d9b184611043718cdb0d661b3434d817708ea263a179c86d09fd057e03384ff0116157c018864a802735bc00941478e9e09fc3a9401386b6051c0af80c300ce356428a83ed05e618c41c0874300250bce0a380438dba30946a980310085057e03381470dba354c1ad803118ce366c179844102bd051e1ca835b00ce03540a344238ea2291c3af42b18532203a061cd530186))))) (q (q (q (ReplayFast.packedGroup 6 0x18f431d85cb0c8a04fc0df82e31566084c56d81811239030e0618cbb0fd225aa061ccbb071608640db8adf03f6279c245805d0efa13e41dc8301019a006c04980b1196a05f410880c30c09086622f8c6713ce2b7c0fdc33915ad07d60fe830e8303081410187368217071c35d406f972a098c5614005800a01bc41d810b006201bc39f804505d60b9c151806282170ce4460406f80de32ec17582e70ef901be31582eb05da0b9c447400583f612e40fd82e912e20b9c0ad883b03f6001449c89c908b60bb4174891d1346082c475806f12e206040a482db011a08641d686150216081a002c1f503f6124c0028210892707d40fd89711212124c04288d304b2256a249c21103f720ec2498029129207ec17482e70412272449c845b0b92175c31d85af0c8235d46b988f08927083c475447992aa21c223ac555192a11d2226cd6d002232d220fc6e3042110360508032867732ec3ad414f829e054c0a88a82829f053c5f142358e5a19941de8c46844308842e08221067608d2201c3c507e90f1e6628d9701ca229a1dfc30b0a9d014600a8050831300140c443a585d21a42144c447051105060a086d2869b0594002851c867b362c2e94335802a0d32144c44105110b260058784858f13743c242b3973a0cd45ba42a98592209416387c883ab07541fd83f284fb359c48e840284ef02d43b0426f816a0db211dc0a10bd908d64fa833513d1089e64381f282972bc40a589f706722c4a0efc365127505a622d86c28297052c5898af106562be465d83a482972c4c0a58afd066a2bc20a5c01303e22b340ef8af9008a321c0688755044e03145898aaf08ca076c0a58ab9042a08d43b68283083e17720a5c01303e2077c57c8045190e0354069803104122b8c3f481690efa35a41c7814a83bf2c4c1958af083af07c40094177898219ba04ac2e50ec501ce26987268067083c04a8033028e01ca0abc40d053a03ca0a3ccd11132365c09cc1770e1d01ce039820f012a04b61af89c281cf2d9c5ad82a9166d0256107809501ce02a463a8b6500d22264107820b0566365c019815b09ba34243878c6281cf083c04a80e704ee2dac12b8b5281cf09dc105820f01ce04e415940e781ce02f61078550812b01cc1378095041601cc691877c812b083c04a80bd19a20a4a05ec6e308820254632843d002633ac039820b041e0acc09a81d70aa202f435781df025a206440a823b078e2ea419c8ba6825b0cdc0968146817b154415980130d7a04b405e833702ad02f605e81578d8a1d0c19c83be812b083c04a820b0dc610f416b82fb0df2365c2af8ccc812b13fc675820f09f20cf42268157012a09f2226c0331a2e1f4c38741578026082c10780a9198a1af411e815700390efe5ae825b1745039e054815a80e702a413b807301cd0c961bf84ae81cf3314072820f12c635046d64073998a039c0728135041e258c002858d092606c4303807284df09dc13742f3834e093a13bc0e901523312137c0a9113204d4019802101ca223c45389c684db157c2b3856f07e1001604288d30c5600142b6856505da0b9c105820f0a9a0284136846104de27144ac825b12d909be17482e70b8a25e429c897484db15942b6854d05d2252c49e8947125e24fc29e82a910fd08664e6853b139100162bb8565095a083c10c809d18ea001210cc2eb18c2086417582ed05ce223c129893c84330bac17682e7111e24fa10bc0c105a90236014808c8287050c1d440c3924a020406141c380ca070c1df8428838701941388575004107062aa8cd682f307ac0f48a32829b0bcc13b414b922209da044cc810649001e27c833c800300041078209178229fc5af8b3908fa001c5128023018e24a42d886491afe2efa003c0011782082459c847d041e29fc5af8bbf051635fc58c864103ee18ec4734001977e2eac0008a7f17660ce419a832b144a2ee45db80451b06097c56a40018002113451280c5177e2ecc19583a5176d00065df800103d62d7a000c44d144a2efc5d5896112be000400381f102f22d7c58c85dd0bc6179423285cb0b5e18fc32481c10386085c10c826d04de2f042298d7f000611dc23c814b0299001e2268013144900065d58007000202242d485df02f32d7c1788236829b05342848178889b2f045af8bab018e1e0c5de4189826a00fc006818902ca109a21bc4371b090b2616682c90f850fc60f380cb19f10e960228c86874700dc6bb42db80de247c6838cfc82171974672410785b60b740838c630b0e042c16d81070526318c1d182dd074a14a405484ef06b10e9616d8107074a318a1d1c4d509b60b741b680a918ad041e16d82dd074615442708d0909ba13fc4648095039a0c2c2a780a9020d0c0e3258297052a1dba083c2dd1a1215442268c5d020e0f2c13c818f0605025604a8c5d04f50e8e16d854909fe0e8c1f88723039a320416e85511a2a130c22f82d48a930b742c384f90a26136c1d2830b0aae073467585488aaf13e404a8c5d01991526371844c874b161c6d343a3934202a41d18c790a920b6c27f844d021e345c6a181cd03e235ec34143a385b613fc0db82db09fe35dc0dc85570af60e8c1d2801b034d15ee64c87e509cd155e16e867d041605c22a4c2db036e13fa24ac5db0db21b7a218cd1d1a09094601081cb04a1107626a841c87c71d2422f83e2885b) (ReplayFast.packedGroup 6 0x2e4c5998027118e0a9c127824b01da0332037c0f900de01d405f825f16c50e2629c8b92867b0e14069816e82cf098412f814a82c7058c0b3819282a3054453c42c9989601a4061424184c62e520e9c1ab08d1047608e8744833b13440a5404783b6011c20989d906be0b3c22640478482076c0a38047033a0d7c16c858f07120b3c29a419d83b6051c120858f0026074c33482fb057a0672120c58f03b6090407b8147095a33840e984990826276422f800b08421e82120c58f012a076c0098273028d0256045838680c3018404a87af0e76318c12082c908c60b441018d4e85931ebc04a8c6309e212ba120c2c9012a01843d78c631902350446481b7095e0084120837f089d089e0db81f10ad501866a082c9067a02543d78cf70ab232ec1648061044d0cf669082da812b16341648d4101ee1834256849908420254464833d0cba06dc1a1433d9a820b2404a88c901ee18342c684ad093210846c8849d095e00b439d817111c20b4445386550679025607b860d197616342568499084235046c882c9020e06e43c481b7098212c40f986db18fa02541f744b18c1a041c07b858d095a12642108ce10f1213046a08d91122636bc1f583ee85931ebc08382c90b1a350407b860d19c212b41498499199a12ae210846c85931ebc27f42bf819a0a4a13fc6091a0907b613f85630e05048e32282be822300dc3c481070221026e4c58123013500b6016860c814f021c3b8402d81ee1634256849908421cec1648d41012e029c0168d9107de07b4251c4c10f1111b62618788805b0dfc3c78cbb005a0a92221c56709ee110a217c03f06e50b6e65d82db044d10b62178736883b02fc25d4109805e351c25e8108876708b443242c788da08bc33d410d8926034406a838d085102fe2a280bf058e136c10784c30a8e1074259838305a604341ac40bf8986117c27380bf05a61de437040bf841e0ecc65d841d0a8e1514261835b07020d6421684db09f212cc4da8d11090a02fc391442d8a8e107426183f307ea140c45784e106f2121437443b388be0eca086c5470986093c4ee810c8767083c1ad83590a8e1514261841d076610b42598317070d10b6261820f06b215142a3841d07660b4c127831f0de51076169892082a30544561410d80360d443cc843f02190ece1c183470cad0de62a3854503cd0d0e2d0870e85b701140f942c18b0e10b211fc3f5037d08d61d9823f0e7906fe3968235037e2c1214fc58d09b6107214bc1d305490a4634584aa85030c7c4d7427f8946207c1158846843f3564140419f8d0a23541098098823f1da408f82951089047e4a0811f0b1e19840cf87cd10b621543b4811f08362464312835f19420b3c1608840833f0264386837d10a9047e42c876901321c340cf811f109a0de442a83f50b0610cc14886271072186c5838853063e23ca08fc85706fe12c442c82971089026e08f809a83b31ea407d87ec813302642768cbb053e1eaa04cc099197620a205ac29504fe1dda04cc4f305b602640f8834281330b6c0f8806909e60b6c0e381c50392142405a84ed05de06e40db836d03b20b8c05080b503720db426184bf036e262c4ae80990daa087c10841d98a2a30941f78c7703b2082c26984fa85b7142427981f3126e262469782db05c202d41f784fb03720db2284c6d909db13b4279ccbb10ad13b6276867304121fa2277c9a5114513b665d888485830b0438e44d38702325a0bbcd0908e60efa002c00502ed09b6002826c898b00145dd43a7800a0e9a0e1c005038512f600286d080f3001403c43e3800a0f8a1f8c00507e1110e002844285ef001417b404b800a012a05fc005017d0cf6002833c809b00140264429800a10a2032c00500c912160028484897300142c44493800a1b1a245c0050b710c86002832081bb001406e43b5800a0ed2065c005019511de002851088df00142794465800a13b2228c0050979109e00284c48817001445e43f9800a11ba077c00501dd0e3e00284268717001466542f5800a0bd217ec00505f909ae002826a83cf00140f34193800a064a043c40b1142021c44e841b113506fe1de81be821b006c68a84e7021a0d421bbc2c101850c3e0cf85f285db1a5441642eb8c621d3c00e42e986c231da173c25b0002099456889e506722b4a12dc25904b6052a16dc00f05b50b8e26d84d504dd0b6e00d86cc84e71e3c19841e986ee10d20cec20902f1057607d841b059a142c0ce80c902b9079600882410e1d078e1c481f283bb24741a98210828f076c009814703d2051c0f181dd13fd078e0f58147828e07bc0f18b14828f27e40f28a148173080c010408996de022410480b9178d022667581db168202e45e3820f1512300c0a38a3b194e031c0b68451163a084c600833317da013c23889130112130c30982a70b09051e2458c0105162c7205ccceb006e117c15e82db05e2130c3098c6101d2051c5ff8181168202e46c9890717f612bc0028849111a085458e83f904e607340e58bf905aa063c2424181871e072c0c042db84a62eba10ccd21047a1dea061c0c315ad04fe31d85cb027d030e10c89e715be0cac56c8031008a030c031421986722b7a0fdc2a5003d06fe1dd814a81872b5c56f86a915be2b8455e80c302962b5c22d8cbb0062004c0ed81b903e21fa455385070efa119413484770c72)) (q (ReplayFast.packedGroup 6 0x2920a0c4d709be004c6ac814d00ba017c06980d101aa054427584f91312330c170816f05be0e340a08605092603c447c84730d8105be069821082a3004c6ac814d01a6034406a8cc302de21a20a6c14d03ae054405f830110da0a8a0a8c0d301a20354009805f029a075c26d84d504ee054402e8211047602e4101838d040a01946b5423b829a034406a8cbb020e0ed426e886d047635a4061423b99761a220a8c5290a8a05420a6c0d501a2034c009805f00ba08ec26c84e104ca0db41c0886d03ae0ab41048c63072a0ac40a6834f05c10ab6069879a84cb107421480650172084211dc86d002634540dc83930372075c11d419d8702004c02e80d101aa0c8c19083810026034c022805f088a1dfa084c10910e903fe07f819c84bb09e42b981810ca9096e12e825b00020994568424f8a7e1f9a124c7470f7e1edc2a0876c848f157c6dc4245890a0d6211fc0ff1a7508ee1588c62846f0e041a8423181420e1a0ffc3b706f107e61a38358836706cc44281f9128222920fcc1f90a6e08c20fcc1b3110a07e40ff87ef12820d7c452889f059e291c43c423183fe13bc27280690d12052a0ffc7ab05ae07fa0fcc89f03f20df439441f983f21eac6ac829d114507fe14a888483f322140d9c2950f5506b602481168337315434c41758b1e110a0acc24f065a0ce45da413f86e20d4c1b94135801a0e22055c135015620a43ad882d052a208409f8819059e056416687c51186091a0acc75b026a02ac4148295104204fc40c82cf053a0b24461811a827f134428f82c30bcd04d63ad8135052a208209ac83305b20d7c0cd40ab8eb606240d688210156236c3e240ab835a208409a8833105a05643828149083604fc48c86290b6e06cc5238819059e33c4404875b10e602ac0ba80c3010a33740fc830e836704d41668832835b0a543ad413f82b20bb209ac82d035a20840cd84dd0b0e05640d982bd05ba0b4c3e28819025e0bb4122882b081e04fc65181348367283c0cd41ad83360b64507419b848e1d6a0acc15910420cec045858f03130a7408d40b38356061c05880b30149056614a833a827f1f140cd887302b104d60cd840f121d04b64ce87e2822f0d6c0968117041e097c156412d86620ff40c48d46822f1ce4194873915ca0cbc5774109908608b438c40eb875a08fa05bc6e506fa1eda01ec6770211009e01881d7004e1fa41af8c7d035a270a013c2d703ae00c40138c251ab2163c3c880630cee10ac09a800104aa052a013c02705de075c009820f041200f416782d7028e00c405b80eb13861c8c1f98b4c816f075c018812d035e25bc11d806f01a20ed40a5813f022e1c8c32a83f3016d04fe17b813e825b018c63e8677026a04b40a58249027f095400040eb81d631f433b89c3025b0bcc08b40eb85de031411b85dd027e2ca41f98723138500f60a38ba316562a845a782150b9201b423e85d5007a177c6198231008a031464340e1964a2d24548828b183902de05b83d3023e37145cd407d80c603ac1c3402783ae051c5d28b2d006204b4612807d1ab20d7c16b858f0f22018c33b820f04120b3c6628477008a2a8c5a8814b000230d4036802701c206ca03ec12d03ae313c018807d03fe090439180cd18fa024c2cb80db11f2307c1958c3483ff04b4306877c82df0e341d2848a80fb004c09685cd0c1a08245f585f50efa082c10481b90062075c1208301030231f403e816f02b504b600981d700623134096857e8327348c0ff842c825b06e45d28b2d08f20fcc391812d04122d4410a869700920c220a1c19301de050a09dccbb027603ec200416382c604d224ec55f0116123e65d896a889f0a0c372444d82ce17aa221c3fb0a2d10d634f811e8793255468243a788fa35fc09f864086f7233420442bf857e13fa016c02d095d0cd61328aba8597096c0af427586ca0d620e3c021038e10d2085c00d021505a6014816883cb003c19a41c380360792002c3c5000903a61e480e881e3070c0784127824e079a0d9c467036506360d7867e80f701ec1d34005831a001208dc82f1062110c22687c70236206c24788350b22113c523411b889a123c30788350f8e09d41658823106232ec38382c702350b2e1678963106109d62478835089a183c3e38cf103fa208c41882cb19761c1c334882706f619b413a875c891f20c44a784fe88ff347426c86c8889f32ec383837506f6123c413444d889a20c208dccbb0e0e0b2c08d444d8f5e110e41182950eb909d60628891093e09d44188cbb0e0e20d43e3815d105d10be1c3872500dd1096345830087131d5c2e342f59a4226ba172c5ef0c2109b61c08d80849f11fc510424b80d2041c30a424189f20ee20dec5871a42110c0de87b283bb137416040f581ea0f52056c2e5004202ec18e80ad06e505460ee83588223098c06140ed93120302075c045085d01be0378b8c81d303ac26081108123117c371406f8b9e024456180ed012201bc561409181d205445ca8b910122095c5ac415199760f2c22f806904da041c6498cd307ea1854468850f05e903a60178063008a1092048c06f158603a404883ad11ed02465b7806f158603a40188cc50d560d8c5c58b8f096e0e2462d86530bfe083453c803303120242037c06f002503b612a8b5880df07c40378241171e03e4261825f16c6083c1048a7902a2) (q (ReplayFast.packedGroup 6 0x1a4001895d00ba012c1048077123a056c10980c300be0264045841708320f043a5407780d214b415b804398fe359c021406581420d64050844b00ca14c4001895d122e346c6d8805d1976012c242859309020e041a5805d000601dc30a80cb05021a6a03bc04307ae01ec1ea40439976156c02181b280cb112c21f806504de1114050800312ba262c02e804b00ee084416f81ab02d60fe4309838b03e501de050828c80cb10fc655843f01420174025800300ca06ec03b82df06b2121c108407780220034225843f088a000c050895d1316081448b82e91a56093202fc0031976030c518865902521eaa02ec05f009613fc04e84d509b601741b0805f0096000c65d829300ee02fc1db8093083e120c15f4077852615bc666846b0625017602f804b00ba01ae27c829280bb027426a84db0b0e017c025837903ce107c292852900d60174149406b80ee26da02fc09d00be01ac2c384dd0a2e0fbc001809b013a01ac17184dd09b6161c02f8cbb0a2e07cc0db80a507d60e041188c9f06f20fc4108825d0bd20e6a052c78f06d20c7418d81bc8147026c1f4406b80be000c04e81f308be06dc04f809b00d623343c78369063622ec05383e707ea0d6405280a2814f117c26082d506b20296105848880d7026c035840307d5026e001809a80d7000c1f4806b1845027e1f982f480bf157c04e80030702127428684f700bd027602582c1091d024e090811c811708fc0ec4089961a2bb419c89f280d7024c4c5404b8fd20284167804b0116157c0d7800301ae262c6ac89af07e6187c231836f036e087a025c1af0006262c4ae840b009632ec0354083863e244a025c14703b606bc00187e90116157c107898b12ba05cc0c68279009610f422382cf0a3606ea03fc7810ba2170a03dc3ed195101ce23d83e51b1901ae3c781f3015501960d58977013a061c0b5405f935e330c213405d840224da029c275070d00f6333839f03f5009e257835b0416045c024805d00de009c01e8a3b018e2a241078053178d00f60fb803d06be0bec17c82471385009e16b8941004e1cc4378872b00a6291c5e382cf0e310176037802700a62f1c1078a89007a28ec063871f052a36f2029c26104be30140448ae6807b01bc0fb820f04122c746018c0115120a2c5a0402781b232ec037801303e22c74013820b041e2d044b78bc70fd208541788848804f01bc600801303e22c740dc8c031512036c1458b410a46082437787e905450066019803d042100160ad81f50435000e00280270a2a034406a801904d61164009805f08ca0fb402e80dd076a1bd4321826901a601fc09b88f9067e0cf415e85cd184a049c2be806b06c623a40a48115075a03e41128d590a0a076c1ba8053018a0b440eb8301047210a425a838100f601cc001808d149a019421d81230c9d019654c832b1541000e03280030b4e16b42e58635010610ec0704083964604c45fa4073810601cc0468c1681072a745268a73074e29ba03dc07b01060a5444088890d5a0c540468b6c81071dac3d887a30f1614841728d0080f70e64356864d011a1e4c3cb831516d901965388a6d05562a1a00cc01300ba017c04f802701060774002851507da17340098d5901a2035400c806505c2029403d83d5014e1952052c0d501a2004c6ac80050b9a0064032807f01a602942bc82f7030a033a041c027000a145433a858707de17340098d5900ba017c06980d101aa11a400c80ed0086020a076c3df0992050a00cc013000a006422640a78026035406884eb05c200142e68c2500fe0e3415d80a50926090c138834f024a23e40dc8216804f0e0465d802707e6029c4e1402781a20354009848f00be0b5c17e807f000a076c0698cbb018a075c0138263158e2c245548ab502da29aa053c31f002601744798c81024a069408640a580fe004c06980d101aa0e341d2857880ff004c02e80d501a2034c02f838106b201fc6c0852b07fe09f40dc826e800b075c002407f87020d640408d81004203bc2b8400588be00140a68075119e0ac465d89c280e725a45a28b210516305200cc2df071a1b52002c0d306b2004c02f80d101aa006423280d300fe01740e9814d11a214346ac81df00e60b7c1c68493000a359c1c08d810d9501ce00980d301a20354108808109720fba00cc01301a20064069814d00fe0d641c0805f00ba143c286848508420cfc0ce8d590796074c0d083c506ea32ec0eb80c10ad215c46c08211057a01cc05287fb035210cc311860b0f1a0a5465d8248814b004c6ac807f01a605341ac838100be0174287850d090a1ae424983ed0842067406083c50ad215c43288643060208e46c08115067e0f2c0e981a109960dd402980a501e603ec13385bd025502960528cbb01f60922052cb0f156e2aac1d38b0c80e70534009807f0796034c02e805f03a60f142b48571033a32ec039865e80ff004c06880d500fe034c05384eb014a0b82053cd5905450296040835880ff053403f88d1070224ec009805f01a203542328d5900ba034c15184eb05c207940e980a6810732ec0d9407f8026356465d8083047a0b84052807f092604943be40a581a60d62041c01300ba034c06880d502820e140768083014903b600983850926017402f80d101aa23e40a8842101da11bc04f40ed839a03b20a8c34f00260e1402e80d301aa) (ReplayFast.packedGroup 6 0x17c0318045013e2e1c04e8093005a01040338095085e01f41a3826306820f6c0dc81d4812b00c402f8063008a01ac04f8b87013a01040eb856f04f6318c2b0856f0062017c031804500d6024c0168041012a0f6c1318ac0813f0cac035805f0062018c01f804500822dec13182610682058c5b0409d80d6017c0188063008a150a04dc4a1094a1ad2049c05f0062018c022811680d700c402f8063008a045c02f802d03ae078402f802d0062019c63e81d7012606e403582411312223c0ba8387068e01f2035c05f00ce06540eb8031005a06e41c3807d068e01ac4e1409380be019c0dc805f005a0e1c0188063008a010403381d70126026c03e834703aa11cc16a84bf0982032c38b409b8706065426084d70d19024e049805f00ce026c61281948137017c01683870062018c02281d700fa0d1c0ea841508e60fcc1fa839705a9024e02f802d0062018c02081d7011a1c8c06683f2811b017c4474085825a1dcc084810106ed00261e883c88007289c00189d50052006400483ad145e02142838a370796024c1e280c313a6180451680e30b760a74081408580120eb400189d50052006422b8a0b02f228d4486848d086e17e2004ca2f1462026c51b8009077a0ebc06180e914590026042809b146e31d400189d50032115c49185fb0c8a17e42cc86010b76026c51b80290186274c12a808d1436002423681030a6e0a6414e8d791469026e12b8a1b0cc60442049c01908ae000c49189d4810b021406186631436024c01b8107021e039412b8a3708be16cc12586a711b600ba049c093146e0eec5184093810a030c0748a2d075e28c2042c10704c628dc2368255143502061de848c8007168c51a80030066082c50080c31462289c1de818b0b7d01ce001838680a705645d88bad0666287200ac58d07a20bfc0be84af1a8221c407b802d184a145c1bf8499084207cc3c7801480970f5c1ea80fd0b8500be05a87950506219a00ccbe117c62f9c5e6801901860ef4017814f02e22a0c1318be90096273c5ef83c50e81012e00c80c304c62fa422f8be7005e0d645e68a8317c60ef40a78391167a121c12a8ba900be04a4519803103ae19dc0358c5e805f02045f18be7179a0064061802b077a17c42fb860306a62f6c042804b17d2082c59e813311ea2f7c1fb83c50ab609545d44019803200bc5f38a3300be00cc541802301022da40f980c717c6014c0498bda80a7017c0198a8308f6363403985b117be1924074862117d100be00c802f02f22da2017c019003a017c0198a83003228cc0408b69018e02bc01980528033006402f8d2c8033020400c816502c20e3c6c14019802600b4017805f03ae33445b48be118ae00641ac81b9090e0f0c03583cb111e1a04631408197ce168c3ce8bcd08b6017c0408b3d042232240198647018617fc0158311077a2f8a040cb69095e168c0f881b900622f7402f820b15060d5c29180c901021cdc22787148097000c54180330186117463d85fb0c8a0d4c5f18bdb12fa2f9a016ccbb1a82012c6c884af0c1a03dc263849908420fbc63e837f12760f4401683590ca21a8c1ce87888097026c10789630095026e65d80671a8231f401881d705b6018c04d847910e2150c1f9871b06b22a3c328409b9976019c6a08c7d044d02664de84ae809732ec0338d4118fa00c40318041008a089c1e8804a80f734541f1405580aa01de6168339141901ae63e873680cb075c139405f80060ff202ec1b7037207140c9404b894e364408c80f7098e126421080158f121304346400380060054025806b0132000e001801503e6017c025800300ba318a02fc04b002a32ec27c877c80bb140c04f404385be056c061401581420d6403280a1000625744c5805d009600540d58977098a05ac30c83f9016202cc1a8803700420e8c24b83dd00860d0c631404380ba1e242e6401580ca000c050895d131601740258043087a110402f81b900f6084416f8099184a173463b82bb1b2e005411b830d00ee09ea00ac0151a56167a04cc04b09fd01ee02181b9009613fc104826d00ba012c001807b0ad214cc48e815b013101ee104826d00be000c02e804b00f623bc0ad8c25013324dc049c8cd003901ee13680030142257420282090102010c0dc8065131635ac647827b1b2e01de1cf807680bf117c021c04b0086017c040826d00f60a4c03280030142262c353827b1b2e073c238807680f7111c02e8065000602844ae898b009609bc3758207061a14cc36a814480bf010c22380030142262c02e804b04220ba416f805f0d260c346d883810dd60c7c03bc04b0006196c09d85c280bf010c0508065046e003c0dd805f0006226400d804b00ba084416f8447131632ec1c0807700f60f541d583ed0b26078c1578c6280f7006c1d483ef07ea10442e6859e80ef012c1e681bf0a2a125202fc065046e003c0dd889900360174021844705d2000c274805f078a0eac05188cd03e5017e025805d0142084416f8003131632ec1e789b900be0abc376405f8096017410882df054e000c062805f03e6244c32d875306f5017e025829280870194050800312ba017402582d5008613041d8826d0c5a0842021c06501420b54001895d00ba012c0218c9b04da084416f867118fe1afa021c065014201a4001895d00ba012c02f821105be010c338405f85aa)))) (q (q (ReplayFast.packedGroup 6 0x22c02f858b00f500be004820f0046082c00d86f91ad10076206802308be0074017820f001e139c2608234805f008c00e840d094608d2014cb75166e039c5c48ac900560a142f8401b801e117c00d4023801206cc206869d0012082c01a820f081a02a4017801d017a00a41af86890046010c05185550b9a0ae2017c0a9081a00bc105801f041e1be2017c0090126067c267814b020200b400487e3045e0102016c009015500a600e840d01d5008e00480b501a6032a00ec0090365006e15a84e6802b2e8401886b080130054004801b19ea13fa00dc0090026006c00f839f0b85006e01682a4802b1634256801508be309200ac0310012002c09a81ba8013002467a86070226318a004c03103e612bc4de80310012170a008c4ab00e9002600880150022183401881b9001203dc2638499084226242578061008d004601881f308f2006c04c89551a0a004402a808f003a18c403a863318c500762838539112a0ecc022401b806207cc04c89ae80230c94008802d03e61e3c204840d041e196c12f80188023018c3c7802d135e004403b8a60802301842e180090022006c00e80c7004608240d14023804600440ed81b500da05a44948bf30b5216c42d5830500761464324859b00b6322406f812908b2029432d401d948200a410481a308fa26642df808114ce0ebc4fa80e914b5006e00c896302aa0bc41274011806212bc0f9837f0f1e023a007c551001b003c2c3854f0ad2161c29484db001e13541df810709ba00bc018829f001a06ec4a080ad0a4e004400d847703e622ec00e401183d20ea402f8234801f136c0068209041e15140dd829f00621354007837903fe0d8464f400f8ade13dc28683fb091207cc1ad8327135d0036018800d001e13d427b850d0d05003e00781ff006a0a7c039835a801f00dc017801109ba13542c3854f0a4e0ea40078035020e14a426d83bf053e0d6c1ac828706ca034417d82350016072402f40ad820e1374034402f815e161c05884dd015a12cc01740b189ba135426d8317036502be26e873b036502b64a781b2814b00dc2ec40a3802e042a049c00b0149022e0ca801e81130b9c12d80d5003101ae03587fa810f1a24061408584c6088200ec05304a6007203ec031135d006e2808011003606ec0e683b880d70df4020406789523552031c03103e5011e63a837509d2011c26080431ace021c0444047815a022c3ef8435045a097c1cc403d8072082c055801f007207f4005811b19ea02bc15482df00ea16940638031000500e600f800b007219ac0bf891b09fd00e6042801f80ce007c11580ab007200c462982a48073019c00f822b01563504023800b007a3414218849b08fe00e201ec067003e08ac0558d41008e258c0058063006201ac01e82ea80d708cc03a8ccc8073117c33c84e6803f011c005801f00d6046c0598963007101ae14d80af053a1d6a00fc06705de08a4057801e80cf011c005806700fa028c03589630542024a051c07d008e258c033800b05360b1a03ec76d00160a7405840678016046c14e874c808f011c051822900fa019c3d7800b04560a6c01c40a380ce01f43d7800b0605019e03e8047057a002c033822f0456028c4a782d30f960b1c41f812f019a18bc13f811e8147011c033822b0016028c14d87d08147011c033822b0016028c432876f02ba217a033c0470016028c14c806681470a6c023407d808e01f400580b1053a025203ec00b016208ac14e876c808f02ac00584ff008e1ebc39a800b0311011e005811b057a011c05f894f059e035c03e829d0eb101f6005811b099a028c2c1829d083601f43a884230192064206bc00b0d6502fe00584fe80c72094406822d00c5028e0cb819900f9011e00f82d9059e02fc005811b099a2064162882c8017002c02380a3053202aa023c00b008e02aa005cd410b1a144c303858d095a126407b8421001611b46a08013199a0a5a06ac3390005034e08080c281a332e40bb40858cd201cc0d6405f80be021201ec05f0079033e02f8108800b017c00240b780be02da066c05f03d9032e02f812c818b017c36e40c180be118205fc05f066d02d602f821a8167017c39740b180be1d9a056c05f0b39029e02f8182814b017c44840a380be265a00fc05f003d028602f8772813f017c6de409d80be1c9204dc05f0361025602f86e48127017c385407d80be1b5a035c05f0e25019e02f86e680c7017c384404580be1cca020c05f0de100fe02f87108073017c3904033803207bc00140318066117c049806b00be00b40188063008a010433b8c7d03ae150c01c83c5085e00fc1f9809b09ae03043ec807c807f02b41a387628073017c035803100c601142a180410d1a017c019867709822644019845f012601ac02f802d006210bc1c1834500f900ce01f803100be018c022806b00ce2e0c0eb8b1508ce2e8c04e802d007210bc1f9835d07b20c642ca85f716ee2e7463d820d159600cc53e403f8062017c031804500d6019c5d1802d007e1414612865f16ee11741dd842f027e1ab45d089230bfa17ec31a8645051e10ea033c06b00be00c4031804518fa075c04f8b87012a090461285cd0182197c02f806b0062018c0228b6d07761154283802d007e019c217813f0d5a2e1449189990bfa2cc412b863516ae10ec0dc8209096a04f204ac06b0062) (ReplayFast.packedGroup 5 0xd641ad82d7020a041c0328037000a01541a4836700a2071c00440558062233404786310a720152029cd9700a5015e02b8063828e018c01640578cc6019401880530522013c690847113560f841c5821d00ae01a2032c03119d607cc03283cb07e901961e5840d001a143c3c4845100f6045c1ab836b00c901ee206800506ce0d62033c06708a101de2068059806201dc2e14057869a01da01dc05700b200ea03bc07506b5014e318825700a501d613a800480e702140e84071800a045a037c65b04aa014a036c6370cb501ae0e188c900be06dc05c406185b2003a02fc0150421002600480c480b70024046405180120302025c0090a5d011e00480a6808b00243be40418012028201fc009013d00ee0048094806b0024424402f80121db2015c00910c1009e004803e804b002442140238012217200ec0090f9d006e0048862802f009401882630ebd0056000820f006a000c6b685508007000c10780350002025c01089411a12003c2ac4003800225040048001041e00d410580170382006c1d68537000600542068023003a041c6b4401d965e2d8423e801c8007000c1aa8001041e006c65c820b012e1544001802704461034017803109fa32e42228223001e041c01583a107e500ae0048d0919720d442da802a805f154426c845f020e0c2c16a8cb3068e0024015c0cb001200c404e85a30442054c21c402789b2117c1aa811708e20b541a3878e80070004107801b197200d42a88d6d09b2117c007820b06a6000c01381cd0f7a318a013c55100c635b2002c00900e5000e18586a08003002400d820b006a083c206802f0372000404b80a90006001405a835f05f20bec0bd855d0572018c00480b5004e270a002c00903721be4051800502b600840e48474804f069c09c84e301ea0942001c02b005e082c107801900c607c400186b708a60ce40138b3b06a632245e2864100e218ec30188fb0c3a0ccc109835d01062f0a015c03101521034004837500d602dc07d82208053002401d80c080030054105820f081a00040618b2f16c22d9c23e802b010100060548097005e006c1d6820b006a083c206800106a601bc0048015056614fc01181531005000600a83ad06aa00040208075196e00a41448156808300c403f81f280030f541eb8001080e0fb400483d707aa00c4039830707e6008405d804b00a100ee16180ce805f00bc1058038805f0244206820f0aa5009601888fc80472ac423e8abf0922009401889e2803b116c0158c850be100060af82cb066a000200dc0a90012083c20680870046083c00d84e50a960d7c0ad401b8012083c10580230036003c00e840d005e)) (q (ReplayFast.packedGroup 4 0x1ba003c35f041e163c03089d9082613e40e68245002100060008053008900163ba8009135d000600381b7001e00040188063004613e40e681cb0042001451789af0f02145c212818f0051008604d8020804701243e085c2804306dc0dc803100be003c03183c70eea34842128125030201e40ad8043043200dc35740078412001c01f8044800f001c168820f041200c4031802b039a001434382f4800b041c004800507de32042368023002d001600481070062018c2e8811700de01b400281f90021001e04d81b70372083c104803100c600ac01082df001a001a015c0490f0d008627c81c3039a072c01085550ce2014413880f1009a012c08b402782ce00ca011c02b004e03fc020401b8046006a014c2130051007e109801e80a7017400d40518426066a024c21300b5011e024801a8083084c028403f9a46006a01bc213008d00d6224801a805f084c495402b84260102013c213007d00964d7807509f9008e334804900e10076678801b803a00d400d8023005600dc016802509f201aa012c02b06be00743b28283106d006e167801a8047006c01a801d852a00ba00dc01b004a009c01182d7003a0df4523401b9282006a01dc03b005900de14c802e805700ac14e802e801310341ad80750012019401880528013018c03b8057081a) (q (ReplayFast.packedGroup 3 0x26003800303d600b2003c01500b100160018031001600243c0801f000e001403e400b8062000c00b806d003e011c104808900021ef416b802700790006001800109fd001e51782611365000e00180090019001610480468007000c01881f300160014003835a8017002c01881f303720004104841d052201ba006c00300620092005c03100e6000c01881f300da001e466835880030034000800b0062170c3c0800700c50036000800b001a00240098780801b00040058016800f143c0068d21009e1e3c2e8846d0f123204033400180020d7c00382090035001e000835f00620b3c03180070f8200bc4d780310012) (ReplayFast.packedGroup 1 0x48003000e007c002802d002600ec0a38ceb13ea000400e80351442096400c82090071))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18364 : (runProg 6 (evenMask 217) (s18364,get4 s18364 0) p18364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h36 h44 h56 h76 h82 h86 h88 h90 h98 h100 h102 h110 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s18364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5190 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1053 86),Z6782,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2342 u110 110),(R (R Z7751 u98 98) u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3641⟩,⟨⟨(R u65 Z239 65),(R Z5728 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z6988 u110 110),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,(R u113 Z2738 113),(R Z4076 u76 76)⟩,⟨⟨(R u26 Z478 26),Z6136,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1659,(R Z7159 u110 110),Z1659,Z1659⟩,(R u127 Z3062 127),Z4778⟩,⟨⟨(R u79 Z745 79),(R Z6540 u98 98),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z2060 102),(R (R Z7535 u88 88) u110 110),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u63 Z3267 63),(R Z4990 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5265 u56 56),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1176 u88 88),(R Z6815 u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7771 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3756⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z5849 u112 112),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u28 Z1412 28),(R Z7035 u116 116),(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u127 Z2846 127),Z4328⟩,⟨⟨(R u79 Z555 79),(R Z6278 u110 110),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1813 u100 100),(R (R Z7358 u98 98) u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z3140 63),Z4857⟩,⟨⟨(R u15 Z764 15),(R Z6610 u44 44),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2128,(R (R (R Z7564 u88 88) u116 116) u118 118),Z2128,Z2128⟩,Z3325,(R Z5029 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5447,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1273,(R (R Z6845 u98 98) u116 116),Z1273,Z1273⟩,⟨(R u113 Z2527 113),(R Z7836 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3810⟩,⟨⟨(R u79 Z346 79),(R Z5974 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1506 26),(R Z7086 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2946 113),(R Z4544 u56 56)⟩,⟨⟨(R u79 Z658 79),(R (R Z6362 u88 88) u98 98),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1894 u38 38),(R Z7446 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3200,(R Z4914 u76 76)⟩,⟨⟨Z940,(R (R Z6692 u110 110) u116 116),Z940,Z940⟩,⟨Z2156,(R Z7632 u118 118),Z2156,Z2156⟩,Z3452,(R Z5056 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5506 u56 56),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 (R u26 Z1301 26) 28),(R (R Z6878 u110 110) u116 116),(R u28 (R u26 Z1301 26) 28),(R u28 (R u26 Z1301 26) 28)⟩,Z2594,Z3874⟩,⟨⟨(R u1 Z414 1),Z6060,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7126 u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z3008,(R Z4744 u76 76)⟩,⟨⟨Z702,Z6447,Z702,Z702⟩,⟨Z2001,(R (R Z7512 u88 88) u98 98),Z2001,Z2001⟩,(R u127 Z3250 127),(R Z4953 u76 76)⟩,⟨⟨Z977,Z6733,Z977,Z977⟩,⟨Z2223,(R (R Z7724 u44 44) u116 116),Z2223,Z2223⟩,Z3547,(R Z5144 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5219 u56 56),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z6793 u88 88),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2347,(R (R Z7755 u98 98) u110 110),Z2347,Z2347⟩,Z3665⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5739 u112 112),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u28 Z1400 28),(R Z6994 u98 98),(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R Z2750 u118 118),(R Z4092 u76 76)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6158 u116 116),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7165 u44 44) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u28 Z3089 28),Z4783⟩,⟨⟨(R u79 Z749 79),(R (R Z6558 u98 98) u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,(R (R Z7542 u88 88) u110 110),Z2083,Z2083⟩,(R u127 Z3292 127),(R Z4997 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5295 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1187,Z6830,Z1187,Z1187⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7788 u44 44) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3761⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z5863 u56 56) u112 112),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1452,(R Z7063 u44 44),Z1452,Z1452⟩,(R u127 Z2852 127),Z4428⟩,⟨⟨(R u28 Z579 28),(R Z6286 u118 118),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u36 Z1819 36),(R Z7391 u44 44),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u127 Z3154 127),(R Z4886 u56 56)⟩,⟨⟨(R u15 Z768 15),(R Z6656 u44 44),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2134,(R Z7585 u116 116),Z2134,Z2134⟩,Z3373,(R (R Z5038 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5461 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6851 u44 44),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u113 Z2532 113),(R (R (R Z7846 u44 44) u116 116) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3817⟩,⟨⟨Z369,Z5996,Z369,Z369⟩,⟨(R u26 Z1513 26),(R (R Z7091 u88 88) u110 110),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u113 Z2958 113),(R Z4680 u112 112)⟩,⟨⟨Z671,(R (R Z6390 u88 88) u116 116),Z671,Z671⟩,⟨(R u102 Z1901 102),(R Z7452 u98 98),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R (R Z3224 u110 110) u118 118),(R Z4919 u76 76)⟩,⟨⟨Z950,(R (R Z6702 u116 116) u118 118),Z950,Z950⟩,⟨Z2172,(R (R Z7692 u44 44) u98 98),Z2172,Z2172⟩,Z3465,Z5072⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5605 u56 56),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1341,(R Z6887 u88 88),Z1341,Z1341⟩,(R u113 Z2632 113),Z3881⟩,⟨⟨(R u65 Z440 65),(R Z6088 u110 110),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7131 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z3016 u90 90),(R Z4750 u76 76)⟩,⟨⟨Z718,(R Z6514 u44 44),Z718,Z718⟩,⟨Z2009,(R (R Z7519 u88 88) u116 116),Z2009,Z2009⟩,(R u127 Z3254 127),(R Z4959 u76 76)⟩,⟨⟨(R u28 Z987 28),(R Z6738 u98 98),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2240,(R Z7731 u116 116),Z2240,Z2240⟩,Z3589,Z5170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5240,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z6799 u88 88),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2354,(R (R (R Z7761 u44 44) u98 98) u118 118),Z2354,Z2354⟩,Z3688⟩,⟨⟨Z275,(R Z5750 u56 56),Z275,Z275⟩,⟨(R u28 Z1404 28),(R Z7000 u98 98),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R (R Z2778 u22 22) u38 38),(R (R Z4112 u56 56) u76 76)⟩,⟨⟨(R Z510 u90 90),Z6234,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1737 u38 38),(R Z7169 u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z3118 u116 116),(R Z4810 u56 56)⟩,⟨⟨(R u79 Z755 79),(R Z6566 u98 98),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2105,(R (R Z7549 u88 88) u116 116),Z2105,Z2105⟩,(R u127 Z3299 127),(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5310 u56 56),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1203 u22 22),(R Z6835 u110 110),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2478,(R (R Z7794 u116 116) u118 118),Z2478,Z2478⟩,Z3765⟩,⟨⟨(R u79 Z328 79),Z5868,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1490,(R Z7068 u88 88),Z1490,Z1490⟩,(R (R Z2909 u88 88) u118 118),Z4464⟩,⟨⟨(R u15 Z622 15),(R Z6310 u98 98),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1825 36),(R Z7402 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u127 Z3165 127),(R Z4902 u56 56)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z6674 u44 44) u110 110),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2142,(R (R Z7594 u98 98) u116 116),Z2142,Z2142⟩,Z3380,(R (R Z5047 u76 76) u112 112)⟩⟩,⟨⟨⟨Z139,Z5486,Z139,Z139⟩,⟨(R Z1287 u81 81),Z6855,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 (R Z2540 u81 81) 113),Z3847⟩,⟨⟨Z386,(R Z6020 u116 116),Z386,Z386⟩,⟨(R u86 Z1534 86),(R Z7097 u98 98),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u26 Z2984 26),(R Z4724 u56 56)⟩,⟨⟨Z689,(R Z6412 u98 98),Z689,Z689⟩,⟨Z1923,(R Z7488 u118 118),Z1923,Z1923⟩,(R (R Z3228 u110 110) u118 118),(R Z4925 u76 76)⟩,⟨⟨(R Z964 u81 81),(R Z6712 u118 118),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2185 u110 110),(R Z7696 u98 98),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3506,Z5100⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5650 u56 56),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1381,(R Z6936 u98 98),Z1381,Z1381⟩,(R u113 Z2636 113),(R Z3976 u76 76)⟩,⟨⟨(R u65 Z449 65),Z6098,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1617 28),(R Z7136 u98 98),(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u63 Z3037 63),(R Z4765 u56 56)⟩,⟨⟨(R Z722 u110 110),(R Z6522 u116 116),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z2028,(R (R Z7525 u88 88) u98 98),Z2028,Z2028⟩,(R u127 Z3258 127),(R Z4965 u76 76)⟩,⟨⟨(R u82 Z999 82),Z6742,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7737 u98 98) u110 110),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3613,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5255 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1136,(R Z6805 u88 88),Z1136,Z1136⟩,⟨Z2361,(R (R Z7765 u98 98) u110 110),Z2361,Z2361⟩,Z3716⟩,⟨⟨Z284,Z5837,Z284,Z284⟩,⟨(R u28 (R u26 Z1408 26) 28),Z7008,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,(R u127 Z2834 127),Z4148⟩,⟨⟨(R u15 Z519 15),(R Z6256 u98 98),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1791,Z7331,Z1791,Z1791⟩,(R (R Z3123 u92 92) u116 116),(R Z4846 u56 56)⟩,⟨⟨(R u15 Z760 15),(R Z6590 u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2113,(R (R (R Z7558 u44 44) u88 88) u116 116),Z2113,Z2113⟩,Z3320,(R (R Z5008 u76 76) u112 112)⟩⟩,⟨⟨⟨Z88,Z5436,Z88,Z88⟩,⟨Z1235,(R Z6839 u98 98),Z1235,Z1235⟩,⟨(R u49 Z2518 49),(R (R Z7824 u44 44) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3793⟩,⟨⟨(R u79 Z340 79),(R Z5872 u56 56),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1497,Z7081,Z1497,Z1497⟩,(R u49 Z2921 49),Z4528⟩,⟨⟨(R u79 Z647 79),(R Z6338 u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1834 36),Z7422,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3194,(R Z4908 u76 76)⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R Z6682 u44 44) u118 118),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2146,Z7617,Z2146,Z2146⟩,Z3412,(R (R Z5052 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5492,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u26 Z1294 26),Z6868,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u49 Z2546 49),Z3861⟩,⟨⟨(R Z402 u88 88),Z6040,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u86 Z1541 86),Z7119,(R u86 Z1541 86),(R u86 Z1541 86)⟩,Z2997,(R Z4738 u76 76)⟩,⟨⟨Z694,(R Z6434 u110 110),Z694,Z694⟩,⟨(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118),(R Z7494 u88 88),(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118)⟩,(R u63 Z3237 63),(R (R Z4933 u76 76) u112 112)⟩,⟨⟨(R Z969 u81 81),Z6722,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2189,(R Z7708 u110 110),Z2189,Z2189⟩,Z3525,Z5136⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5690 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1390 u92 92),(R Z6952 u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u49 Z2705 49),(R Z4052 u76 76)⟩,⟨⟨Z459,Z6126,Z459,Z459⟩,⟨(R (R Z1653 u88 88) u92 92),Z7144,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,(R u127 Z3051 127),Z4771⟩,⟨⟨(R u15 Z741 15),Z6530,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z2037 36),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u127 Z3262 127),(R Z4986 u76 76)⟩,⟨⟨(R Z1046 u22 22),(R Z6765 u88 88),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2300,(R Z7741 u98 98),Z2300,Z2300⟩,Z3633,Z5186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5191 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1057 86),(R Z6783 u98 98),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2343 u110 110),(R (R Z7752 u98 98) u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3642⟩,⟨⟨Z244,Z5730,Z244,Z244⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z6989 u116 116),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,(R u113 Z2739 113),(R Z4077 u76 76)⟩,⟨⟨Z481,(R Z6150 u44 44),Z481,Z481⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7162,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3063 127),(R Z4780 u112 112)⟩,⟨⟨(R u79 Z746 79),(R Z6548 u98 98),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2066,(R (R Z7536 u88 88) u116 116),Z2066,Z2066⟩,(R u63 Z3270 63),(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5266,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1177 u88 88),(R Z6816 u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7777 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3758⟩,⟨⟨(R u86 Z290 86),(R Z5850 u56 56),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u28 Z1413 28),(R Z7036 u118 118),(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R u127 Z2847 127),(R Z4360 u56 56)⟩,⟨⟨(R u79 Z556 79),(R Z6280 u110 110),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1814 u100 100),(R (R Z7360 u98 98) u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3151 127),Z4858⟩,⟨⟨(R u15 Z765 15),(R Z6618 u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2130,(R (R Z7565 u88 88) u116 116),Z2130,Z2130⟩,Z3328,(R (R Z5032 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5451 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1274,(R (R Z6846 u98 98) u118 118),Z1274,Z1274⟩,⟨(R u113 Z2528 113),(R Z7839 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3811⟩,⟨⟨Z349,(R Z5990 u98 98),Z349,Z349⟩,⟨(R u26 Z1507 26),(R Z7088 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2947 113),Z4548⟩,⟨⟨(R u79 Z659 79),(R Z6366 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1896 u38 38),(R (R Z7448 u44 44) u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3203,(R Z4916 u76 76)⟩,⟨⟨Z941,(R (R Z6696 u110 110) u118 118),Z941,Z941⟩,⟨(R Z2159 u44 44),(R Z7688 u98 98),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3456,Z5062⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5507 u56 56),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 (R u26 Z1304 26) 28),(R Z6880 u110 110),(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,(R u49 Z2597 49),Z3875⟩,⟨⟨(R u1 Z415 1),(R Z6064 u98 98),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7127,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z3013 u90 90),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨Z703,Z6448,Z703,Z703⟩,⟨Z2002,(R Z7515 u88 88),Z2002,Z2002⟩,(R u127 Z3251 127),(R Z4954 u76 76)⟩,⟨⟨(R u28 Z978 28),(R Z6734 u88 88),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2224,(R (R Z7727 u110 110) u116 116),Z2224,Z2224⟩,Z3550,(R Z5145 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5220,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z6795 u88 88),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2349,(R Z7758 u98 98),Z2349,Z2349⟩,Z3680⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5741,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u28 Z1401 28),(R (R Z6996 u44 44) u98 98),(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R (R Z2775 u22 22) u56 56),(R Z4100 u76 76)⟩,⟨⟨(R Z507 u76 76),(R Z6160 u116 116),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7166 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3092 u44 44),Z4802⟩,⟨⟨(R u79 Z750 79),(R (R Z6560 u98 98) u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2084,(R Z7546 u88 88),Z2084,Z2084⟩,(R u127 Z3294 127),(R (R Z4998 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5304 u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1188,Z6832,Z1188,Z1188⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7789 u44 44) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3762⟩,⟨⟨(R u15 Z308 15),(R Z5864 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1470,(R Z7064 u110 110),Z1470,Z1470⟩,Z2855,Z4440⟩,⟨⟨(R Z587 u44 44),Z6290,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u36 Z1821 36),(R Z7396 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z3162 127),(R (R Z4898 u56 56) u112 112)⟩,⟨⟨(R u79 Z786 79),(R Z6660 u110 110),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2135,Z7587,Z2135,Z2135⟩,Z3375,(R (R Z5039 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5462,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6852 u110 110),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u113 Z2534 113),(R (R Z7847 u44 44) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3823⟩,⟨⟨Z375,(R Z6012 u44 44),Z375,Z375⟩,⟨Z1516,(R (R Z7092 u88 88) u116 116),Z1516,Z1516⟩,Z2965,Z4704⟩,⟨⟨Z679,(R Z6398 u88 88),Z679,Z679⟩,⟨(R u102 Z1905 102),(R Z7458 u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z3225 u118 118),(R Z4920 u76 76)⟩,⟨⟨Z951,(R (R Z6704 u116 116) u118 118),Z951,Z951⟩,⟨Z2178,(R (R Z7693 u98 98) u110 110),Z2178,Z2178⟩,Z3498,Z5091⟩⟩,⟨⟨⟨Z194,Z5606,Z194,Z194⟩,⟨(R u28 Z1343 28),(R Z6896 u44 44),(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u113 Z2633 113),Z3882⟩,⟨⟨(R u65 Z441 65),(R Z6090 u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7132 u44 44) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z3017 u90 90),Z4756⟩,⟨⟨(R Z719 u110 110),(R Z6516 u44 44),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2015,(R Z7521 u88 88),Z2015,Z2015⟩,(R u127 Z3255 127),(R (R Z4962 u76 76) u112 112)⟩,⟨⟨(R u28 Z988 28),Z6739,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2241,(R Z7732 u118 118),Z2241,Z2241⟩,Z3591,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5243 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R (R Z6801 u44 44) u88 88),Z1129,Z1129⟩,⟨Z2355,(R (R Z7762 u44 44) u98 98),Z2355,Z2355⟩,Z3701⟩,⟨⟨(R u86 Z276 86),(R Z5751 u56 56),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u28 (R u26 Z1405 26) 28),(R Z7004 u44 44),(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z4116 u76 76)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6242,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1765,(R Z7171 u116 116),Z1765,Z1765⟩,(R (R Z3119 u92 92) u116 116),Z4811⟩,⟨⟨(R u79 Z757 79),(R Z6568 u98 98),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2108,(R (R Z7550 u88 88) u118 118),Z2108,Z2108⟩,(R Z3316 u112 112),(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5311 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z6836 u116 116),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨(R Z2479 u44 44),(R Z7795 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3769⟩,⟨⟨(R u79 Z331 79),(R (R Z5869 u56 56) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1494,Z7071,Z1494,Z1494⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),Z4472⟩,⟨⟨(R u15 Z634 15),(R Z6312 u98 98),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1828 36),(R Z7404 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z3166 127),Z4903⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6676 u44 44) u110 110),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2143,(R Z7596 u98 98),Z2143,Z2143⟩,Z3392,(R Z5049 u76 76)⟩⟩,⟨⟨⟨Z141,Z5488,Z141,Z141⟩,⟨(R u28 (R u26 Z1289 26) 28),(R Z6864 u44 44),(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,(R u49 Z2542 49),Z3848⟩,⟨⟨Z392,Z6030,Z392,Z392⟩,⟨(R u86 Z1535 86),(R Z7104 u116 116),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2986,Z4732⟩,⟨⟨Z690,Z6428,Z690,Z690⟩,⟨(R u102 Z1954 102),(R Z7490 u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R Z3229 u110 110) u118 118),(R Z4926 u76 76)⟩,⟨⟨(R Z965 u81 81),Z6713,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2186 u98 98),Z7698,(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3517,Z5125⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5652,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,(R Z6942 u110 110),Z1382,Z1382⟩,(R Z2645 u116 116),Z4000⟩,⟨⟨(R u65 Z450 65),Z6100,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u28 Z1623 28),Z7138,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u127 Z3045 127),Z4766⟩,⟨⟨(R Z723 u110 110),(R Z6524 u116 116),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z2029,(R (R (R Z7526 u44 44) u88 88) u98 98),Z2029,Z2029⟩,(R u127 Z3259 127),(R Z4979 u76 76)⟩,⟨⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z6744 u110 110),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z7738 u98 98) u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3618,(R Z5183 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5256,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,Z6807,Z1155,Z1155⟩,⟨Z2364,(R (R (R Z7766 u98 98) u116 116) u118 118),Z2364,Z2364⟩,Z3719⟩,⟨⟨(R u86 Z285 86),(R Z5843 u112 112),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R (R Z7028 u44 44) u116 116),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,(R u127 Z2837 127),Z4184⟩,⟨⟨(R u15 Z531 15),Z6260,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1808,(R Z7350 u116 116),Z1808,Z1808⟩,(R u63 Z3125 63),Z4847⟩,⟨⟨(R u15 Z761 15),(R Z6592 u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2115,(R (R Z7560 u44 44) u88 88),Z2115,Z2115⟩,Z3321,(R (R Z5009 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5440 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1236 26),(R Z6841 u98 98),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2524 49),(R (R Z7827 u110 110) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3794⟩,⟨⟨(R u79 Z341 79),Z5956,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1499,(R Z7082 u88 88),Z1499,Z1499⟩,(R u49 Z2932 49),Z4532⟩,⟨⟨(R u79 Z648 79),(R Z6340 u116 116),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1837 36),(R Z7434 u98 98),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z3195,(R Z4909 u76 76)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z6684 u44 44) u118 118),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2153,(R (R Z7624 u44 44) u116 116),Z2153,Z2153⟩,Z3420,(R (R Z5053 u76 76) u112 112)⟩⟩,⟨⟨⟨Z162,Z5493,Z162,Z162⟩,⟨(R u26 Z1295 26),(R Z6871 u116 116),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u49 Z2547 49),Z3866⟩,⟨⟨(R Z403 u88 88),Z6044,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1542,Z7120,Z1542,Z1542⟩,Z3002,(R Z4739 u76 76)⟩,⟨⟨Z695,(R Z6438 u116 116),Z695,Z695⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118),(R (R Z7497 u88 88) u110 110),(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118)⟩,(R u63 Z3247 63),(R (R Z4934 u56 56) u76 76)⟩,⟨⟨Z970,(R Z6727 u110 110),Z970,Z970⟩,⟨(R Z2214 u44 44),(R Z7709 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3536,Z5137⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5703 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1392 u92 92),(R (R Z6954 u44 44) u88 88),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u49 Z2706 49),(R Z4056 u76 76)⟩,⟨⟨(R u26 Z471 26),Z6128,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z7155 u116 116),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u127 Z3056 127),Z4773⟩,⟨⟨(R u79 Z742 79),Z6532,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2039,(R (R Z7530 u88 88) u98 98),Z2039,Z2039⟩,(R u127 Z3263 127),(R (R Z4987 u76 76) u112 112)⟩,⟨⟨(R Z1048 u22 22),Z6768,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2304,(R Z7748 u98 98),Z2304,Z2304⟩,Z3635,(R (R Z5187 u56 56) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5192,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1058 86),Z6784,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2344 u110 110),(R Z7753 u98 98),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3656⟩,⟨⟨Z247,(R Z5735 u56 56),Z247,Z247⟩,⟨(R u28 (R u26 Z1398 26) 28),Z6991,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,(R u113 Z2743 113),(R Z4079 u76 76)⟩,⟨⟨Z492,(R Z6152 u44 44),Z492,Z492⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7163 u44 44) u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3071,(R Z4781 u56 56)⟩,⟨⟨(R u79 Z747 79),(R (R Z6552 u44 44) u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z2072 102),(R (R Z7537 u88 88) u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u63 Z3274 63),(R Z4994 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5267,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1179 u88 88),Z6817,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7779 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3759⟩,⟨⟨(R u102 Z291 102),(R Z5851 u56 56),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u28 Z1414 28),(R Z7054 u88 88),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u127 Z2849 127),Z4364⟩,⟨⟨(R u79 Z557 79),(R Z6282 u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1815 u100 100),(R Z7361 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z3152 127),(R Z4880 u56 56)⟩,⟨⟨(R u15 Z766 15),(R Z6620 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2131,(R (R Z7566 u88 88) u118 118),Z2131,Z2131⟩,Z3352,(R (R Z5033 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5457,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1277,(R Z6847 u98 98),Z1277,Z1277⟩,⟨(R u113 Z2530 113),(R (R (R Z7843 u44 44) u110 110) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3813⟩,⟨⟨Z353,(R Z5992 u98 98),Z353,Z353⟩,⟨Z1510,(R Z7089 u88 88),Z1510,Z1510⟩,(R u113 Z2953 113),Z4552⟩,⟨⟨(R u79 Z660 79),(R (R Z6382 u44 44) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1899 102),(R (R Z7449 u98 98) u110 110),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3210,(R (R Z4917 u76 76) u112 112)⟩,⟨⟨Z948,(R Z6698 u110 110),Z948,Z948⟩,⟨Z2165,(R Z7689 u98 98),Z2165,Z2165⟩,Z3458,(R Z5070 u56 56)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5508,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1307 26),(R (R Z6881 u116 116) u118 118),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u49 Z2598 49),Z3879⟩,⟨⟨(R u65 Z434 65),Z6068,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7128 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z3014 u90 90),(R (R Z4748 u56 56) u76 76)⟩,⟨⟨Z708,(R Z6494 u98 98),Z708,Z708⟩,⟨Z2004,(R (R Z7517 u44 44) u88 88),Z2004,Z2004⟩,(R u127 Z3252 127),(R Z4955 u76 76)⟩,⟨⟨(R u28 Z979 28),Z6735,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2236,(R Z7729 u110 110),Z2236,Z2236⟩,Z3551,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5221,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1110 86),(R (R Z6796 u88 88) u98 98),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2351,(R (R (R Z7759 u44 44) u98 98) u110 110),Z2351,Z2351⟩,Z3683⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5744 u56 56),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u28 Z1402 28),(R (R Z6998 u98 98) u116 116),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z4104 u76 76)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6164 u118 118),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7167 u110 110) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3100,Z4806⟩,⟨⟨(R u79 Z751 79),(R (R Z6562 u98 98) u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2089,(R (R Z7547 u44 44) u88 88),Z2089,Z2089⟩,(R u127 Z3295 127),(R (R Z4999 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5307 u56 56) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1190,Z6833,Z1190,Z1190⟩,⟨(R Z2476 u44 44),(R (R Z7791 u110 110) u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3763⟩,⟨⟨(R u15 Z309 15),(R Z5865 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1479,(R Z7065 u116 116),Z1479,Z1479⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z4456 u112 112)⟩,⟨⟨Z618,Z6292,Z618,Z618⟩,⟨(R u36 Z1822 36),(R Z7397 u118 118),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u127 Z3163 127),(R Z4899 u112 112)⟩,⟨⟨(R u79 Z787 79),(R Z6664 u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2136,(R Z7588 u98 98),Z2136,Z2136⟩,Z3376,(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5481,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6853 u116 116),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u113 Z2535 113),(R (R Z7848 u44 44) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3830⟩,⟨⟨Z377,(R Z6016 u110 110),Z377,Z377⟩,⟨(R u26 Z1519 26),(R Z7094 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u26 Z2978 26),(R (R Z4712 u56 56) u112 112)⟩,⟨⟨Z685,Z6408,Z685,Z685⟩,⟨(R u102 Z1906 102),(R Z7482 u44 44),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R Z3226 u110 110),(R Z4922 u76 76)⟩,⟨⟨Z952,(R Z6706 u116 116),Z952,Z952⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R Z7694 u98 98) u116 116),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,Z3500,Z5095⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5627,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1349 28),(R Z6922 u98 98),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u113 Z2634 113),Z3885⟩,⟨⟨(R u65 Z446 65),(R Z6092 u116 116),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7133 u98 98) u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3024 63),Z4757⟩,⟨⟨(R Z720 u110 110),(R Z6518 u110 110),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2024,(R (R Z7522 u88 88) u98 98),Z2024,Z2024⟩,(R u127 Z3256 127),(R (R Z4963 u56 56) u76 76)⟩,⟨⟨Z989,Z6740,Z989,Z989⟩,⟨Z2271,(R Z7734 u98 98),Z2271,Z2271⟩,Z3595,(R Z5174 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5244 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,(R (R Z6803 u88 88) u116 116),Z1130,Z1130⟩,⟨Z2358,(R (R (R Z7763 u98 98) u110 110) u116 116),Z2358,Z2358⟩,Z3703⟩,⟨⟨(R u86 Z281 86),Z5752,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u28 (R u26 Z1406 26) 28),(R Z7006 u116 116),(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,Z2806,(R Z4120 u76 76)⟩,⟨⟨Z512,Z6250,Z512,Z512⟩,⟨(R u36 Z1770 36),(R (R Z7317 u88 88) u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R Z3121 u92 92) u116 116),(R Z4835 u56 56)⟩,⟨⟨Z758,(R Z6584 u44 44),Z758,Z758⟩,⟨Z2110,(R Z7551 u88 88),Z2110,Z2110⟩,Z3318,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5312,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z6837 u118 118),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u49 Z2510 49),(R Z7796 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3773⟩,⟨⟨(R u79 Z334 79),(R (R Z5870 u56 56) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1495,(R Z7077 u44 44),Z1495,Z1495⟩,Z2912,Z4508⟩,⟨⟨(R u79 Z645 79),Z6316,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1830 36),(R (R Z7406 u44 44) u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z3175,(R Z4904 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6678 u44 44) u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2144,(R Z7602 u116 116),Z2144,Z2144⟩,Z3393,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5490 u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z6865 u110 110),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,(R u49 Z2543 49),Z3854⟩,⟨⟨Z397,Z6032,Z397,Z397⟩,⟨Z1536,Z7106,Z1536,Z1536⟩,Z2992,(R Z4733 u76 76)⟩,⟨⟨Z691,(R Z6430 u44 44),Z691,Z691⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118),(R (R Z7491 u88 88) u98 98),(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118)⟩,(R u63 Z3233 63),(R Z4930 u76 76)⟩,⟨⟨(R Z966 u81 81),Z6720,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z7701 u110 110),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,Z3519,Z5127⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5660 u56 56),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1388 u92 92),(R (R Z6949 u88 88) u98 98),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u36 Z2667 36),Z4008⟩,⟨⟨(R u65 Z452 65),Z6106,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1624 28),(R Z7141 u110 110),(R u28 Z1624 28),(R u28 Z1624 28)⟩,(R u127 Z3049 127),Z4767⟩,⟨⟨(R u15 Z726 15),(R Z6526 u118 118),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2030,(R (R (R Z7527 u88 88) u98 98) u110 110),Z2030,Z2030⟩,(R u127 Z3260 127),(R Z4980 u76 76)⟩,⟨⟨Z1023,(R Z6745 u116 116),Z1023,Z1023⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z7739 u98 98) u118 118),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3620,(R Z5184 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5261,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,(R Z6808 u98 98),Z1167,Z1167⟩,⟨Z2367,(R (R Z7767 u98 98) u116 116),Z2367,Z2367⟩,Z3721⟩,⟨⟨(R u86 Z287 86),Z5846,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R Z7031 u110 110) u116 116),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,(R u127 Z2840 127),(R Z4244 u56 56)⟩,⟨⟨(R u79 Z550 79),Z6262,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1809,(R Z7355 u98 98),Z1809,Z1809⟩,(R u63 Z3127 63),(R Z4855 u112 112)⟩,⟨⟨(R u15 Z762 15),(R Z6596 u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2121,(R (R (R Z7561 u88 88) u110 110) u116 116),Z2121,Z2121⟩,Z3323,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5441,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1241 26),(R (R Z6843 u44 44) u98 98),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u113 Z2525 113),(R Z7831 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3795⟩,⟨⟨(R u79 Z343 79),Z5960,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1500,(R Z7084 u88 88),Z1500,Z1500⟩,(R u113 Z2940 113),Z4536⟩,⟨⟨(R u79 Z656 79),(R Z6350 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z7441 u116 116),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,Z3196,(R Z4910 u76 76)⟩,⟨⟨Z917,(R Z6686 u44 44),Z917,Z917⟩,⟨Z2154,(R Z7629 u110 110),Z2154,Z2154⟩,Z3433,(R (R Z5054 u56 56) u76 76)⟩⟩,⟨⟨⟨Z173,(R (R Z5503 u56 56) u112 112),Z173,Z173⟩,⟨(R u26 Z1298 26),(R (R Z6875 u44 44) u116 116),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u49 Z2549 49),Z3868⟩,⟨⟨(R Z405 u88 88),(R Z6048 u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u86 Z1546 86),(R Z7124 u110 110),(R u86 Z1546 86),(R u86 Z1546 86)⟩,Z3003,(R Z4740 u76 76)⟩,⟨⟨Z696,(R Z6440 u116 116),Z696,Z696⟩,⟨Z1977,(R (R Z7498 u88 88) u116 116),Z1977,Z1977⟩,(R u127 Z3248 127),(R Z4935 u76 76)⟩,⟨⟨(R u28 Z975 28),(R Z6728 u116 116),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2217,(R Z7715 u116 116),Z2217,Z2217⟩,Z3545,Z5140⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5705 u56 56),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1393,(R (R Z6956 u88 88) u116 116),Z1393,Z1393⟩,(R u49 Z2707 49),(R Z4064 u76 76)⟩,⟨⟨Z472,(R Z6130 u98 98),Z472,Z472⟩,⟨(R Z1656 u88 88),Z7157,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u127 Z3057 127),Z4776⟩,⟨⟨(R u79 Z743 79),(R Z6534 u98 98),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z2048 36),(R Z7532 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3264,(R (R Z4988 u56 56) u76 76)⟩,⟨⟨(R u86 Z1051 86),(R Z6774 u44 44),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2318,(R (R Z7749 u44 44) u98 98),Z2318,Z2318⟩,Z3637,(R Z5188 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5218 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1075 u81 81),(R Z6790 u116 116),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2345 u110 110),(R (R Z7754 u44 44) u98 98),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3661⟩,⟨⟨Z258,Z5736,Z258,Z258⟩,⟨(R u28 Z1399 28),(R Z6992 u98 98),(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u113 Z2745 113),(R Z4080 u76 76)⟩,⟨⟨Z503,(R Z6156 u110 110),Z503,Z503⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7164 u44 44) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u28 Z3086 28),Z4782⟩,⟨⟨(R u79 Z748 79),(R (R Z6556 u98 98) u110 110),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7538 u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u127 Z3291 127),(R Z4995 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5290,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1180 u88 88),(R Z6829 u98 98),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7787 u44 44) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3760⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z5862,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1447,Z7057,Z1447,Z1447⟩,(R u127 Z2850 127),Z4424⟩,⟨⟨(R Z562 u76 76),(R Z6284 u116 116),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1817,(R (R Z7389 u44 44) u116 116),Z1817,Z1817⟩,(R u127 Z3153 127),Z4881⟩,⟨⟨(R u15 Z767 15),(R Z6644 u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2133,(R Z7578 u98 98),Z2133,Z2133⟩,Z3372,(R Z5035 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5460 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1280,Z6849,Z1280,Z1280⟩,⟨(R u113 Z2531 113),(R (R Z7845 u44 44) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3816⟩,⟨⟨Z365,Z5994,Z365,Z365⟩,⟨(R u26 Z1512 26),(R (R Z7090 u44 44) u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u113 Z2956 113),Z4644⟩,⟨⟨Z669,(R (R Z6386 u88 88) u110 110),Z669,Z669⟩,⟨(R u102 Z1900 102),(R (R Z7450 u98 98) u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3216,(R (R Z4918 u56 56) u76 76)⟩,⟨⟨Z949,(R Z6700 u110 110),Z949,Z949⟩,⟨Z2166,(R Z7690 u98 98),Z2166,Z2166⟩,Z3460,Z5071⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5601,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u26 (R Z1313 u18 18) 26),(R Z6882 u116 116),(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,(R u49 Z2610 49),Z3880⟩,⟨⟨(R u65 Z437 65),(R Z6082 u44 44),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7130 u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z3015 u90 90),(R Z4749 u76 76)⟩,⟨⟨Z709,(R Z6496 u98 98),Z709,Z709⟩,⟨Z2006,(R (R Z7518 u88 88) u110 110),Z2006,Z2006⟩,(R u127 Z3253 127),(R Z4958 u76 76)⟩,⟨⟨Z980,Z6737,Z980,Z980⟩,⟨Z2238,(R (R Z7730 u116 116) u118 118),Z2238,Z2238⟩,Z3564,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z6797 u88 88),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2352,(R (R (R Z7760 u44 44) u98 98) u116 116),Z2352,Z2352⟩,Z3684⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5748 u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u28 Z1403 28),(R (R Z6999 u98 98) u118 118),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6166,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7168 u110 110) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3109,(R Z4809 u112 112)⟩,⟨⟨(R u79 Z753 79),(R (R Z6564 u98 98) u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2090,(R (R Z7548 u88 88) u110 110),Z2090,Z2090⟩,(R u127 Z3297 127),(R Z5000 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5308 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1199,(R Z6834 u44 44),Z1199,Z1199⟩,⟨(R Z2477 u44 44),(R (R Z7792 u110 110) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3764⟩,⟨⟨(R u15 Z320 15),(R Z5867 u56 56),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1480,Z7067,Z1480,Z1480⟩,(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z4460 u56 56)⟩,⟨⟨(R u15 Z621 15),(R Z6294 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1824 36),(R Z7400 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u127 Z3164 127),(R Z4901 u56 56)⟩,⟨⟨(R u79 Z792 79),Z6672,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2141,(R Z7590 u98 98),Z2141,Z2141⟩,Z3378,(R Z5041 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5484 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6854 u118 118),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u113 Z2537 113),(R (R Z7852 u116 116) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3845⟩,⟨⟨Z378,(R Z6018 u116 116),Z378,Z378⟩,⟨(R u86 Z1528 86),Z7096,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u26 Z2981 26),(R Z4716 u112 112)⟩,⟨⟨Z688,(R Z6410 u98 98),Z688,Z688⟩,⟨(R u102 Z1907 102),(R Z7487 u116 116),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R (R Z3227 u110 110) u118 118),(R Z4924 u76 76)⟩,⟨⟨Z961,(R Z6708 u116 116),Z961,Z961⟩,⟨(R (R Z2184 u98 98) u110 110),(R (R Z7695 u98 98) u118 118),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,Z3501,(R Z5099 u56 56)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5648 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1350 28),(R Z6928 u110 110),(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u113 Z2635 113),Z3922⟩,⟨⟨(R u65 Z447 65),(R Z6096 u118 118),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1606,(R (R Z7134 u98 98) u116 116),Z1606,Z1606⟩,(R u63 Z3025 63),Z4761⟩,⟨⟨(R Z721 u110 110),(R Z6520 u110 110),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z2025,(R (R Z7524 u88 88) u98 98),Z2025,Z2025⟩,(R u127 Z3257 127),(R Z4964 u76 76)⟩,⟨⟨(R u28 Z990 28),Z6741,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z7736 u44 44) u98 98),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3596,(R Z5175 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5245,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,(R (R Z6804 u88 88) u118 118),Z1135,Z1135⟩,⟨Z2360,(R (R (R Z7764 u98 98) u110 110) u118 118),Z2360,Z2360⟩,Z3710⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z5832 u56 56) u112 112),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R Z7007 u118 118),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,(R u63 Z2826 63),Z4140⟩,⟨⟨(R u15 Z518 15),(R Z6254 u98 98),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u36 Z1771 36),(R Z7319 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R Z3122 u92 92) u116 116),Z4836⟩,⟨⟨(R u15 Z759 15),(R Z6588 u110 110),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2112,(R (R Z7553 u88 88) u110 110),Z2112,Z2112⟩,Z3319,(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5432,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1208 u22 22) u56 56),Z6838,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨(R u49 Z2514 49),(R (R Z7809 u44 44) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3774⟩,⟨⟨(R u79 Z335 79),(R Z5871 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1496,(R Z7078 u110 110),Z1496,Z1496⟩,(R u49 Z2920 49),Z4524⟩,⟨⟨(R u79 Z646 79),(R Z6330 u44 44),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1831 36),(R (R Z7407 u88 88) u110 110),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z3177,(R Z4906 u76 76)⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R (R Z6680 u44 44) u116 116),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2145,Z7604,Z2145,Z2145⟩,Z3395,(R (R (R Z5051 u56 56) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5491 u56 56),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u28 (R u26 Z1292 26) 28),(R Z6866 u116 116),(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,(R u49 Z2544 49),Z3860⟩,⟨⟨(R Z400 u88 88),Z6038,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u86 Z1540 86),(R Z7118 u98 98),(R u86 Z1540 86),(R u86 Z1540 86)⟩,Z2994,(R Z4734 u76 76)⟩,⟨⟨Z692,(R Z6432 u44 44),Z692,Z692⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),(R Z7492 u88 88),(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,(R u63 Z3234 63),(R Z4932 u76 76)⟩,⟨⟨(R Z967 u81 81),(R Z6721 u98 98),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z7702 u116 116),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,Z3524,(R Z5135 u56 56)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5662,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1389 u92 92),(R Z6950 u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2669 u56 56),Z4044⟩,⟨⟨Z455,(R Z6116 u88 88),Z455,Z455⟩,⟨Z1630,(R Z7142 u116 116),Z1630,Z1630⟩,(R u127 Z3050 127),Z4769⟩,⟨⟨(R u15 Z731 15),(R Z6528 u118 118),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z2035 36),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u127 Z3261 127),(R Z4984 u76 76)⟩,⟨⟨Z1037,Z6747,Z1037,Z1037⟩,⟨Z2295,(R Z7740 u98 98),Z2295,Z2295⟩,Z3632,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5264 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1168,Z6809,Z1168,Z1168⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7768 u98 98) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3735⟩,⟨⟨(R u102 Z288 102),(R (R Z5847 u56 56) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u28 Z1411 28),(R (R Z7034 u116 116) u118 118),(R u28 Z1411 28),(R u28 Z1411 28)⟩,(R u127 Z2841 127),Z4320⟩,⟨⟨(R u79 Z551 79),(R Z6276 u44 44),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1812 u100 100),(R (R Z7357 u44 44) u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3128 63),(R Z4856 u56 56)⟩,⟨⟨(R u15 Z763 15),Z6600,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2125,(R (R Z7563 u88 88) u110 110),Z2125,Z2125⟩,Z3324,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5443,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1242 26),(R (R Z6844 u98 98) u110 110),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u113 Z2526 113),(R (R Z7834 u44 44) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3800⟩,⟨⟨(R u79 Z344 79),Z5968,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1501 26),(R (R Z7085 u88 88) u98 98),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u113 Z2943 113),(R Z4540 u112 112)⟩,⟨⟨(R u79 Z657 79),(R Z6358 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,(R Z7444 u98 98),Z1871,Z1871⟩,Z3197,(R Z4913 u76 76)⟩,⟨⟨Z939,(R Z6688 u44 44),Z939,Z939⟩,⟨Z2155,(R Z7631 u116 116),Z2155,Z2155⟩,Z3434,(R (R Z5055 u56 56) u76 76)⟩⟩,⟨⟨⟨Z179,(R Z5504 u112 112),Z179,Z179⟩,⟨(R u28 (R u26 Z1300 26) 28),(R Z6877 u44 44),(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,(R u113 (R u82 Z2576 82) 113),Z3873⟩,⟨⟨Z406,Z6052,Z406,Z406⟩,⟨(R Z1549 u90 90),(R Z7125 u116 116),(R Z1549 u90 90),(R Z1549 u90 90)⟩,Z3005,(R Z4743 u76 76)⟩,⟨⟨Z697,Z6445,Z697,Z697⟩,⟨Z1978,(R Z7500 u88 88),Z1978,Z1978⟩,(R u127 Z3249 127),(R Z4936 u76 76)⟩,⟨⟨Z976,Z6732,Z976,Z976⟩,⟨Z2219,(R Z7720 u116 116),Z2219,Z2219⟩,Z3546,Z5141⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5706 u56 56),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z6970,(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,(R u49 Z2719 49),(R Z4072 u76 76)⟩,⟨⟨(R u26 Z475 26),(R Z6132 u98 98),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z7158 u44 44),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u127 Z3061 127),Z4777⟩,⟨⟨(R u79 Z744 79),(R Z6536 u98 98),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z2059 102),(R (R Z7534 u44 44) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u63 Z3265 63),(R Z4989 u76 76)⟩,⟨⟨(R u86 Z1052 86),(R Z6776 u116 116),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2338,(R (R Z7750 u98 98) u110 110),Z2338,Z2338⟩,Z3639,(R Z5189 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18364 ok18364)
