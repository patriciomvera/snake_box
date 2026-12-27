import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s20306 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13691543628) (lf 90117) (lf 90117)) (node (lf 1581231) (lf 122610311200776) (lf 1581231) (lf 1581231)) (node (lf 7583932433) (lf 7453367388276404027404) (lf 7583932433) (lf 7583932433)) (lf 16980599019)) (node (node (lf 112710479093899) (lf 13825064984) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737953558553) (lf 972870984376451114) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 7453331375972059414570) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3219847)) (node (node (lf 3959660571) (lf 16643981356) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 111057654505546) (lf 1564735) (lf 1564735)) (node (lf 827429) (lf 1098987168515031110) (lf 827429) (lf 827429)) (lf 3506497)) (node (node (lf 4362346513) (lf 13690896460) (lf 4362346513) (lf 4362346513)) (node (lf 860169) (lf 909828284765110280) (lf 860169) (lf 860169)) (lf 16577880243) (lf 89619861766160))) (node (node (node (lf 73733) (lf 79170474541072) (lf 73733) (lf 73733)) (node (lf 133602945163411) (lf 972882532268441612) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973385299) (lf 972870983906312228) (lf 5973385299) (lf 5973385299)) (lf 139105067245757)) (node (node (lf 9731956871) (lf 819740897712701468) (lf 9731956871) (lf 9731956871)) (node (lf 32439015923739) (lf 1098983324385181746) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 828760194950823986) (lf 68725718605853) (lf 68725718605853)) (lf 3277077)) (node (node (lf 51129505521677) (lf 102260219002932) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197728441) (lf 120959097700444) (lf 141300197728441) (lf 141300197728441)) (lf 13282196226605860044900) (lf 3342675)) (node (node (lf 1368103) (lf 16107044948) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 945863679390810120) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1135043461982863588) (lf 85766403620892))) (node (node (node (lf 13355901063) (lf 119856431841296) (lf 13355901063) (lf 13355901063)) (node (lf 33538930286629) (lf 122608700391460) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1098979471933243428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 974943)) (node (node (lf 3422773267) (lf 119857237147676) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150620029082) (lf 105015977771068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 9002893914660080746552) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 990895282651873420) (lf 16107044916) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115943859833552900) (lf 990868890009567240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8389435437) (lf 3342691)) (node (node (lf 1507494) (lf 105015709261880) (lf 1507494) (lf 1507494)) (node (lf 630797) (lf 1098993765584617480) (lf 630797) (lf 630797)) (lf 16577880247) (lf 119857706909740))) (node (node (node (lf 11476770955) (lf 105557411659800) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407757334) (lf 1004410480183771174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 1098997064119549988) (lf 66526426882073) (lf 66526426882073)) (lf 2105473)) (node (node (lf 3691192343) (lf 102260219002924) (lf 3691192343) (lf 3691192343)) (node (lf 35738221912093) (lf 107759119622212) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876131) (lf 990895279094595644) (lf 1876131) (lf 1876131)) (lf 3375413)) (node (node (lf 1826977) (lf 117660227125306) (lf 1826977) (lf 1826977)) (node (lf 581701) (lf 828755793682972680) (lf 581701) (lf 581701)) (lf 16040911023) (lf 3506553)) (node (node (lf 4094009387) (lf 122608163454984) (lf 4094009387) (lf 4094009387)) (node (lf 113813078204559) (lf 747674510937079820) (lf 113813078204559) (lf 113813078204559)) (lf 141303956283609) (lf 864791194952532022)))) (node (node (node (node (lf 1138821) (lf 1335380) (lf 1138821) (lf 1138821)) (node (lf 1974465) (lf 134153237331976) (lf 1974465) (lf 1974465)) (node (lf 50033618214931) (lf 891789699013197836) (lf 50033618214931) (lf 50033618214931)) (lf 16846315707)) (node (node (lf 112710479093893) (lf 14630469656) (lf 112710479093893) (lf 112710479093893)) (node (lf 66524816023605) (lf 1099000916034355242) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407790235) (lf 846770195413827626) (lf 138003407790235) (lf 138003407790235)) (lf 3293443)) (node (node (lf 6107389979) (lf 864786790262145070) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 972892981051457618) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 990907373722501202) (lf 16443547845) (lf 16443547845)) (lf 3227973)) (node (node (lf 303139) (lf 119860458373196) (lf 303139) (lf 303139)) (node (lf 99740291233317385855918146) (lf 101162049536008) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 9224480056519836713138) (lf 10939924496))) (node (node (node (lf 2483134469) (lf 783705503087034384) (lf 2483134469) (lf 2483134469)) (node (lf 1089973376418857106) (lf 105012756545548) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 846774590507466788) (lf 64327135158341) (lf 64327135158341)) (lf 141304224522429)) (node (node (lf 13892706439) (lf 10469408796) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550600218) (lf 1004410481391730744) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839352759550854397980) (lf 9002857882564526833714) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3490073)) (node (node (lf 85837127663781805736280076) (lf 105558753935412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17248559289) (lf 134153237332072) (lf 17248559289) (lf 17248559289)) (lf 876587) (lf 3440987)) (node (node (lf 56628540137479) (lf 119861129461846) (lf 56628540137479) (lf 56628540137479)) (node (lf 1679437) (lf 1098986069003108360) (lf 1679437) (lf 1679437)) (lf 138554908754148) (lf 10940022812))) (node (node (node (lf 9739988966106397196292) (lf 85764859985944) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64325255864357) (lf 115461539381284) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441649815) (lf 103361072824356) (lf 119311441649815) (lf 119311441649815)) (lf 2105583)) (node (node (lf 12013756563) (lf 819750793317302316) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026805) (lf 1004411581708681284) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 9003002001051137835064) (lf 1827035) (lf 1827035)) (lf 3162407)) (node (node (lf 270351) (lf 9150449851752004452406) (lf 270351) (lf 270351)) (node (lf 1026932878448541828) (lf 97859890610184) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13429734147099646853164) (lf 3260781)) (node (node (lf 90068884478223274941366282) (lf 14966128703) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849541) (lf 120953259130888) (lf 121509793849541) (lf 121509793849541)) (lf 2039929) (lf 136350381572140))) (node (node (node (lf 13624369291) (lf 131948911951896) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 105014501376038) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644776150) (lf 765703203097755686) (lf 16644776150) (lf 16644776150)) (lf 8658034801)) (node (node (lf 5838921751) (lf 112155823800364) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810925) (lf 1004413780866187334) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 891820485338775620) (lf 1990891) (lf 1990891)) (lf 3522871)) (node (node (lf 1826971) (lf 112163071557696) (lf 1826971) (lf 1826971)) (node (lf 860231) (lf 990885382684229640) (lf 860231) (lf 860231)) (lf 7584211049) (lf 3375485)) (node (node (lf 4094009357) (lf 108864469516296) (lf 4094009357) (lf 4094009357)) (node (lf 999912930287337614) (lf 7305676342096147333132) (lf 999912930287337614) (lf 999912930287337614)) (lf 1153058410315284696) (lf 1135007172595253302)))) (node (node (node (node (lf 1204359) (lf 14631329882) (lf 1204359) (lf 1204359)) (node (lf 32439284441139) (lf 1004393985764278284) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 990868890815528972) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2072701)) (node (node (lf 918820095354028164) (lf 1117024657037197336) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11511308765289750364184) (lf 1004413779524010034) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9224371956933029609626) (lf 891806191687614506) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178765)) (node (node (lf 14698127515) (lf 136351119769646) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 122609640210514) (lf 1564847) (lf 1564847)) (node (lf 7449927719) (lf 1098997064119681112) (lf 7449927719) (lf 7449927719)) (lf 3162443)) (node (node (lf 1368227) (lf 13825114190) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 909830483788398600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 66528305913909) (lf 10939105304))) (node (node (node (lf 4630814725) (lf 9664036880) (lf 4630814725) (lf 4630814725)) (node (lf 3825639475) (lf 122606686879780) (lf 3825639475) (lf 3825639475)) (node (lf 5973385285) (lf 990889780730806308) (lf 5973385285) (lf 5973385285)) (lf 9445872513900345000124)) (node (node (lf 1140957193) (lf 864776895999770652) (lf 1140957193) (lf 1140957193)) (node (lf 103916399583387) (lf 972882535221231672) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 972875383026942002) (lf 139103053766813) (lf 139103053766813)) (lf 3522845)) (node (node (lf 103914654638221) (lf 112155823800372) (lf 103914654638221) (lf 103914654638221)) (node (lf 614467) (lf 765688905285599240) (lf 614467) (lf 614467)) (lf 16846250187) (lf 3277149)) (node (node (lf 12282355879) (lf 138552827412566) (lf 12282355879) (lf 12282355879)) (node (lf 5167996997) (lf 108858631045128) (lf 5167996997) (lf 5167996997)) (lf 8121147479) (lf 10939170860))) (node (node (node (lf 2885787659) (lf 95660598984728) (lf 2885787659) (lf 2885787659)) (node (lf 7852236853) (lf 120952655151140) (lf 7852236853) (lf 7852236853)) (node (lf 9076798002144061571222) (lf 990899676335603748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056431)) (node (node (lf 3557007385) (lf 112155286732844) (lf 3557007385) (lf 3557007385)) (node (lf 33539064504365) (lf 945863680263340100) (lf 33539064504365) (lf 33539064504365)) (node (lf 942181) (lf 882808888037507132) (lf 942181) (lf 942181)) (lf 3309867)) (node (node (lf 778267) (lf 131953610063926) (lf 778267) (lf 778267)) (node (lf 47834057990151) (lf 108856349065224) (lf 47834057990151) (lf 47834057990151)) (lf 7584210991) (lf 3178869)) (node (node (lf 837765199679471754) (lf 12818087944) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120960038027460) (lf 828739301008506892) (lf 120960038027460) (lf 120960038027460)) (lf 66527500640313) (lf 11678277678))) (node (node (node (lf 42334217707533) (lf 1116992771199516696) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651925158) (lf 882810541734133802) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644776150) (lf 909818391173873702) (lf 16644776150) (lf 16644776150)) (lf 17249050865)) (node (node (lf 14429642887) (lf 117653516222508) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472891) (lf 108864469794886) (lf 139101174472891) (lf 139101174472891)) (node (lf 8929278100447367282850) (lf 9002956971651933814852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440955)) (node (node (lf 1564815) (lf 12885590080) (lf 1564815) (lf 1564815)) (node (lf 729157) (lf 846774590507466760) (lf 729157) (lf 729157)) (lf 7852679251) (lf 3359103)) (node (node (lf 11745452175) (lf 111057050353672) (lf 11745452175) (lf 11745452175)) (node (lf 647245) (lf 6936777489418304241676) (lf 647245) (lf 647245)) (lf 1153058410180837560) (lf 1116994973108994106)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (node (lf 92487031301390908245950482) (lf 882810539720867852) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 981902380672499858) (lf 828755793682972708) (lf 981902380672499858) (lf 981902380672499858)) (lf 8389566525)) (node (node (lf 3154239499) (lf 918820090991181852) (lf 3154239499) (lf 3154239499)) (node (lf 16711688377) (lf 990896933328093234) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605909) (lf 990885383489945642) (lf 68725718605909) (lf 68725718605909)) (lf 3293453)) (node (node (lf 14698373275) (lf 12214255668) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 118754235899992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16577781959) (lf 3162451)) (node (node (lf 10773348927599370608674) (lf 136353267253326) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 129207314784459) (lf 103361072824328) (lf 129207314784459) (lf 129207314784459)) (lf 112434676543674628493180980) (lf 131952334995480))) (node (node (node (lf 2617368583) (lf 113259361976336) (lf 2617368583) (lf 2617368583)) (node (lf 64325524299827) (lf 105015977410596) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852499029) (lf 882806686598234148) (lf 7852499029) (lf 7852499029)) (lf 1056891)) (node (node (lf 87970662170764) (lf 10469670940) (lf 87970662170764) (lf 87970662170764)) (node (lf 138001260109979) (lf 882808887433527356) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553297944732) (lf 8117414170323392626744) (lf 138553297944732) (lf 138553297944732)) (lf 3490079)) (node (node (lf 846764701413228684) (lf 688180) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1663171) (lf 891789696731021320) (lf 1663171) (lf 1663171)) (lf 8389484589) (lf 3162467)) (node (node (lf 15503646887) (lf 136355548954736) (lf 15503646887) (lf 15503646887)) (node (lf 6241755205) (lf 111057654333448) (lf 6241755205) (lf 6241755205)) (lf 16712130791) (lf 105564055535660))) (node (node (node (lf 2885902347) (lf 360472) (lf 2885902347) (lf 2885902347)) (node (lf 31339772796967) (lf 134153237332004) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401685) (lf 111057654333476) (lf 5973401685) (lf 5973401685)) (lf 2023647)) (node (node (lf 10182836931263069306884) (lf 426028) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 68723570860061) (lf 1004421477313478724) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 8117513251714218213436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440943)) (node (node (lf 1319067) (lf 918836584202731578) (lf 1319067) (lf 1319067)) (node (lf 963883583311200390) (lf 120952453365768) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175194319) (lf 3252619)) (node (node (lf 8633913991695749628042) (lf 122606686879752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120960037978252) (lf 972854491231846412) (lf 120960037978252) (lf 120960037978252)) (lf 113643749955258445145505848) (lf 1335348))) (node (node (node (lf 81000834017453136196747268) (lf 112155823800344) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1515577) (lf 1004413778987139114) (lf 1515577) (lf 1515577)) (node (lf 67626206978123) (lf 7231952432688632627242) (lf 67626206978123) (lf 67626206978123)) (lf 17248952513)) (node (node (lf 5972893705) (lf 138546787287084) (lf 5972893705) (lf 5972893705)) (node (lf 138551351550138) (lf 1004418179181199434) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047258181) (lf 9003002007648207601732) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 2214830097) (lf 131954281152576) (lf 2214830097) (lf 2214830097)) (node (lf 5973254153) (lf 1098976173398310920) (lf 5973254153) (lf 5973254153)) (lf 16846332147) (lf 3539327)) (node (node (lf 96218744414351) (lf 118753631862792) (lf 96218744414351) (lf 96218744414351)) (node (lf 647185) (lf 7305739392490930634764) (lf 647185) (lf 647185)) (lf 8255332411) (lf 12886237248))))) (node (node (node (node (node (lf 155659) (lf 1080976071694614604) (lf 155659) (lf 155659)) (node (lf 1433745) (lf 12818645000) (lf 1433745) (lf 1433745)) (node (lf 925713) (lf 7969876222341210996748) (lf 925713) (lf 925713)) (lf 16980599003)) (node (node (lf 86321394720901) (lf 688152) (lf 86321394720901) (lf 86321394720901)) (node (lf 66524816023607) (lf 990896932791222314) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 7748479281151949111338) (lf 121510733439179) (lf 121510733439179)) (lf 3227907)) (node (node (lf 6107144219) (lf 16912449580) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 122609103339594) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 945866979402203210) (lf 7852564549) (lf 7852564549)) (lf 3522881)) (node (node (lf 10805813393) (lf 1080976068271833164) (lf 10805813393) (lf 10805813393)) (node (lf 7047159817) (lf 945857082320945160) (lf 7047159817) (lf 7047159817)) (lf 16846315731) (lf 819744752043212816))) (node (node (node (lf 2483101701) (lf 981863889643962384) (lf 2483101701) (lf 2483101701)) (node (lf 837769598262853778) (lf 972854491702034444) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995625029) (lf 93465468026916) (lf 51132995625029) (lf 51132995625029)) (lf 139105067049149)) (node (node (lf 11745239183) (lf 837755296490618908) (lf 11745239183) (lf 11745239183)) (node (lf 67623924949035) (lf 1099000916571226162) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 9002839868166017318962) (lf 68725718556701) (lf 68725718556701)) (lf 3293461)) (node (node (lf 4093878285) (lf 12482723892) (lf 4093878285) (lf 4093878285)) (node (lf 12953559201) (lf 120953259155548) (lf 12953559201) (lf 12953559201)) (lf 1925227) (lf 3408215)) (node (node (lf 30239724199943) (lf 16643981396) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634004080183119200394) (lf 972885277557686280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1135043461982863588) (lf 89620667072540))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (node (lf 4094107701) (lf 108864469516324) (lf 4094107701) (lf 4094107701)) (node (lf 103367511432038939215052822) (lf 882808885621522468) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 115457138689183988937637950)) (node (node (lf 5570453523) (lf 131951865233436) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 1099000917242314812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 891813888269008952) (lf 778331) (lf 778331)) (lf 3260709)) (node (node (lf 990895282853224588) (lf 16643981364) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125907840311429) (lf 76972793364488) (lf 125907840311429) (lf 125907840311429)) (lf 8389238829) (lf 3211625)) (node (node (lf 32438747504683) (lf 105015977697340) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241755205) (lf 990910671452045320) (lf 6241755205) (lf 6241755205)) (lf 16577781975) (lf 1335340))) (node (node (node (lf 13624254603) (lf 112155286732824) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 1004411579695415334) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 120953259130916) (lf 8120901717) (lf 8120901717)) (lf 8658067577)) (node (node (lf 5838675991) (lf 12482723884) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311917) (lf 122608700686404) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925351) (lf 9003002003250161090620) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 1269911) (lf 136351925076026) (lf 1269911) (lf 1269911)) (node (lf 5973270597) (lf 846770192460890120) (lf 5973270597) (lf 5973270597)) (lf 16040714415) (lf 3539321)) (node (node (lf 3020251149) (lf 107764957872136) (lf 3020251149) (lf 3020251149)) (node (lf 131405532717199) (lf 6789167508031340363788) (lf 131405532717199) (lf 131405532717199)) (lf 141303956283577) (lf 981884785264377910)))) (node (node (node (node (lf 1204357) (lf 1597524) (lf 1204357) (lf 1204357)) (node (lf 1974417) (lf 134148203995144) (lf 1974417) (lf 1974417)) (node (lf 102158438020456222141603906) (lf 909804097522712588) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846250203)) (node (node (lf 702640716170477700) (lf 16107044888) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279119897) (lf 1004403883919212594) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 9002857878166480322602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3318163)) (node (node (lf 10537361555) (lf 95663149187118) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 972892974609006674) (lf 1581247) (lf 1581247)) (node (lf 16376438980) (lf 9003002015344788996178) (lf 16376438980) (lf 16376438980)) (lf 3260741)) (node (node (lf 319523) (lf 131955086458956) (lf 319523) (lf 319523)) (node (lf 99739700883462732043010058) (lf 1098979471933243400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007157) (lf 1080953530431176720))) (node (node (node (lf 4630618117) (lf 864770297587662864) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273685835922) (lf 76972794044428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704933445) (lf 882803388063301668) (lf 5704933445) (lf 5704933445)) (lf 139104664395965)) (node (node (lf 13892968591) (lf 1080949679992504348) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648939) (lf 1004411580903374904) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492372788570325020) (lf 882803390479368242) (lf 12839492372788570325020) (lf 12839492372788570325020)) (lf 3391773)) (node (node (lf 103914386186381) (lf 12885426228) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545760) (lf 134148204068959) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7181262891) (lf 3490139)) (node (node (lf 10846928735012479320070) (lf 8855419057754612645974) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167996997) (lf 945864778902454280) (lf 5167996997) (lf 5167996997)) (lf 138555110105316) (lf 1080953531236483100))) (node (node (node (lf 1138699) (lf 918820090991050776) (lf 1138699) (lf 1138699)) (node (lf 7852204085) (lf 122609640030244) (lf 7852204085) (lf 7852204085)) (node (lf 135804116164807) (lf 1098981670956531748) (lf 135804116164807) (lf 135804116164807)) (lf 2105567)) (node (node (lf 14161240211) (lf 100059182432300) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026797) (lf 909834889686761540) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 1098979471933636664) (lf 1827031) (lf 1827031)) (lf 3211559)) (node (node (lf 778273) (lf 112162400469046) (lf 778273) (lf 778273)) (node (lf 125357547602052) (lf 101158828146696) (lf 125357547602052) (lf 125357547602052)) (lf 13429788193594112835628) (lf 3342701)) (node (node (lf 90068884532266470469812234) (lf 12818645087) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 112713566560397) (lf 134148204068872) (lf 112713566560397) (lf 112713566560397)) (lf 66528306077785) (lf 136352529055788))) (node (node (node (lf 13624500363) (lf 136347495333912) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 1099000915765919782) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777878) (lf 6936777503711955402790) (lf 1777878) (lf 1777878)) (lf 8658034753)) (node (node (lf 12282159251) (lf 13690830892) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 1004418178912763974) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 9002902928456405270596) (lf 1925283) (lf 1925283)) (lf 3277113)) (node (node (lf 1237135) (lf 9150503900445091135552) (lf 1237135) (lf 1237135)) (node (lf 581641) (lf 93465468026888) (lf 581641) (lf 581641)) (lf 925801) (lf 3391869)) (node (node (lf 1433647) (lf 108858027065352) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 7969759128750899150860) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1153058410315284664) (lf 864793393975787578)))) (node (node (node (node (lf 1335431) (lf 1080983768276009050) (lf 1335431) (lf 1335431)) (node (lf 32439284424723) (lf 860280996711710732) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438020456222074355730) (lf 1098955282677825548) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8658067573)) (node (node (lf 918820095555379332) (lf 1135043453861691416) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953526455) (lf 972882534818578482) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 909820590197129258) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195149)) (node (node (lf 12550627475) (lf 837769590141796404) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 1099000918718709842) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1098999263142936668) (lf 6912794663) (lf 6912794663)) (lf 3244363)) (node (node (lf 1400995) (lf 117661569302606) (lf 1400995) (lf 1400995)) (node (lf 120410416455883) (lf 945859281344233480) (lf 120410416455883) (lf 120410416455883)) (lf 68727329169461) (lf 13086588952))) (node (node (node (lf 13221601413) (lf 9664102416) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864371) (lf 122606955348004) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852466261) (lf 97863514603556) (lf 7852466261) (lf 7852466261)) (lf 1153060609606779068)) (node (node (lf 10035172900632860393480) (lf 105563585773596) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001394393259) (lf 1004421476508172344) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053652125) (lf 9002983983354093436978) (lf 139103053652125) (lf 139103053652125)) (lf 3359007)) (node (node (lf 121506840682637) (lf 13690830900) (lf 121506840682637) (lf 121506840682637)) (node (lf 680003) (lf 828739301008310280) (lf 680003) (lf 680003)) (lf 16846250155) (lf 3293533)) (node (node (lf 11745419399) (lf 131956025983066) (lf 11745419399) (lf 11745419399)) (node (lf 42336231399437) (lf 1098987168514752520) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447) (lf 4496719916))) (node (node (node (lf 5033271307) (lf 3490021400) (lf 5033271307) (lf 5033271307)) (node (lf 7852171301) (lf 12818645028) (lf 7852171301) (lf 7852171301)) (node (lf 9076798002144061472918) (lf 107759119400996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056415)) (node (node (lf 5704491033) (lf 5637570604) (lf 5704491033) (lf 5704491033)) (node (lf 68723570860085) (lf 1004418178778546244) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 891816087292264508) (lf 876647) (lf 876647)) (lf 3326251)) (node (node (lf 778263) (lf 7527136375461634375738) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 111055640756232) (lf 127008023109831) (lf 127008023109831)) (lf 7449731119) (lf 3277173)) (node (node (lf 1053944579064422562) (lf 6375637000) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 112713499443340) (lf 846753699786424332) (lf 112713499443340) (lf 112713499443340)) (lf 113643749955258445950943320) (lf 100066497314868))) (node (node (node (lf 42334217805837) (lf 918839882200645656) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 882798991828877354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2031833) (lf 1098969576328986662) (lf 2031833) (lf 2031833)) (lf 17249050817)) (node (node (lf 14429905047) (lf 688172) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021021) (lf 108858631249990) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 972885278631592004) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 1826959) (lf 1135012667535818816) (lf 1826959) (lf 1826959)) (node (lf 860229) (lf 882803388063301640) (lf 860229) (lf 860229)) (lf 7852679219) (lf 3383707)) (node (node (lf 16040452267) (lf 115455096930312) (lf 16040452267) (lf 16040452267)) (node (lf 7583948877) (lf 801717706465624076) (lf 7583948877) (lf 7583948877)) (lf 2056315) (lf 1135009371618508858)))) (node (node (node (node (lf 7158066364012550996100) (lf 1117024659922944112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031319405306755432466) (lf 882782499154460684) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089988771729391762) (lf 846770192460890148) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8389369917)) (node (node (lf 3154239495) (lf 85767544471580) (lf 3154239495) (lf 3154239495)) (node (lf 136352328261814) (lf 105015306682418) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398294557) (lf 1098971775352242218) (lf 51133398294557) (lf 51133398294557)) (lf 3326221)) (node (node (lf 8043618171440365453450) (lf 1116992771199516724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 122610042863704) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16577781927) (lf 3227987)) (node (node (lf 10773348923200854310916) (lf 138552290541646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 1098981670956531720) (lf 129207314800843) (lf 129207314800843)) (lf 112434676557187076642734132) (lf 136350381572120))) (node (node (node (lf 11208351879) (lf 9664364560) (lf 11208351879) (lf 11208351879)) (node (lf 3557187621) (lf 122608163455012) (lf 3557187621) (lf 3557187621)) (node (lf 7852433477) (lf 972878680487821348) (lf 7852433477) (lf 7852433477)) (lf 1056863)) (node (node (lf 1204243) (lf 1080949679992766492) (lf 1204243) (lf 1204243)) (node (lf 138001260044443) (lf 972882535489667132) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135028616763637916) (lf 846777891995222072) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3522847)) (node (node (lf 990879889489084556) (lf 131948912214068) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1728707) (lf 909804095508938760) (lf 1728707) (lf 1728707)) (lf 8389533773) (lf 3195235)) (node (node (lf 15503515783) (lf 138554572243056) (lf 15503515783) (lf 15503515783)) (node (lf 630853) (lf 1098989367538040840) (lf 630853) (lf 630853)) (lf 16712130775) (lf 105557613084716))) (node (node (node (lf 5033517067) (lf 136347495268376) (lf 5033517067) (lf 5033517067)) (node (lf 30239992635415) (lf 134155384815652) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603545) (lf 990907372917112868) (lf 48934106603545) (lf 48934106603545)) (lf 1958111)) (node (node (lf 10182981046451145162756) (lf 138546787024940) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 35738221977645) (lf 990899682979577924) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892581) (lf 945859282820808764) (lf 1892581) (lf 1892581)) (lf 3457327)) (node (node (lf 1319063) (lf 9298077849736501100602) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 6979616776) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040943823) (lf 3375481)) (node (node (lf 33538124898341) (lf 105014769303560) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 76972793561100) (lf 1695823) (lf 1695823)) (lf 136905775554777) (lf 131952334995508))) (node (node (node (lf 81000834017453136398098436) (lf 981896874993221656) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 35737953558581) (lf 945860936517435434) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398212635) (lf 8117396148228301717546) (lf 51133398212635) (lf 51133398212635)) (lf 1157563659344281792)) (node (node (lf 5973155865) (lf 14362001452) (lf 5973155865) (lf 5973155865)) (node (lf 1135012671898730652) (lf 972888583004946506) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 1098986069003403332) (lf 7047258149) (lf 7047258149)) (lf 3375425)) (node (node (lf 4362346525) (lf 136352327729216) (lf 4362346525) (lf 4362346525)) (node (lf 7046995977) (lf 846777889042399240) (lf 7046995977) (lf 7046995977)) (lf 16443662547) (lf 10939293740)) (node (node (lf 131403384971431) (lf 122610042732552) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583948817) (lf 828739304229896204) (lf 7583948817) (lf 7583948817)) (lf 8255266875) (lf 1080969474624847936))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13825761358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1974447) (lf 6980100104) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 8117450174931155845132) (lf 1728595) (lf 1728595)) (lf 16980598971)) (node (node (lf 112709673787525) (lf 131948912214040) (lf 112709673787525) (lf 112709673787525)) (node (lf 66524279136281) (lf 105014769811498) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 7969840210036866383914) (lf 138003542139091) (lf 138003542139091)) (lf 3252619)) (node (node (lf 3959644179) (lf 1135043453861691436) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 1098989372571549770) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 990902975675990090) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 12953329821) (lf 1135019264605585484) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 972878680487821320) (lf 1663051) (lf 1663051)) (lf 16846315699) (lf 864780748316999696))) (node (node (node (lf 4630585349) (lf 9663873040) (lf 4630585349) (lf 4630585349)) (node (lf 1089973376620322978) (lf 990896930777956364) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045651) (lf 1098971775351734308) (lf 64327672045651) (lf 64327672045651)) (lf 141304224719069)) (node (node (lf 13892722831) (lf 864776894657495068) (lf 13892722831) (lf 13892722831)) (node (lf 94905178124558541550665770) (lf 1004406083345154104) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718491165) (lf 7969840214434912895026) (lf 68725718491165) (lf 68725718491165)) (lf 3326229)) (node (node (lf 6241361933) (lf 1135009369000722484) (lf 6241361933) (lf 6241361933)) (node (lf 17248559293) (lf 122610311299164) (lf 17248559293) (lf 17248559293)) (lf 909419) (lf 3490135)) (node (node (lf 56628540203047) (lf 16912449620) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058123378647646346) (lf 990899676335603720) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 138555110105330) (lf 837759151358033948))) (node (node (node (lf 891803995751956615) (lf 136349106503696) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 64325524332597) (lf 122608834625572) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441748167) (lf 972880879511109668) (lf 119311441748167) (lf 119311441748167)) (lf 2105595)) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 891820491177246788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 909828286778523704) (lf 778327) (lf 778327)) (lf 3309861)) (node (node (lf 270363) (lf 16912449588) (lf 270363) (lf 270363)) (node (lf 125358017388738) (lf 1098955282677071880) (lf 125358017388738) (lf 125358017388738)) (lf 13429788193594113032268) (lf 3178861)) (node (node (lf 32438747488267) (lf 107764958093380) (lf 32438747488267) (lf 32438747488267)) (node (lf 5167947789) (lf 118754235842568) (lf 5167947789) (lf 5167947789)) (lf 16577781943) (lf 1597484))) (node (node (node (lf 11476787339) (lf 113254932578328) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957911) (lf 1004418176765280294) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 134148204068900) (lf 5973385241) (lf 5973385241)) (lf 8658067569)) (node (node (lf 5838659603) (lf 105558753935404) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311901) (lf 1098986074036666436) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 1098981670956892220) (lf 1990887) (lf 1990887)) (lf 3408183)) (node (node (lf 1269903) (lf 138550948364346) (lf 1269903) (lf 1269903)) (node (lf 7047012421) (lf 882798990016725000) (lf 7047012421) (lf 7047012421)) (lf 8855513644349823500462) (lf 3187075)) (node (node (lf 4094009381) (lf 107758515421192) (lf 4094009381) (lf 4094009381)) (node (lf 131405532684431) (lf 6936741460621285212172) (lf 131405532684431) (lf 131405532684431)) (lf 136905641107641) (lf 12215148598)))) (node (node (node (node (lf 1335429) (lf 14362632278) (lf 1335429) (lf 1335429)) (node (lf 131954281660560) (lf 105012755988492) (lf 131954281660560) (lf 131954281660560)) (node (lf 102157552558725185994768402) (lf 945832894541742092) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16846250171)) (node (node (lf 918813498284261508) (lf 16643981336) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524816023577) (lf 882810542271004722) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 7305793452179133595690) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326211)) (node (node (lf 10537361547) (lf 1135002771930906670) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 115461539561554) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1098993765584797778) (lf 7047274567) (lf 7047274567)) (lf 3293509)) (node (node (lf 352291) (lf 136353133035596) (lf 352291) (lf 352291)) (node (lf 99740291179273090748661770) (lf 882808885621522440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68727597867093) (lf 1116982327450206224))) (node (node (node (lf 303109) (lf 918813493921415184) (lf 303109) (lf 303109)) (node (lf 33538930286643) (lf 122604942589964) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852433491) (lf 891810587452260388) (lf 7852433491) (lf 7852433491)) (lf 1153060609606975708)) (node (node (lf 7600842263877932630150) (lf 7527091322972686172188) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399648923) (lf 909832140437930040) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766861) (lf 9002902918560800620594) (lf 139103053766861) (lf 139103053766861)) (lf 3440925)) (node (node (lf 121506572230797) (lf 1116998268757737524) (lf 121506572230797) (lf 121506572230797)) (node (lf 565315) (lf 134155384815720) (lf 565315) (lf 565315)) (lf 16040943819) (lf 3539291)) (node (node (lf 10847144907794593103878) (lf 131955757547606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6241755211) (lf 972886377069330440) (lf 6241755211) (lf 6241755211)) (lf 8121147507) (lf 1116982328255512604))) (node (node (node (lf 1006739467) (lf 927827290380009496) (lf 1006739467) (lf 1006739467)) (node (lf 4094074917) (lf 118760074313764) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061571270) (lf 891820483057057828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105535)) (node (node (lf 14161436819) (lf 102258474123308) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 909834883244310596) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 7453367414664683094076) (lf 1827023) (lf 1827023)) (lf 3162411)) (node (node (lf 221207) (lf 12214501430) (lf 221207) (lf 221207)) (node (lf 1026932878448541828) (lf 103358119837704) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13429788190295175299116) (lf 3285391)) (node (node (lf 129205167055019) (lf 105012755791880) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849485) (lf 765688905285795852) (lf 121509793849485) (lf 121509793849485)) (lf 66528306077753) (lf 138549404860460))) (node (node (node (lf 1155085) (lf 864791188308672536) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 860285396771553322) (lf 135801968320663) (lf 135801968320663)) (node (lf 16644776150) (lf 846767996390572070) (lf 16644776150) (lf 16644776150)) (lf 8657969217)) (node (node (lf 14429642899) (lf 1135019264605519916) (lf 14429642899) (lf 14429642899)) (node (lf 68723570745373) (lf 1004421477447696454) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 909834883848290372) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 1564823) (lf 9298077853035035983936) (lf 1564823) (lf 1564823)) (node (lf 5973270537) (lf 1098971775351734280) (lf 5973270537) (lf 5973270537)) (lf 17181843694) (lf 3416479)) (node (node (lf 11142328850567594852366) (lf 122608834625544) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998018190) (lf 765688909446594572) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1121531563521802424) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 1135026963804553306) (lf 1204363) (lf 1204363)) (node (lf 63225878470707) (lf 860285394758287372) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 91266444738596) (lf 133605361377491) (lf 133605361377491)) (lf 8658067549)) (node (node (lf 3154255887) (lf 783712100156801052) (lf 3154255887) (lf 3154255887)) (node (lf 136902151184567) (lf 972875382422962226) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 945849387216158762) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 14698111123) (lf 864791188308672564) (lf 14698111123) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 990910678095855704) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16040911047) (lf 3260747)) (node (node (lf 1466531) (lf 119860592590926) (lf 1466531) (lf 1466531)) (node (lf 129206509478091) (lf 972880879511109640) (lf 129206509478091) (lf 129206509478091)) (lf 112434676557187077582258228) (lf 10939170840))) (node (node (node (lf 2617319431) (lf 105562780467216) (lf 2617319431) (lf 2617319431)) (node (lf 33538661834789) (lf 122607492284452) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045637) (lf 1098976173398310948) (lf 64327672045637) (lf 64327672045637)) (lf 1139548161054572732)) (node (node (lf 9731956877) (lf 112160655638556) (lf 9731956877) (lf 9731956877)) (node (lf 102816351084699) (lf 122607895380024) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297944780) (lf 990889781536456754) (lf 138553297944780) (lf 138553297944780)) (lf 3408159)) (node (node (lf 121508719763613) (lf 1135019264605519924) (lf 121508719763613) (lf 121508719763613)) (node (lf 1614019) (lf 846753699786227720) (lf 1614019) (lf 1614019)) (lf 15772246187) (lf 3318163)) (node (node (lf 15503581351) (lf 136354072559706) (lf 15503581351) (lf 15503581351)) (node (lf 6241755211) (lf 945866977925742600) (lf 6241755211) (lf 6241755211)) (lf 7986667575) (lf 100066497314860))) (node (node (node (lf 2885804043) (lf 5637505048) (lf 2885804043) (lf 2885804043)) (node (lf 93091568025198314593337380) (lf 6980100132) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 108858631045156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056383)) (node (node (lf 5704687641) (lf 117653515960364) (lf 5704687641) (lf 5704687641)) (node (lf 33539064438813) (lf 972885284470063172) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 8117477222917199183932) (lf 942183) (lf 942183)) (lf 3359023)) (node (node (lf 778255) (lf 864793388674187322) (lf 778255) (lf 778255)) (node (lf 118211393151111) (lf 115454224138248) (lf 118211393151111) (lf 118211393151111)) (lf 16175194347) (lf 3309941)) (node (node (lf 1053937981793255562) (lf 14965571592) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120960038027404) (lf 882782497342259212) (lf 120960038027404) (lf 120960038027404)) (lf 113643749955258445950943288) (lf 102265520603188))) (node (node (node (lf 81000834017446539126980612) (lf 12885426200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651826838) (lf 1004411579963850794) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 6936777505910978658346) (lf 1794139) (lf 1794139)) (lf 17249018097)) (node (node (lf 963870385950048390) (lf 131948912214060) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139101174472861) (lf 122608834904134) (lf 139101174472861) (lf 139101174472861)) (node (lf 860261) (lf 9002983993249698086980) (lf 860261) (lf 860261)) (lf 3506491)) (node (node (lf 8191210140627507527822) (lf 117660629778496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 565257) (lf 972875381952888840) (lf 565257) (lf 565257)) (lf 8255332403) (lf 3473791)) (node (node (lf 11745419407) (lf 122609640030216) (lf 11745419407) (lf 11745419407)) (node (lf 5302231057) (lf 6936804511016068513804) (lf 5302231057) (lf 5302231057)) (lf 8389615707) (lf 927847087293972544)))) (node (node (node (node (lf 1089541) (lf 1135039058432458864) (lf 1089541) (lf 1089541)) (node (lf 102816619585683) (lf 1004411577950584844) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 882798990016725028) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 114852675792889672658288700)) (node (node (lf 5301985295) (lf 10469343260) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 97863514972210) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 6936804531906789441586) (lf 68725718605901) (lf 68725718605901)) (lf 3490065)) (node (node (lf 1286173) (lf 1135007169977434164) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705568800) (lf 1098997069152944216) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 15503777959) (lf 3277139)) (node (node (lf 10773348927598900822020) (lf 14362001492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439435) (lf 891820483057057800) (lf 120410416439435) (lf 120410416439435)) (lf 139104933028083) (lf 138549404860440))) (node (node (node (lf 13355835527) (lf 8043744265628499492880) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 107764957872164) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 990893079265738788) (lf 1761367) (lf 1761367)) (lf 1007735)) (node (node (lf 417811) (lf 1134992876326518812) (lf 417811) (lf 417811)) (node (lf 7010609527555859234970) (lf 1004421476776607804) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135028616763637916) (lf 9002857885863061717048) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3178789)) (node (node (lf 990895282853224602) (lf 14362001460) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1613893) (lf 945832893064773640) (lf 1613893) (lf 1613893)) (lf 8389533741) (lf 3260771)) (node (node (lf 8486322024707295297670) (lf 105014769737770) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 761933) (lf 990907372917112840) (lf 761933) (lf 761933)) (lf 16712130743) (lf 10939433004))) (node (node (node (lf 9597722763) (lf 100059182432280) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 1004400584578973734) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 115455700910116) (lf 8120901719) (lf 8120901719)) (lf 1958079)) (node (node (lf 10182981059645284696068) (lf 12214255660) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 35738221977629) (lf 990899676537126980) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 972880880585080892) (lf 1925349) (lf 1925349)) (lf 3162419)) (node (node (lf 1319055) (lf 113262180548666) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 134148203511816) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943791) (lf 3424633)) (node (node (lf 24741897609229) (lf 122607492284424) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1098955282677268492) (lf 5302214727) (lf 5302214727)) (lf 136905775554745) (lf 138549404860468))) (node (node (node (lf 86321394720907) (lf 13690830872) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339772813337) (lf 1004418177033715754) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626072694859) (lf 828755796904312874) (lf 67626072694859) (lf 67626072694859)) (lf 3162371)) (node (node (lf 84628054252200188107210760) (lf 14630469676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138551150198940) (lf 972888576562495562) (lf 138551150198940) (lf 138551150198940)) (node (lf 958565) (lf 945864780378947654) (lf 958565) (lf 958565)) (lf 3408193)) (node (node (lf 2214797329) (lf 138551351017536) (lf 2214797329) (lf 2214797329)) (node (lf 860249) (lf 882806686598234120) (lf 860249) (lf 860249)) (lf 16443662515) (lf 1335363)) (node (node (lf 131403384971407) (lf 120959097602056) (lf 131403384971407) (lf 131403384971407)) (node (lf 925773) (lf 846753702739410956) (lf 925773) (lf 925773)) (lf 8255135803) (lf 1135012670153392192))))) (node (node (node (node (node (lf 1106053) (lf 13826023502) (lf 1106053) (lf 1106053)) (node (lf 1581201) (lf 14966128648) (lf 1581201) (lf 1581201)) (node (lf 50033618231379) (lf 882782499758440460) (lf 50033618231379) (lf 50033618231379)) (lf 16846315739)) (node (node (lf 112710479126669) (lf 14362001432) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737953542169) (lf 1098983323848310826) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139083) (lf 8117414162626811232298) (lf 138003542139083) (lf 138003542139083)) (lf 3285391)) (node (node (lf 3959644171) (lf 837765192095268910) (lf 3959644171) (lf 3959644171)) (node (lf 516151) (lf 1099000918181838922) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 1098989367538286666) (lf 6778560549) (lf 6778560549)) (lf 3178821)) (node (node (lf 1335331) (lf 117661435084876) (lf 1335331) (lf 1335331)) (node (lf 50033081278475) (lf 990893079265738760) (lf 50033081278475) (lf 50033081278475)) (lf 16309182643) (lf 981874338628845584))) (node (node (node (lf 106501) (lf 85771570872336) (lf 106501) (lf 106501)) (node (lf 1089971177395601554) (lf 990868890211549196) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820755) (lf 828760191729549348) (lf 6241820755) (lf 6241820755)) (lf 141304224719037)) (node (node (lf 13892706443) (lf 85767544537116) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 882810542673657912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788973043788) (lf 846774593460338738) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3424537)) (node (node (lf 6241624093) (lf 918839882200645684) (lf 6241624093) (lf 6241624093)) (node (lf 12953526433) (lf 1098999268176199772) (lf 12953526433) (lf 12953526433)) (lf 876619) (lf 3391835)) (node (node (lf 56628003266567) (lf 1135039055815114836) (lf 56628003266567) (lf 56628003266567)) (node (lf 8634058124478159274122) (lf 107759119400968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136355885498596) (lf 864780749122306076))) (node (node (node (lf 1677860873) (lf 138548129792016) (lf 1677860873) (lf 1677860873)) (node (lf 3825639461) (lf 122609103093796) (lf 3825639461) (lf 3825639461)) (node (lf 135804250415303) (lf 990895278289027108) (lf 135804250415303) (lf 135804250415303)) (lf 2105591)) (node (node (lf 14161207443) (lf 95661001654316) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 891820484734795844) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 972878681561825336) (lf 778319) (lf 778319)) (lf 3326245)) (node (node (lf 270359) (lf 105565330604086) (lf 270359) (lf 270359)) (node (lf 112163408068740) (lf 93461307228168) (lf 112163408068740) (lf 112163408068740)) (lf 13429788193594113032236) (lf 3244397)) (node (node (lf 58827831894059) (lf 118760074371160) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241755149) (lf 1098997064119549960) (lf 6241755149) (lf 6241755149)) (lf 16577650871) (lf 131952334995500))) (node (node (node (lf 11476885643) (lf 426008) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669491) (lf 1004421475300212774) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901657) (lf 6936741474914936373286) (lf 8120901657) (lf 8120901657)) (lf 8658067521)) (node (node (lf 5838659591) (lf 12885426220) (lf 5838659591) (lf 5838659591)) (node (lf 33538661785629) (lf 1099000917779185732) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892515) (lf 7969885260326791331908) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 1564827) (lf 918839882737614912) (lf 1564827) (lf 1564827)) (node (lf 4765294601) (lf 891806189405683720) (lf 4765294601) (lf 4765294601)) (lf 1974385) (lf 3219847)) (node (node (lf 3020201997) (lf 122608700391432) (lf 3020201997) (lf 3020201997)) (node (lf 1071978770998051014) (lf 7231889365801174908940) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 141303956054201) (lf 1080963977066709046)))) (node (node (node (node (lf 1138823) (lf 14631067738) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 122604942032908) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 972854492306014220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846119099)) (node (node (lf 918820095555379338) (lf 16912449560) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11511056563710617616408) (lf 1004411580500721714) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9224371956933029675162) (lf 882798992432857130) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211529)) (node (node (lf 12550643867) (lf 918829987132964910) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 115455701016658) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 990910672257384536) (lf 7047274535) (lf 7047274535)) (lf 3342661)) (node (node (lf 417827) (lf 138552156323916) (lf 417827) (lf 417827)) (node (lf 99740291233316286277107722) (lf 891816085010481160) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 68727597867061) (lf 1134996725959720976))) (node (node (node (lf 565253) (lf 79170474704912) (lf 565253) (lf 565253)) (node (lf 31339638579237) (lf 1098983321835044876) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241853525) (lf 972875381952888868) (lf 6241853525) (lf 6241853525)) (lf 1153060609606975676)) (node (node (lf 1187857) (lf 102265050841116) (lf 1187857) (lf 1187857)) (node (lf 138001394393267) (lf 1004418177973239864) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733389981) (lf 909824988243640370) (lf 121510733389981) (lf 121510733389981)) (lf 3490077)) (node (node (lf 121508719730843) (lf 1135012667535654964) (lf 121508719730843) (lf 121508719730843)) (node (lf 581699) (lf 76968229961736) (lf 581699) (lf 581699)) (lf 16040943787) (lf 3244381)) (node (node (lf 10847144912192639614982) (lf 136353804124246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 630859) (lf 990900775847247880) (lf 630859) (lf 630859)) (lf 8121147495) (lf 1134996726765027356))) (node (node (node (lf 1812045835) (lf 10469212184) (lf 1812045835) (lf 1812045835)) (node (lf 64325524299813) (lf 122610042732580) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191327264458147414166) (lf 945863679390810148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056439)) (node (node (lf 5704458259) (lf 105557411659820) (lf 5704458259) (lf 5704458259)) (node (lf 68723839311931) (lf 945863686705791044) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 8117450201319434911804) (lf 876645) (lf 876645)) (lf 3244331)) (node (node (lf 221199) (lf 119858981978166) (lf 221199) (lf 221199)) (node (lf 5839052807) (lf 107756703219720) (lf 5839052807) (lf 5839052807)) (lf 13429788193593710182444) (lf 3482023)) (node (node (lf 129205167022219) (lf 76972189384712) (lf 129205167022219) (lf 129205167022219)) (node (lf 121509793800333) (lf 801717702841630732) (lf 121509793800333) (lf 121509793800333)) (lf 66528305946681) (lf 95662008336430))) (node (node (node (lf 24740957921293) (lf 12214255640) (lf 24740957921293) (lf 24740957921293)) (node (lf 7010591510958326464662) (lf 860288695306485802) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644776150) (lf 9002893904764476096550) (lf 16644776150) (lf 16644776150)) (lf 17249050873)) (node (node (lf 12282159239) (lf 13825065004) (lf 12282159239) (lf 12282159239)) (node (lf 106115557187741) (lf 1004423676470984774) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990819) (lf 8117513256112264724548) (lf 1990819) (lf 1990819)) (lf 3391803)) (node (node (lf 1826967) (lf 113262583201856) (lf 1826967) (lf 1826967)) (node (lf 7047012361) (lf 828760191729549320) (lf 7047012361) (lf 7047012361)) (lf 1990771) (lf 3539325)) (node (node (lf 11745452199) (lf 111063492804616) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 9002776796880513089548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153058410315055288) (lf 1080966176089964602)))) (node (node (node (node (lf 1335435) (lf 16107462768) (lf 1335435) (lf 1335435)) (node (lf 92484965266054652776169490) (lf 860288693293219852) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970954113218) (lf 801734195516096548) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8389566557)) (node (node (lf 5301739535) (lf 85765396987932) (lf 5301739535) (lf 5301739535)) (node (lf 16711622839) (lf 1004421476105519154) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294605) (lf 972870984980430890) (lf 51133398294605) (lf 51133398294605)) (lf 3260685)) (node (node (lf 14698111115) (lf 100061195714612) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601592) (lf 118760074444888) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040911015) (lf 3342667)) (node (node (lf 10773132750418740527108) (lf 131955220676686) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113813212455051) (lf 990895278289027080) (lf 113813212455051) (lf 113813212455051)) (lf 112434528969722038816768052) (lf 1335320))) (node (node (node (lf 4764803079) (lf 112159850332176) (lf 4764803079) (lf 4764803079)) (node (lf 4094074931) (lf 122607894986788) (lf 4094074931) (lf 4094074931)) (node (lf 6241820741) (lf 846777889042399268) (lf 6241820741) (lf 6241820741)) (lf 1153060609204125884)) (node (node (lf 10805715085) (lf 113260167282716) (lf 10805715085) (lf 10805715085)) (node (lf 138001260109995) (lf 882810542942093372) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510666272924) (lf 1098976173398753330) (lf 121510666272924) (lf 121510666272924)) (lf 3473695)) (node (node (lf 121508719730829) (lf 13825065012) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 882782497342062600) (lf 1630403) (lf 1630403)) (lf 1126030764498567338) (lf 3514795)) (node (node (lf 12282290311) (lf 138553095848026) (lf 12282290311) (lf 12282290311)) (node (lf 5167996941) (lf 972888576092618760) (lf 5167996941) (lf 5167996941)) (lf 16712130803) (lf 102265520603180))) (node (node (node (lf 5033287691) (lf 117653515894808) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 14966128676) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1098987168514752548) (lf 1777753) (lf 1777753)) (lf 2023663)) (node (node (lf 5704687645) (lf 119852807651372) (lf 5704687645) (lf 5704687645)) (node (lf 68723570860077) (lf 972885278027612228) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 909830485801779260) (lf 942187) (lf 942187)) (lf 3408175)) (node (node (lf 86441664369572614215221262) (lf 105565599039546) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 118753161674760) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16175194343) (lf 3342709)) (node (node (lf 1053944578863022218) (lf 105014500835336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 990904631520952460) (lf 891789696731217932) (lf 990904631520952460) (lf 990904631520952460)) (lf 113643749955258445950812216) (lf 119857706909748))) (node (node (node (lf 81000834017453136398098442) (lf 1116998268757737496) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9076653868811560468630) (lf 909832139498405930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 6936804527508742930474) (lf 51133398278219) (lf 51133398278219)) (lf 17249018049)) (node (node (lf 3825410057) (lf 136347495596076) (lf 3825410057) (lf 3825410057)) (node (lf 105565801365660) (lf 1099000917913403462) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852597349) (lf 990899677141106756) (lf 7852597349) (lf 7852597349)) (lf 3522875)) (node (node (lf 2214830105) (lf 119859653066816) (lf 2214830105) (lf 2214830105)) (node (lf 7047159877) (lf 97863514603528) (lf 7047159877) (lf 7047159877)) (lf 16577896691) (lf 3506559)) (node (node (lf 16040452263) (lf 118760074313736) (lf 16040452263) (lf 16040452263)) (node (lf 925775) (lf 7231952416195958210572) (lf 925775) (lf 925775)) (lf 8389615675) (lf 981890282822516800)))) (node (node (node (node (lf 872488965) (lf 1135043456478969976) (lf 872488965) (lf 872488965)) (node (lf 133603213631667) (lf 1004418175020449804) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 891806189405683748) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139105067245789)) (node (node (lf 9731956875) (lf 7527055294175667142684) (lf 9731956875) (lf 9731956875)) (node (lf 33539064487979) (lf 122607492726834) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398229021) (lf 7969822200036403380274) (lf 51133398229021) (lf 51133398229021)) (lf 3178773)) (node (node (lf 1946378253) (lf 864793387331960884) (lf 1946378253) (lf 1946378253)) (node (lf 12953559225) (lf 1099000919121363032) (lf 12953559225) (lf 12953559225)) (lf 8121098345) (lf 3293523)) (node (node (lf 88255274414894044026257412) (lf 14630469716) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634058124478226456770) (lf 909834881834975240) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 139104933028069) (lf 89620667007004))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (node (lf 7852171315) (lf 107758515421220) (lf 7852171315) (lf 7852171315)) (node (lf 48934106587207) (lf 101162049536036) (lf 48934106587207) (lf 48934106587207)) (lf 1007711)) (node (node (lf 679955) (lf 117658213859356) (lf 679955) (lf 679955)) (node (lf 9224227824150620029098) (lf 990895278490615868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297830044) (lf 882806689014251576) (lf 138553297830044) (lf 138553297830044)) (lf 3195173)) (node (node (lf 8117414157133615939724) (lf 14630469684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5704884293) (lf 972854491231649800) (lf 5704884293) (lf 5704884293)) (lf 7583932461) (lf 3309923)) (node (node (lf 1515687) (lf 105015306608690) (lf 1515687) (lf 1515687)) (node (lf 6241755149) (lf 115455700910088) (lf 6241755149) (lf 6241755149)) (lf 16577880279) (lf 117658683621420))) (node (node (node (lf 10403029131) (lf 102258474123288) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 1004403883113906214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401625) (lf 118754235842596) (lf 5973401625) (lf 5973401625)) (lf 9445859000902036996286)) (node (node (lf 10182981059645553131524) (lf 918836583665713196) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 68723839311925) (lf 107764958167108) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 9002983988851651575868) (lf 1990885) (lf 1990885)) (lf 3326259)) (node (node (lf 1564833) (lf 12482936890) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 882796790993436680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911055) (lf 3449251)) (node (node (lf 3020251173) (lf 105015977410568) (lf 3020251173) (lf 3020251173)) (node (lf 131405532717255) (lf 6936723446222775697420) (lf 131405532717255) (lf 131405532717255)) (lf 136905775325369) (lf 138546787147828))) (node (node (node (lf 112709673787531) (lf 1117004865827602456) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524279136309) (lf 972882534281707562) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 7231970447087142141994) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3187075)) (node (node (lf 1269787) (lf 16107044908) (lf 1269787) (lf 1269787)) (node (lf 138551351550108) (lf 111063493050442) (lf 138551351550108) (lf 138551351550108)) (node (lf 827461) (lf 972886378143219782) (lf 827461) (lf 827461)) (lf 3440961)) (node (node (lf 4362346521) (lf 113263388508236) (lf 4362346521) (lf 4362346521)) (node (lf 729097) (lf 891813885987192840) (lf 729097) (lf 729097)) (lf 16577880275) (lf 89619861700624)) (node (node (lf 8781505959233624260750) (lf 120952655151112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 630801) (lf 9002857861673805905932) (lf 630801) (lf 630801)) (lf 16980599027) (lf 112155823800355))))))
set_option maxRecDepth 524288 in
private def p20306 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cf63b9873c8d1b1dcc34646ed8ee61bb2371c7730dc51d363a687528e631d3439846eb8e9a1baa397c7590e5d1c4e3ac87128d2b1d6434a47398eca1ce233ec7650cf91c663b287188c871dd432147418ef2190a39fc7770c851cf63b8864289b31cf426c473b8e76136239cc73909b11aee3a084d88d731cfc26c41578d72055a35bc6b702ad1ace35d81568d1b1acc0ab40058d1a0012344c68900091a0e34180048cfb19f400242a7860a0a9a154c305055111fe261847e888313142204443898a110a68ec3fd1a390e2e198838a871f0cc41c7438986620e22208c3330821366e0c98d9e98a30c346284d238992348a673c30b19cd0d3619a834c9b170c346c54d838a56360a6b1c3391ac535962c38d649aaf0ce46ab4d3d8a0234f26aac3051aa9356e19c8d5a9a6300cc6984349866a0d220ffc31103fd07460c981d083ab064c0ea41d38326074a68ac3391a29122e264848a868b0cd41a243a786720e9a1d0c33907410e7e19c839e87d313341f443e7899a0f9a1f6c4cd07d909c6187827084eb0c3c13a4277861e09da20bc33b082d0b1618682c4857f0c3415f42bd861a0af20dec1910379075e0c981d6848b01941224223832a088a113c195044d107e19d841e88330cec20c435d866e0d7222ac4cb08a9114e265845288a3132c228426f861e09ba139c30f04e508ae0ca822a844b06541124229832a08a20ecc19303b10d7e19b835e86b70cdc1ad4357866e0d5a1acc33706b10e8e19c83a2874b0ce41d2441d86761072226c4cb0899113e265844e86570c2c19544938992124a247c4c9091d1236264848c892313242484233867208ca6c7c3371b35353e19d8d8e90d7064c4354d2b899634aa3afc1951a9d1c4618787108d4f1d7c35346b58d6a055a6d1c4e50b451c9639b87248dcf1d7c3734da1807605d26cfc1f100ca07526cec6a30ea9146e28d85ea9b37010c28e835e9b33180c258863088370cec20d4d97885a33ba358c7050d61316e08485fd080e11fa628c605057d313e62d8c4f084e31426cac5570aaa13c23aec75f0eb9342e685812702462d02685cb35024a2e5a67cccf90856342a6c9c6470c9e18b220dc587019a106a1a6c03306990b0618682c08da71be43694d91899611b26c7c4c90996105a6c6c51b0a2e197a10cc18f0431362e30282c098b710dc2158c5a9aa719c46a94ce78ce60caa496c33b08350b0e18682c292370c3430282c290d714d403581d68ac3198c2c7861c8abb15842ae84f090c3063402881ca90bb2174679836f19cd21761bd836719fd0926124885d10c22454146891a90c30a04142892c90bb0924435885d050621826c4c64f0c8a17ba6c3c6650c3936160158d809b07063402d81ca9b0313fc1a0470d8e6a1c326bfc0bf005a094c2168d2d1afb34a406e46a38e6a1a8a6bdc62b0b491a9637c86a49af319cc3194d778aa20c2404a81ec9aeb199c18c4d7380a235026b8c5010a5206340288d3d039235be3a186bc9adb17fc337865e9ad70cdc26684cb06bd1b763b286dc9ad335a429e853f131d35a6475853b1205359e05280b89acb033420f425f860e097a110c01b0b5608841394d6380c60e826b0c4cb10da006c08581749abf1bec36ac7730da935760af817101711aae3b686aa8bff18042ff84f0812714b42b2408f811e00240494d5b80c60e8a6acc603096218ca1f5c4cd01560faa6abc063074935562fe8109054d354e2aa865e9aa31324186860f0cbd353e2c380cd044d050e2bb84f10b72169a0a0c14102b2050a6a6c23f087602f406f4cc789f606723b3c6bf0d1f1d9c3474b85970a331a2f8c6050cbd17b62f886470bd9352e09b80909a9319c43164d478312094c0ce4b8587022e126a2c19b099e350e3a386c08d0b1b0434286951a810f1e30b83c70a99350600f83c1016201d269fc6170872166269ec1890052079c0cf4d3b8a4e15223a3c7590e8d34e630c85989a6f1d142a4468b8e1a1a2c69ac6c503351a1e34387530b311c462e380f304e519fe388867f0d7a066a699c56b0a9134c627684df069b0f3c1a64d2f885a02fc06f4d2d8a0a094c0cf4d2b8b8e03cc2284d298d861a863a686a09a4f1c443b28690869300cc1a44d25824a0f1c03d46a981c616c407e85d90d521cdc3b04d238c06123a2a7c0610115152e19c8d22899f153c267854a876b149c1da854c9a4714d403583a28c6f01840f781d487d7158c1f543ef899a158c1f74347866a0d1a31ac6350c8a18da690c0410035252626683ea8d9b25243664d1f8eca1c42651c335069921de19a88768e871d94366471d8d0e1c72340c6810e850d2e19a834a92ab1c444a4c7650e891b2e3b386ca90ef14241a646c98eca1b22367c7590d9d21c60c18083027521b607680f1003516ae07780eb00350c6e181831a8b4b16ac26f85a484930924438828b04fe21b2438c249129209f443b4249851209ec1438870848b06440fc81d084730b444aa4233821a04441d2413f82ba059409f422f84c60a6a0cdc1890335087e0c884e5043e06f2116c22d194608cc625822f195108b611c8245045a090461a4233846609246144ca39a3e08e66518239049e309a651cc41046a328a68fcc37193a08f465e4d1d87ee25fa68dc3ff07e220e268cc03b007e05d268ac0331a29345e0108027005a2cba68ac3cb0699) (ReplayFast.packedGroup 6 0x39ba578c3dd0342070231bc373041e18dc562c2531ce518de7198acf06660f74287818b061a0c3c1888223044a00542b784e9005a076431b8a711cc21af2521c6c70c6d27a60f3819a93af350c2a446858a9239b43a543dd87ba0da41ee89d71c9e0e044f4467f83be276a1eeca0307ba39c456f43dd9cfe1a1474089d71c9e2bc45018a4300462b141d483cb15fe0f7473d8a8500b6077c1c6867f14853a062808a428d0b28a45218a0303ce3a0457f80530d0a290c0f385010046066a740ca431452079c2808a03004639a4542819b00a21a1273fc5290a4e2a147348afe9c2b19743268e149487294c4eb8e4f06d2290a73dce7b13ad3886003834a8da3388436886991c4539c64eb8e4f06f639c273ec61b07692b2e028805314e239a45654e7b861a0c3c1888e4b83a6392c0e84e639cc613ec27c8a3c9cc72b7c2838a52958b398c56289d69cf31a042904e7789d2168a728c0511ca139d6112822309ca00440de4e73861a0c3c5728e2915192b165628adf1406393c738c36715e139be03081d89cd7014403a4ac5958a39ac4f14e6d8d8e066a735ce4f06ca27a2562ce4f06de0dec5624e69861a0c44733c53500d6076239fc7250e7d39961d785489cc7275c1a28311061e136c0de8007068d398629487389cbf1a8c06f4e5d8a560e3272dc67d0d7a067272cc5051caf08f40ce47678ece066a72ac50516511c7e38f86c49ca7065c728c6890d89393e18783111c9b147402181bc94d300b412380f714d1392e271800f03790ed6280819f1a860ed2724c6c70339391e2a4874b0d8e0662722c6bd0d8a1b0468f86990e8e0e3403a83fb0a91390e2e484729c83120c6ab4d4180a6350271fc137061a0c2c71ec62b05f538ee2e584330b2d38e6284834c9c6f0eec2a64e358af61682719c30d061e38c606685870455387e70f80749c5f0c341888e189c5b03746ce85969c5704dc3164e298afa0892713c30d06160bda712cdc100f1388e02880789c430a7c29488609c3f1a543604e1d861e0c2c70dc5e50535386603081d094d30374694863693af275c1c08a689c2f34a40ce4e158ada384e188830b0419384616f87589b7b16146de4197805a065a707c163092534860ba80cb1a41383608c860f091d382e08085f7054d382617681c31b6d381e37386f09ad3185c67049af935e35a447f4e058942126c4d24261850a03842d98260935f35a44dd8543131511764d7888d08ba221a4d7c45f08ce26ba701c0f308a9032e06580c702e90c660bf82df0cce0a1c18c4dff861a043c0ba4dfb821e0b0a07ec04701f926660e18dfa922324446ff8911137224044cc8dd7010e14fc4c64dd583aa156c6ea4999830626641f9898d0966021c05c8165027538062b180ab07d937fe4228403137137f60ae813c9bcf03a46f34da78596070c6d34dfb842231d26fcc2a90636372637786fc9223082c4884d5f9abe072a4b1c2f31b91244610482050ce221144bd89011222060404a8dd313320fd44c684b30ada194431982c705e6258c4a181c31b761b5437d8315050e22326fbc84507f226626facdf51089362e0878d8a9beb26e4200898c9be715f42d34df18bfa377a6f7c035035d37b629981d69bd708446aa4de981e6114a6efc1c31aee377c1544de78b6a097a6f2c3930c8a19246f1c4911bc305944a446b18d6204a26efc6ef0dad37760b284909bb71a6c3874dd98d121b426ebc1831acd1a9e35386ff03d9375629a89489aeb180c6ba4dd38ce21dda6e8c4dd09d2169a6e7c6331b9b19442b64dcb863604a435787009ac3020c6b0410b8216043400d40fd81c203f26e4c10f1235371e28485a69b8b191c32786329b8701e42a68dc18d361d2a6dfc5bf0cbd36f62c0865e9b77154c0e54db98c1a0b0a6cfc2e51b3d36de08085f7055136d6284834a9b6704446ba4db18306021c6b34daf80660d1a6d6c19d1b571b1c3874da98b5609d23b7c60f09251ad61c283d48d571aac35a46b18d621dba6d3c1090bfa0aa25f5c1e717d536960e8886b01020f526cfc6670635361608884909b0314741ae4d7f82ca02e26bac393092135ce28081e71a7a350c2a64d718232183c2484d5382f63536336831a9a7f018c0484d2d8cfa1c1a692c0870275331e34486b898b7055c39f47798ab20fb23bbc5590ad91dd62168b5c8ee703342c3822884430c3c11046a988c21aa23b8c0271a491db627e8d3e878f13f41e3476b8986316a3b2c3c51b0918063008d528eb30c0c6ba474f831235fa39bc32d1b011cd60f38d708e57078c6b94705805a34b231bc189198d0e460178d4c863b064c31b4217831e085a0cbc189032d07b6181831c83970c240f6418d831a072a0e4c18d03910c1e198839084c30c1c13041af831606ba0d6c18b035906ae0c581aa871b0cc41c642a5860a0a920cec189033906660c48198833f06240cf421b831e086a18cc30306310c5e1818316862b0c0c18a4341865a0d02207c333081d102e199840a88270ccc209440d86661032240c4c309011ace38286b28e071c1438146f78e0a1bda374c7050dd1055e39b81568d5f1cdc35746f98e6e1caa34ec7370d39001637c80048d8f1be4363469b8df21a6a36fc6f90dbd1a2639a86888e671cd439946998e6a1a6238fc7350e3d1b6e3a786da8ea71db43b547278eda1c9a377c76d0ddd)) (q (ReplayFast.packedGroup 6 0x1c19980bf06da1c346328c131796079c1318d3d0e3e1032131c189003a002c11d824d048e151c65b8ce51996098c1148c73055600d464d8e510335103605f8009000e1cf421e840d08ea0e9468383b712611cf61ae836b1a011c3605f84f3003a15c43868c5f181e06240f382530e7a1c1420886c50d8611d4351874d1a5e16643b6811d0c2212f4687470d803a002c0038571017e137c27984db0e1a2f6c5a1873d081e10f41ae836b18111cf61298e490e411c3605f83330a422d6c386823f04a2092c6198c49187e089c1148263053a0aac60a8c23031600d429481e300a23764430470d8a422d6c2b880bf0e1a103c39087190d4a1d4469785990eda047430884bf18c51c36290843d06ba17661b58c548a4315c405f818903ce094c38286bd0d861c643a6843f881e165c21e85c908dd1016294819b1ade21821b6c457080a0db41ae843d1a5614846098b4301f210fa290c0bf0bb203e45e5852116b5176605f843f18ca151c6be8d3c8a8f08ec1138cb6887f02fc2b8840f0e421a9406e823f04a6089c619436d86da302462a8d011762079c07c874e86db02fc21f836d17962d6c5a185218ae206240f3840f0e3e1c12151c5c71c0508d6018819e83b3141c018819c838b29642eb41af922a015c0ec8235151a00b411d80bd0a4207140d786bd1cc606720d7c3dd0d921b7410c84d5035e00d44f1425d8a0a15cc0ce8219042b1b7435e41c5922a1c3456a8a191c5e29c402b8a8d047600b44e283dd03160c3418083110616096412e8aa7038a151c57285e50f9e241c48489430546085433585d70a0214a43ad819d0e7a1af428887388a8f38bc538843915b604dc18881df112a034c42841c580ae2a341ee8259154e28647178a71017a245411d802d058e062c186830b0346387457285050ae610e40ce8adb0d7a1b0409b86dd0e8e0bec10d8611054207140e181c70cfa151c3d085d90f751c3602b8a8d047628643868057151a08ec188890a8a43286402b8a8d04760c44290890b0e1b38bc538830d114e2482290c30d061610cc2178ae50a422b6a11ac1d9122a015c1ee80310a0e08d450a823b017a217c3868a1690bf217c21b8431087628945108a49145d217e02b8a1510be284c05e823b0a0e00c4196830d061e0c4448b8921121608540ce86bd0d8e069242fc0bd0476277c42f468d8d1a1bea42fc3dd061a0c3c18889171242217c48549df817a08ec2838031086e10c421d8a25144228bc4ef8a17149317946bd49df87ba1c3612c819d0d7a1b2436e821909aa06bc01a89cc846b08d4187830b086e10c421d8e27026e2c9c58a8e1b15e11ab60bd8dca8bb305ec3368dca846b08d41b98e2f150908d611a8373153508d61b9823504760b1c594850700620f740ce8573017a1af436286c30dba1a8c386874d0432086c1c880dd068216642cb825904ba0a840bb8467094a198c09485d90eba1ab242fc1c510bd244e28380311b59229e0e188d290bf141c018832d0316068c72d46bb9c2e037a345c5070062066a11ac1df0a0e00c41968e3f0d1608ec0cf82350d791a2e283803115320f0c31bc68b0681148609b8e3c83b3076455b8ac106f6277a11ac3dd03160c341878311122e248448582151cc1076648a805702be059c2908a19142a04e40188507046a07940cf86bd0d8a1b1c35181d8834b0f740c5830d062206920ecc0bd065a0f7431b8259142e229c35d829f03b2284a35dc30d1242034c42f41d987ba062c1868311061608541668909034b06940d186bb0cfa148c02581d8914f0c3c18588a7072210c45178e1b14411a06186830b119a233c16688968a43245402b85211226076c340491380ae2a3411a830d1c5e2b7c53846819c5e29c2290c521061a0c2c126892112520b2c4694521922610ec550824d0a0e00c40ce86c10d7e1d1c3408a4903b6148430885291c6d14861ee85a50b922a6c287856b0a4129267178a6c92270f74186830f061608d4586842b087610dc2188a4904b2244a524c50700620c341858a4903ca149c1d8819f0d821d1c2a688cd059e233a524ca491cd2393c5828afb155a137427485e50b4d29265438a7b14de2a0c53f8a770af629242f284dd0b4d38ae2f285a4961b08d418681db15bf0a7c4664a598e061d8a524c3cd1c811b7e10d86df0d7528e633581ec922b28e451e4055823a0bda01cc18b00aa00e400249139226245416588ca941b0c3418582fa9143137473b4637861a0c3c1858913122a0b344504157888a0d7202bc05702ae18dc5064a3986ea274232ac67d0d3d18de719830d061e0c2c1118225017615f431b82f90caa0c34326830b1c560bda31bca59149228f451c8637125f1954326862e8c6f10ec017830d0616094430c8d39124a24bc3aa82cd1cbd13e636481ac82af055c27b850315bd055e0ab84f91cdd055e1078e7280af398c0ab86371c662c347378253085602fc4e58031033a39b402b4e6f8bea2ca2736c6c50d46037407b8a028ec3002c00a808c8d5314a42a4405784a6015a2fac30d061e38a20abc63715bd015e0ce8571085a02fc19983dd03160c0435e86c50d861c64351874d081e104469780dd0b2e166423085b101c617d4250810302ee198c2ec86a90ec200d437c81570cfa015c2404d39885a15c469c4e61834a071c39c47579c921d5a727c30d0622) (q (ReplayFast.packedGroup 6 0x2b2457780391c720e7c1d4877515d2079c4f480530a4e1cb212eca190996132419d8d650ffe10646a789d90d060044272823d0872097421d8d6b15de095c5648a631a6206f43ba81eb03de1cd453a46b3943228743598917144a29a450a81bf1215286605f80bd143227242c389d8942b298c19b8917004613ec0ce86c30e9a132c534890b08e217242f28683142a165a512ca1d0d66094c1238683114e242a50ec383122d286626584c9017602fc20f89c8942f079c1b64a15899613242b88573139235944ec4a13805a351a4ecc4cb099a2762503c65b0c9615b24f6c7470a8927665478d8f14b9272626584cd14ca363c5754917899613344f68d8f13b1242e26584cd1556363c52f4775899613343ba490980c20752453c5e51b2121464288866912b13242668063074d21ee019834a90c3132426683cb1ac52086250899e8f9f08340df81fe8e5b132436286c10d321d1c03c854d023a2082394ca311b1e291201cc4c9007218ac25a4409899611aa1a8c40906a219f2359c4cb099a299c6c78aec8d07132c2668a6b1b1e2bda2bac4c911f9140e014819a881b15f420642619c46376c39b40399c7205840b484c90f9d00de01b8039163603e45034039807200dc265846d140e179407b8ab4807300e41d4826110c22b8a1c8c571121634ba01cc03915c609861c888a7164a098459686530c9611fe3168617134910ce26f8ca28723281c516826102e6058405c80b11075098659684cb086611ac58d41778d061c4c1c64039965a10ec44a8b2d0a060d04385874d007215c40bb859704a6295a0bbc037165a00e42b8850306821c1c38c80bf1212103a01cc87b165a140c1a0870b0e9a1c1c36e870f006e272426584c109922c4419d8d65153e15cc3528503065a08fc1c880bd0b32165c0bb81030aea086c10c84a108fe0b6407087290e5a1b9c37b86b304c200e46db49098b92118448448a78ca6192c26483cf096a12dc09b862e87670ecc1a0487b8992267a11ac3411b5608d242fc4c9099a01ac29a83a6909b15f4114439f87920e7a411c62b0971208630884b88d3f003c0454037914e05cc0b084c9006e2c4434f8a2d0172281c0588823080e208234fc0371622245c43d83cf110610ac571403790f6245c01b8a2d079e220c42f8ae2806f13246a784e9099a132c20c8015074e2c0c19884e5002235ac57a857b165a106c54f823f031e02ec48b884d0c2212e408e802700a6036434f867d006e281a426c84d10f7245c45384cb0992284c43d8879080e2c446a7841b0af62a7c596823f10c5284e26484b5096e194c325886115c60e7c58183b7145a04dc71c862e873f132426683a1073e0024432c4dd1945218643083b11605213648b865b0c96133444784b30ada220c42f8ae3079e284c42680d710c9284e0b9816111160fec05c882494230aac17c4917922e295a4efc6530c9618b248bcb2510ce08ec54f87a11622109c44147a1899613243d0491585560bda31bc0310c6d242e6ce85989213364458d49078afa16a204ec09d1b75229e2658886912b00c452b4553813a154c6af4861899213346b183c51459217e21d842b165a1ffc588485188c224f23ffc57b1a9d1f3e09c84b68f77179423647a1867635923baca1d1b1e28423b6c60f02320b0a2bac5750bee086a3aac0431b011d3e33a85ee8be319c42f8473d82b235fa38fc1e70e091be637782a68da708fc1298b488ba7014c2938e448b5f13a40eb45ad8d3234d2289c2ab10d5135630b8d44890319d42f4843d8cae15b21a7c31f05f10d0e27d819a84c714d41d2411f806600740058009000e136c27984dd09be14241a1834f084e1084216811f04c61dd45a2840503ce34f43608747087a135c1e08d32887b34f436087470d7a1c640f380bf06da2eec1d28475082610f41ae828f86d22eca10ac2150435098e2138421085a0e0408fc0bf09be137427984db066631946098bcb03ce098c08f41ad80a60edc03a411f800e34f435e87190d92062405f801d00120ccc08f8c73006a19f402880531936341c1d28475051e07ac0d684d50a26104c680843d06b90a3e00481d4823f001c69e86c30dd61b1435186bd0e32062405f801d06661b4c0de8257037e332c07b828f01b20a440bd866b0246047c18d86ff0e021d7437c85d30c7a16c42d685af08261ce429384808da707ac0f7873519351a8623984d90a4319d432f450d8222124a26cc4730b7611aa1b6c5270ad639921a7c34f06d910361558228871b014c293838c869f137c26e84f309b600740058009000e02fc206857107021364597871f169a0d3c39087190d4a1b4c3a8850d047e2d24114829d05561c345a3450d8ae234bc2cc876d023a184425f8b58869f0ccc2078411087a11d41ae83a516a22d4c28680530a4e0edc3ff834f198d13662b880bf0666062412985210e7a103c208843d08ea0d741d28b3916761434293847709b22d043a686a10b3234bc25ec611023a12f239ec25314861c82290c2530ae202fc2908d3d0d7a1b1436187190d461d342088d2f0b3238ec3b68475023a184425e8bc28e3f094469c81230eaa1a8c697470d8a52078c43045478c0a18ba206c40d07022d12206c38116ba079c1e088e8880b079c11d824d16f22e6c114829d055610145b6438d876e0e321b6c4df09ba13cc26d801d0016) (ReplayFast.packedGroup 6 0x10ec2158bc097432ea42168ba09c8b15c42cc4767806a1d9a720c80107fa205a71fc55b1aae35ba604cc0916ca0dcc5b54c098702302271ece3d17320dcc5c64e3d87020dd46684b319662077c5974beb83be2faa71dc0f7187537661ef80929b4306546d045878b0e376271bc501033938865b081df169531e663c81df18713876222846a9c2f0a3443e4e0b9a3a262c1f8c3f1132d380e0f38c3e9bd315ac698cbfd03ce312266ac1830171268e32b85151a623672231c9a31106118c4464ccf93160cfc4d0495192a20a044454c0986ea323a471cc0912f122be4bc83fd12d10b3616688af05962272166c2e1059a238a5a4c07f010a16aa0eec1dd169133361c08b3e875b056c0b580b887570eac1dc83ad19990eae66a83ab199d327e64f82cf05ca22ba64fc965059a231237bcc3b0476327a372c6e514d90c1618285b304fe08443a086e90dee376e536814d829a0a9a42ec45d10b91be63b982a28dcb1be437245618ac22bb26ddcc9d047630da6d0cdbb003533fe32e865b19fe36840de4dd9819a1072521c355008920d652188349347119c4d14cb18ca2195c6584dcb87ee22026ddc65d0cb603145e14db788e62e126d9c8b312ae0b644be4dad8afa089a6b7c0a507d107162d881c499ff00fc6b74bad99fe0e041b48bac99ff2f141b58cfe96a72d4c62f4d9f84922e126cec51506ad331e663887c844303bc110496f92f225bc1f98968894b129425089889adf1974328865b0c9235ba6c8c52d0745363e02f805d02e93606019808a9aff00f41ad4d7d8a5e07526bac06702e935be6c681bc9ad7213c06b88669acb001c0078090934711944d14d6386f62cfa6afc00f06b5356e29781d28e4b1c9438049358a7a14fc49a4d538ca219243174d47832a09da009c01306b5351627284e90ac934e614389429a6b168c1164ab5857e2ad416043199a6a09da0e2c28d0632163c0e24d3582c60b12699c191032a09c24ecc52f1211215e2af89d888b3215422c88569a63114422680f106b5346e19d833708991e4e3c8879309e11f2e3e487cb09e11f163e187c509e1343e09680909a0f09446304c2f847e30ba67ecc5506ce314a429c07710a6212642a80d7109133a62bd85a68c7b02b40ba45618c7a158262dc45318b61132664c06503a9331e233898c9963124c0b18454995b164c4a14b03822212bc248493b8962361245dc2ab03a522ae0798276888328bc518836f0da503a60748440912f22ec44b88aa91770344069893a912f035445d4077960601dc44b4b0381a2034c4694a2f945e32b463246d38da62c0a656c23f04a630ca639c2f1045128660c18a1898b703b420e410d821a04ea62bc16304ed2c6e0708a6c888716c42214a3194622c6a626c37b06de3132616c031068130261fb896e978703240ba4bbb87ee23ba5d9c61b0c3233225d8c38119112eae08c811308392e76079827489f313e435e4b6d85e618ca5a9c23b19612bbe0648aee969300a42d68e6a968b00a42d68000842b15cc10a46d38da608ec5bc4b3b805a066a596c23b16ed08d6129843b04692c9e09b82fe964b0f3c1a34b1b98ae08fc6164ae580be2b92588c13707a12c364c1853d13092c1608c82c496071b4c5ae4af797662f2c1b28ba895eb0104224835c95df0ab41144aed8cc6163c2eb4aeb8b66038462d469f800e1a7a574c2ab13912b96095808a95c7017c095809095bf00845a748f7826e023a20fc8d311f2163c47b40cb802a022a03dc0cb083d01de06a889a800301ec000807695b70f346ad41fb83f61592482c061011916462c9859112092b561328ac9818a089a55bc1830271086e05e821a956b019c0ea476780461d9a1c8c42d07212ab62808e468ba70ebc2e946d183d21b42110c4ed0441285e2808a16948b094469c40fd82fa03f211ac507046927a601489e88c6300b431843b380560eca2f8c30d0be11c7e0c4871e86db13d41b641c983c60722077c0ef14892a9e1708d529543008c1a14a9f85b2382a54dc17b1b3d2a662568d74951f12bc6d94765865a1d92382c1890e091de60528778951306540c98a8785f22a0e17f810f058929ee01983cb1a7d29de283843704691cd621687348393014429481c894eb120c1d24a71872e029c1f44a6f8b8e37a2536c5b304bd29ae088848e94d3091c1258b5c94cf299c1c083691755299e67e836b177d2996020835890bb21745d683611745210e42183f90806265a421c83907ee210a531c52d074d2986257841c94bf14541ad4a5d807a05d241bcd1b106e0fe44bf4a5794ae210c1fe883694af100c1ff898a948b06dc13a4a4387f225ba516c24d046e30ba512ca2d148628941b48ba69487290c516c3751459290e5128b9c946308ec1298cac945f08ec1298cb6945b0e041b58ce8944b0dcc1b08bb08ecf1d9c0244a1d9b7a08a250cc4cd014a05d250ac72f0e3527662ad84f0846b00c411a49c980c2075a48bc6490ca218b2485c66f0bd11dd60c2832a8e6b00b412983908e5b2c1c42f8a88843315cc10c472984a608fc51a46bb8a120d22359c57d0b451a0e01686ba8c63091c0ce4419899613246a7841909be002c1a5403986d200e21cfc7ff149500e601c84cb099a1ca212ec2f30c6100e648b802309f6132c26686b304ba2724216842b084e1a0c01c8d8f14c2142471083588073)))) (q (q (ReplayFast.packedGroup 6 0x14344c98611097e124c1aa8593080624ec3ec8745822a045c0ac83370e8a006a4c9c55912ab230c069888a9277209c0698824882b055c1cc8715067611ac222841507ce35bc2ac8857107b1e242018816901b122c70e848d87ce0fa43288ddc8917122c24686511bc1202e6ca86a08e2b131c0c685890e2a266c2c989368ef3174c69e476f82321dba38ac4c70732162449d87148b13130c4cf84c71322055c1cc84350b120f9c19b8809082d16262ac86510cae055c1cc84351012202c4d0885707fa100c20a8981107632c42498589014a0d540ac81171b421d160428d668c0f105442b4435898a267220bc3e7129211141a98165077e124a1f8ccb107cd0efe303860b09e10ee62ac894887330fc41cc801d031a2c8c1df8ae1077210d44c043bf803a055c20b8399003a2c8c1f8818d077e10e44c044179a2a28aa1f8c41707260e6400e818d098e0fc44c8452b814a0fb220bc399003a0634261899f07e310e45914399898613141cc83f11352131c26284168853131c262898713260ff41ff89ad0ef220fa1f8c3f102ae0d142144521885a2b42214c01d06c32bcc1b08ae087e30e64262898707320ce426384c507e2121c214899307be14ac290871f87fa26b2290c4c5101a055c26084690d4e1482295c01d139510a6271839b06ad0fc61cc84c3098a0ff41ff89ab041620f21ccc01d02ae0e641f884290a560e940048ca315c114ae214801d0a551c7632b83df08a910a6214844506c20dd44f5442987e200740c684291d050fc60c6801d07e2120c214818d003a0fc438e83bb13011c7624184c7072610a44c843f1803a0fc4295c3c915c112d61e08a1a894f10b458743f1803a055c29543998a6214b42538399073612d41dd815709820d141f889c50d411c5645b80d3110114ae1a28ae0896b131c4bf44a78a5612d4253452b898e130c1ca8994885310a458744b58986262429f88fc894f14b426384c3136626542b68671072a12d21a6c4c3098a26a200ec715094e063427b8157069a0d141a583c9003a14ac1c089f113a6079c742452b8702273a253c1570e2a14ac38a84a7070227fa253c381031a10e40c684f70ad6185c25381571cee1cc43a484cf13e2274c68a81e7139d1c561b98a148a570ea41de83c1194600cc51344178726264a205c4c70986016c295830682af0634285815708162c641bf8a048817055c26f840b082e2c3c08f8346882f0d1c0058a05125a0dac2228af28817055c52a83a908160f2c1e48a2b16461c7c3628733082d102e1d48b0107121c5c38a86c70e62102c5918417887239da205c3cf0e3e28aa0abc36907020df420b8157023e0d1c1d489f107121c5438e840a82af15ac27989d302ae0ea44f88389094e347c30b874513fe285c1e789ce894f149c1c489550a89055e26d8156882f0df41c0836909b6129c20b8157868e001c4f589f902ae27ca20bc4db09be27ac7448393082d3a261ab89f9088a27ca20bc9f9082e27ca253c381023e129c1a383c913fd129e1de84a69d0f19d42b64e858ba61c7a205c42d0815018e031808c882f111420b438b898e130c1c54e838986267a73bc4c31ced102e26184c50ae2102a740ce8106ea0dcc5024e8195c228561c089e4894f130c2628571084a129c50a840a894f130c30b8425094d39ee008892c9cef185c2534b2b89ea18c2505c05d00c625221c4c4c709860e221c5c05307150e262938388831b282c1c08b2a80b31d0c02c818d020a19f2738c527071d39be1fd89369cdb356c73389489cd716742cf88569ccb0c3c2de865e84c701ac1314e638086398a730c5bb0bd534660068017011933f668c81bc991b3234647836f16c931367308c4d19f9398e28e835a9cc32d6c5a7836516a1114e2e184529bdb0acc6f64cad9b7a08922c6c58d195915fe2c1857f0cbd37e62bc85770cbd04a60bc82ed00de04a26d9c60505892ace0c082e306352ac65598ab102e91a9e2dc85b709e103f60c082810d4e03f2693c4d90bd506b60d68d270719110e07184610885347610680ab0ac634726c5c0170749242e2ce890a9a9b0b943564261878a098269fc3571b3a34a628c865e9a4306440ff4d1d87d621ac0ff492983020c6a490c02d033a34a406c48e18af6105a11cc2391242234c16488e092430b6c16589208473239411c89288027139c00946e58bee052212fc1e11891051e0a381450dc9053637f86fb0dce1bb40a6825e82930b2c0e1866d0aa234740e58149029e37e268ec6d70daa1bbc37d82a9028a353201cc039006d327e0c480351ca5300619b8c009637327c6d947358a0a1cd2522c4fd148907ee29781fa850b0a1458d49e98a0227a249dc60312752e762e38b9c8dbf0bcc6c54405805210121a8c3371a410cbe1978350831f063c36f4c018a2a13c25f5c3bb07820ebc6004be783ce30625e9c3cd1a7d2f361f9880491e323c40f381e3183923c65f381df17a91cbe39781e903c207945e6472f8e5e2f4c0ef8be48e5f079c5f543f19a3a0fc2384c72f0e1107ee28b81fa88bf30fc0ef8c7c88b3116422f846511e1397e64781df18a5215642a845f11e12fae0f181e918352cc672f8b3097b32fac61081e317b1397e0f181e7168d39761bd83671a01396e02d8e5c9ca30f3c3164e4f8c5e38e43194e498ca219241a6862c9c8f10ac3414ba19742) (ReplayFast.packedGroup 6 0x19c44bb818d136507b60b6833b0ec61c0c261814b069a07b44bb434d8186130c33c89b30a7a23f219dc01d0b16190431d85d706fa17520f6ce11127d063600e858b0c82052c31d856b03d905b6061834d022a192400e84c31022203c4da85e10cea26cc4c983fd0806262442080a5094e06344a44115822a00742bd84df0186192432384c3098a26a40ab845102d622244a4816d0986267c23289f882db130c0238593108234541d641578186055c00e411582da030c3228649003a15ec19c8393022a1624406416d81861914324801d0af60ce41c98115091e058c32384c5130e055c22841158186007431286450c9215ec19c8393022a05b433a85a486730f9c290894882db13144d6844b13610456061801d0af619243228647022a14844a4839302ae00742c4859282af17842394115882a0fb2061c01d022a10d40ab85790af605b42148e830a4225242ac80c3134105b608a84c3133e0e4c1ce801d02ae15ec27784ed06a610d408a898102da19742ac83e30e3a26840ad80f10802220c41d80b91ac205c645c80d1127105b62bb857d098237e40b68d51061e0f7473489bd137e257c4a6829f04b2270c52489c082af10d408a848b02e2055c404833910ae105c1cd839309e2104c2534339822a0d4c245877713420ce41c983fd13010ce600e8509092a162c31f8151029620fc4c084af095a0f4c45c89a500da102c17688f282af264c21a848b02e20454260880902ad05c619d8339066e0fc20abc8570e2a055c1df84f1073625240b884230cbd122e08a8e8286a70454261899f086a0074249848b091a0cec2bd8353088a14346f189490c16104c2b783d08a1b00742ad856f0b25124e1c9849307c6104a249c393073610d408a801d094e124c32786510af2143400684e11002328c389450d8672007427885090e262602249c4c1003a10d424984a707260e6c19c81150a1a13c4284880d1301143608a8808892715ec247816302ce1c746fc4435822a10d2243c2950ee912162bc857b14d5112e29d898686c312541c984af07a622fc036840b058e0b644b081190ede106c1b0440b8d62361a1c5c0d712790d8630782c0822b04542628887022a131406a893c822b045420541ed83da29642ea411586c204541c584128847193c2258520882702942b68a5687170d8408a8165153205c4260801d1bf20e2c23185a108e61424303438b86c20e4c1f38353066e04540b28a9902e2130400e8df902d605742dd8d510cbe182c2b7838b08a212141e8438b86a60cdc2b78393088a179424584af07160bf471e438b858e0cac58d4361822a05ac00e86570abe156c1f28455067615ec2b78360822b1c6c205838b003a104c2228447022a25241c9858908462b842b6856b1315108e2608373161e272c211865f090e2c8a08ac38b08e6102c328838b0e36104c22283df0926045408b81590ede122c28685630ab2156c1aa8337094e007440c84ad0f2e24ec2b780c3112e222a3cbc79701a61ea249dc337003600742f2893b07a525464a889789277021417e832b041920664008e6b097d104e00e83e907da0e4c209480d877a206238dc3a908160e2c00e85890e8a1c6c2ed880d0e2713041de87130cbe121c40cc3bb15b9203600e83a908271624209471b88e60e2a389c3bb1389162628483448adf14241a5800d09e1129e2af835307d9104e1ef836186c20dcc1b48ac68817130c1c4c88901aa24fa061c01d0af615f42b783fd0ad6130c2628b01153a2c3c06184130e361c4c1c4438b803a130c2628589101a156c2ac8563103215bc2be857b094e0f7c4d9888907fa119457e8b0b152a030c209871b0e26102c1c58a811212288a40cc6570ab6007462d85930a120d2c0068c00901b0074260894907da05b41a98593067214241a58345001a06322c4c58912920e4c4c98345101a0cfc49d416d9bf215ec0b6480d87da0d4c4a4839b07260ce400e84c110322004278880d02db15dc0b6845090330ce42bd880109e116264c9801d0b1215ec32b8d1b0ab6157c40c84f093270074284859292772b5c1be8ae0907f007428487448b13195c2c484a6903300341a58592901b0efc32f89490b7e0e6c2784745875e0eec566471589ca139c1a9815688a7045400d415790ae0f9c1f6839b02d6114c278401d82ae007458c837f003a28122c9c5930c0f2b5c1ba89f88b270dfc1b889e48b1319441ef8e0f08a114860b283e10925129e227844d02d6195c1f643999b1613c20c6c39509e1055e26384c3098a0e640ab89a9132a063422283e71ade15644208403136506362c4801d094e0632214c3e707d2195c20ac16b08a9055e38a839902ae131420a85210676164c21489b11032181a214c7150732105429085930ab20cec0ab8745091a12b42148e410c0d1d1670e85208b2713144a483e702ca0294222883f13620ffc54c89868a43105438a839902ae164c1f883370a42252420b81651032180c249452187321944249850d0e2a10542c983f106aa122c29083fd08062034256884710321d12406c589116a035c499452187321c542ac8415091616240ab818d137612b41a28ccf0a41164e24584c51362180c2568493130e05941fe89490ab226b220ac46b073210540c681570b121c542c983f1066e20343ec8416901b162438a818d0732203420a83f10ca2)) (q (ReplayFast.packedGroup 6 0x193c317454784a60722290c18505ea339a288c55907cd0fbe05583ee8a1b08140ea44f99b923552276c84d0ee6032469144c79b5e04ea127c4c7049e0722263c23704a230d2233c46710cd1316337846b0bdd12d66c7863c895319bc2f744938cae19242f7448f8a0213fc27a8c52891b16742cf84f08917317c2e68c60852b19dc14a448781da1142242c6730a8d11f61dd83af19d9114e2dd84508897191c13b407580a601d221ac237186510a6052809f0745103e61f85cb18810ece3b98710823f0d1c08f8344876302941dc438f8b8e22aa1a0c60d05890cbe16982111bd6381c6f3432d8a3a06fc38881bc860301ac29a81d4853f14242d44219890610720e4c23b049a32a20d4c6cd1b05069637c871082bf07440538e6c80af137427485a880ab057c58a8a4d00ae2aec02a8a211c5e29fc0ef8501034a0c3418582f90c2200b40cd86c10e8e0ef42a6415f80aa288402b8abb026e057a02aca4d00aa00a40f381a914fe01440e486c50d320f0403c41c993d229320d4ca4d03ce00a428081a500aa015c55d830d06220c2c7338afb05f2014c1db86111b85015602b8abb061a0c2c02a41a5861a0c44294852714fe399c57d415f86160c3402b82f71575015e02b825502be059c16381a5039206a40918127144238e458a41c9827a38e409c41a983520c3418588a3114a0b2c34041a9834a08dc2fa8a92834b0c341878311163a0944526802d0a0a06a40ce86bd0d861b1c3a68619148a24943ef891d121a2c247198a93017a15cc14f81a483530b1c49741a5834a29fa06ec57b0b51015e186830f00ae2c7406e8e291525037606e806d067a06ba06eca2100560f1406e8a7f09fe06a408e8e2702462aea0d4c1e3061a0c2c71186d10d362aec3a5818d0c220be206ec0dd005638bc51040dd81ba2aec188830d1cce2bec05e8e2f07620cb41ee818b144207a4029812300f21a4433e803513ed0376188830d1cce2bec1d88057163a13fc19e832d07ba062c1878e2f144200ac02980bd01ba283431583d7162a049421b889f115a0ecc0d18d2c81bb015c58e830d1c5e057c0b3830b027618ac17c4057887613fc196830d061e0c4402b8a7f1cce2bec29383b11c5e2884015876500a61c1c387870b1a3e1a943a6838f071a037411f825115262aec11284e91175037638c852707ba062c4e38301034e2a4c7198b090ae202fc2078e4508fa0cbc39c859701ba16c422186130a221cfa0d3c6dd031615cc05e87390cfa06a410c40578776015c549857309fe069c1a0802513ed069e29484ff065a0f740c587070e72143c58b40578a5213fc19e832d07ba062c7198057161200ac0288765017e15c4383867d0e861ce40d381c88847084464e4417899636fa20acdbd0455104e2b880bf1c5910460c1813c8817149c1d7854c87e3222c43e83f311010fb6333810309421ab21f1c72914b504161698104873b19dc243439b83a201946ba4295852a16f42f7434d8a020d321c5ce171a7221fa1b0c1e917a10d4e1a988ed059e237a1a9c2e30596256a1a6c02903ce1de219fc53f0a86269a199c1931a4109fe18780eb178616f41394255947a09fc12a81af159600a419f8a8d1ce6094c199433f87ba0c3c11d833f1196062c109821103461ecc729433f861e0c4446382111191095612a81ae86670c3c1868e31159e0ccc51e83dd00ae00a456580bf193e278a13fc1af04aa28f418688cd04762b1212ac1e7147907b6013812300f1077628089d713d10636294854c82af37047114153816207720a6c037070228020a5c5050eae39120a3c0bf085a15c4208411789f2066a082c27f042216cc2fb86630b1e045c370875b0ed2095457685d50c3a10bc27a81470de22a7c15382a5020a077c016819b0d8a1a8c23380da828f163c2fb8663042209fc08b87690c3a16cc3ad85d515da10bc0a681470eb21b9c1428a6d02a60c142b489710412222a0a3c27f0422051a08bc6e30dda376a08ac7270e45030e08b8452803b030c2638157003a164c00e84c70186130c4ca814b095e25fc4c88115100e201426083fd132e0cfc4e2818d09d2182c405418d818612d456d8744803b030c26384c3132a052c25785890039052e00e80c3098e130c4ca8805100e04540a5848502220d2c43888431b2a05560f6856c8297030c263818d07b2007406184c7022a18fc0a8814b02aa01b41a6808711de20e41e8835303be07941b0895d10d60aa453986f50d3a0dd40594361898e130c4ca848513220d8417985a886c32afc21b8ab886a70ea408e84c314a228fc21b802f09521c2439b434d898e030c0c6c80d12fd05b63228dcc82af22dc44080d31321045600e85091d01030e0ab899302ae030c323818d1a3605b408a86490e2a0d341a98e4109e20e6c4a480a514ad0d4e061811503da00721a6c0c302da045400e8de50c4a16a20c6c16d01861914262818d151e22fc1c5899c831b06342628115018600744c3871f03db19d433885a0831b1314061801d0a1218ec0a581510c7e05b40f68987101a18940c689b083db19142c58de507262a3c24a862507a622fc4d8806d06c226b433c8d4d12e906362a188fa82db063413c84c3098a26a40b681ed129e1c4419dc5871a5505b6721816c83db130c061816d031a0a0c4bb8673069a26da0c6c16d0186130c0f689b70ce6) (q (ReplayFast.packedGroup 6 0x1f5a082c1091be1040e00b805900de1484199878b0aa20a6408186690f19040e0608059002e19cc6ac87870bfa130c2908099053209bc3c68783060a1e0207fc4b31b9d03060ca8193002e31443f64099832a064c00b8c510f86026416587ec81331fe4103809881672f34400409b814a252204cc09901360b2416587b08137026c3fc4099813208240ca8193002e31443f587b705b61f5204dc209013306540c9801718a21fb400b805900de14843398d5901320b4404ac333061213bc27084eb09ce0a64149877f0f8e1f043e587930f6a02542a884c30c7d026602c801700de19cc6ac852106660c243c087db0fae02542a884c3021217f414c829312861e5431e87d280b31f0c02c81950326005c628833303861fb202cc0590f8501be19981eb041901660ca8193002e31443f68059040e1ea416a80590666082c3fc877d102e2a9c2a881490df617ec2fc86d50396026c04c81931836065463a819118ce061c6448b630a1e13ec01186b90e761a2436582131bdd01660c9817c802f005c0c9800d00b201bc0bc820b038e016429e881680df04143fc833300b201bc0e181930392040c3978087038e03fc30a853900da065463a85f702a2068c38086fb0d3a1b54376809d1b4e0aa40a781450182041c0c98c1b030e203c3be8789100a02cc1c98023006a0c1c640410380b2064c39781031a3101be03787ec81ff01bc3f680ff0392016419981930386321c0c981c9066601640e18c1b032a31d408e81c709de00643978541017a08ec0818d19079e298463f8e471905040e0c98059038e150c397853d010e0406105880281ff01bc0e38059020a0ccc00b8193001a03fc3d387a50bee05243d5863b0e5d03fe03781c9038e016408283330326096c3f581c30202382464386f50de61abc36d81290a7a1e143fd810301fd096e03781c700b20ccc54d86fb0dda38243f6410380b2064c00683b117a61cba07fc09d0fe901be0ca8193057a043c0bd81c700de03fc3d4406f832a064c15e810f04e201b412d806f02f60724105810284b701640ca8193057a043c0bec017001a05e6045872e81ff1284407406f832a064c15e80ff021e05f40bd81c9038e016408283330612005c0c8800d0fee1f843d384c309420a143c2808b02f201bc2e58bdf04b62fc2142c105038e0164105853d0ff509c602c81930e5d07260e38059020a06540c982e305da19042bd87a6838f0164082819503261ff40e382cb05c21fcc2bd87ae838f016419984ef032a13840c987dd038e1fcc0e18c751836084411e87e9191608b42d141c7832a064c15e810f0d550716105881c834724a43c4405980b21e7c3d880d70f79016608287cd03921ee433382850f6e09c413c83170df61bb43d885f70cce1dec0ca819100b21ed41c7822d0f7e1f243c88461038901661998195030e06440c9821118ea30a46358ca7054e2dc40e381a31542008c02c86bc84e30a143db81050f9a07243dc819503221ec413882a10b161ed2150c27b08450a160ca81930af507263dc81950326072417282bd021e1e7a138c4ef032a138469a422d832a064414b858a83930fb43dc417d832a06440c982bf057a193c62b4151866606440c981c305ae319a082c20704de09c408282090fce14f43da41058fb20414277819509c2005c0c9800d045a168c33b87750656056415e808b0d0a1cbc6dd827d0f210416138833306120a6435685510cca04143c089430f2a02542d9817d0392163c3ea85f70b42054432187410db61ba46bb82a1050916861998551012a05f42c787d51bbe1ec22c7c333061206540c9817b057e0af42f987d6839309c40e487a305da1ec20e4c19503260722082c29909c213bc2d18195049e04120e4c5a10d090416138829909c213bc2d186ad032a064c0e485a10b1e041429e87b68b1f0ccc0ca81930fe2084463a81c30f9107260e4858f0f5a03443cd46ad8d5a08243ed46ad832a064c1048799103604143f785a101a21eaa138c78f04de1fa410486ad103909be0ca8191052609c4137864702b60caa356c79d02fa1ab440f8333012a1b343f986b10f991b3633483330aa20c240ca819302f60afc15e88150be717cc07f84c315d51ac63ce86ad103e0ccc0e18d770db21b9c14282110fb91ab614c86770eea1aae3ce87dd01a21eba342c6850f621f5416b87dc8d0b1a1416982e90f6d1a163e682d10fe50cce3e88205102e080c19946818cce2aca336c6710ad90cce3c487d10666198e1fd880487db0b3c3db410382061eac40e83ed1025040e33686630f5e205408186ac8cc714f43cf83ed0f8119063dc87fd05ae1faa199c0ab0ac60cca31fc5fd021218f60be866915d5045608a876a8c77082c04541c9832a0724625417b823205ea31bc21d0589187619a873d0106042a309c5631b21183616082bd0c0f14cc48445f5821e168416185850c8a089c14987748bdf176c2f0865e8947195c32485e88937126c25189b682f706540c9860f058905e60bd81790f0916d639e813881d316d407445d786f632422eac5bd04e9172e04a86ab025116c61778774880f16cc14185d681d3101c07445a185de15ea2cbcc7319cd0cde2108cee866b0cd419b8a248b2705a432f458b8b7a09c22bdc10f057915de05f8920860f001438b83068adf141c31b456980461404342455b8bd6) (ReplayFast.packedGroup 6 0x5c32f4169802e05d203dc0170afe01ea0b0c3eb1ba9053600b832d06b5046600b886b060214d4035819300660f2c6ab8a7b120a152c2148e0d0232060c1a88e00806f34f40148e1e802f00dc00b8a0701c715ac4a040398096075200bc4090072005c32584cb0cb217a422e4039802e2c7c1298a4e802f058401c8017029a292401b816901c60ddc1bd89fa82d3058400b814d0c5600e452481810a1216a42be8a9702d227720b0c16113c209344ea416182d205bc0b08039099609343dd8abc82df058401c84cb0f76293a0b4c383006d05860b08a5b049a2b0a0b0c25104a628ea073c01503ad00e601c86590c9617ac0b884cb02e605bc0b0816908ba11b4558403982e206045458017029a05bc2658659099a15f401b8039034209d4113801101ce18ac48384db0a120d7c55483651555060611b8171047e06045528ac313c200dc4538383157906060c08171047628da0c0c23b041e005c0a68037066a29241d8838313a905c601c82790cb205bc0d0827504f2039c00b814d02e218ac3ff84c90972047409b82470462283c5258a35004e15f42d482250a120aac5208a330856078c1304171848e092c52d410983be0632073c0e7048e093455240e7946e090c51d40df8a0e091c06f40e584fa251a071cad90706279a06fc913185901be0ec85071b5630b200bc06f002e036e0b88882812f0c4c4c8406f884e01bc3ff8097086e2b4a04bc06f0a12005c3ff89f5012e21ec50f409782e605840368125016202e4413406f878e005c04b806f1349025e264849b012e126446240978992126c460406f802e22e42648820802f025c181893900de025c00b8b0704a6291a00bc097060601bc1df849502d2058409d8461023a0ea442f889510c213a46a780db002e037c05f81df14f9005e04b830314b6185c00b40df805e141c616870f0d4a037c12981df0e59036e5738ad31482185c39a409780de12540b4816102761ffc04b8427086e2be44308ad2812f036c00bc06f077e12540b481610276021c227811d07521324266883b1322267c4d284ab05e61cc44af87490bfa04241fd8097148e22544308523002e290206dc49502d2058409d844f00de11843088057112a291c0ef893914f22ba4209406f80de038c24a86530c96132449c899f08ee036c1f1847f1625038e213839f0605036e03783850ffe1012037c4c900de036c24c838881b701bc1df849502d2058409d8087089e036c071894501aa223a071c2f51256035443a40db858e132426680db03020fe44ca899b126e0bcc123823b12ba13e418a40db90660354412406f8992267c03783bf092a05a40b0813b010e113c23c847b012f0b1c41d8939134a091c11d82f305ea257c4b882a70302372418a406f805a062419883bf092a05a40b0813b010e02240408461089e047426584c10992133441d89391322267c4ce824708ee0e1c23d806f12e2025c07180e701ca195406d406f89962674264899f05de257c197894d052601bc6a78aae860710e421384371626106457340978606025c34081810d191186479857509320efc24a865b02c205a4266813b010e20c4477890307f619b447f444f892a05840b4813c88470a044a5441384762a42202ca4708ee292a1c5c38b12d621cc145892687c7132c26487a111c20f8a1f6c20b106d0efe1de83be878f12544ef43bf926621f406a898087632a5c11d8a4e866b1ca4551823b14b50c6e1a38345000e136c1ad431387f62682165c1310a9d0b0612580f7082503b616580ed089d0a9608c860f0eda0b04180875f0edd027641e809d0cf219143388102813b1ddc04e4211871e0a6a0e1c31f0419027604e8335102e08243fc409d866a205c40283b1001a1e243ec831305e60ccc0c082c709de138427584e70f8a1fb40e1831b013a18e433586d712221bbc11682a504221f92189c31302da040a1d8c7d90f52035c404431b801a0b1c19981c30aa60c6a1ccc20905fd0cd63318788860f12bc0888306865b010452e410b821604ea183c1831a490c16625823f18510b46054801a8597113453785bf044d0aa6301862e834b06947318b9c8543195c32485ea833309040cc41158a2a34a2074c11501d10a1619a848c84e30cd41cc426f866a0efa061c3350185096e19a8d6082170cd4085424f866a1a9a110c3351b51084e19a8e6a83930cd45a441c7866a215a0d1c3350ab9063e19a8d94830f0cd46b64143866a050a0bec3350bfd05e619a85aa82a30cd4436401b866a006a0a7c33509e105264288942828b1dc430b86970d361d343a5859909ae0f1a09fc5d916b504a605e8573031d006600c83d28227059c2c94107858e093a082c043065901be277806e82072a2400640ff822618da060c5b7121502660308dec812b13ec20240719c7e14aa037c5c10441016628b8cfe80330f6425783a6802f13fc2a2400d866603043e181c3001a02640c9820b0f12005c4008d1900e22f9200bc017001a19c407f8058801b01bc02c8e41010e0164006813f19aa01ba006c0590182026400b833309de00642708193001a12cc2588ca3083a20243e181c3190610ac63f406f8182026402c8017066606540c9806f0ce614846ac810304de02543f389990fb5040e0818059002e01bc3398d590a42030404c8333032a064c1378095038631d408287e30422))))) (q (q (q (ReplayFast.packedGroup 6 0x2f410b46e18dc22f141b98ba28dc30e041ba8cf28da31b840f281df190907fe1c08b56815702ac0ff45f797ba078c612459b83c2079460c45958a7a224a122c325064617047258d5b048a05bc136855286c31b442fb836089a3166c26885948dd314842d246e780c21b8e0f98d7c8dc330840f08c448db3185c5c344c3898630da36bc0c504511b5633b87748da32fd40f38c368d9b100441942cf92460b3c4a24337885e10c419b44b5896a303a209c6a501a2104a169c95705a625f2365c3bb077a0f0460246b99376211c1fd899a87e70fcc49b42b385660be2358c0d701aa212a182c265055a05a2083c10706090b8617088f911ca0b9444d46678d1a312209ac1630ccd04be09a812f02d11abe1fe89508d1304c409581688b5708a46a28312818b031434442eb8b5610e417546ad987e08ec650445b88b6268210cca7509d20862355cdad0afa193606480c50c9a0892353c89711091a5e33785ea87470e8c34b4285850a12e2298c8e308120a1c35242a78b523514153452d8a5a14c21d3c3a714c6083a352cdcb1115051621c81448d43250473788328c170a3469c457f8b3e05c221dc5330a5e15721d1c43b086e344a187c30f0afd0e866c883a30742182c2ae44b18962050222dc88b08b626b22f4c64f0c8a17a234ece6707a5104e20988c28d2f33ec21c8cf68d1b093411d8ca68cd7316411d8cae8ccf056c09c43678046395a08cce6902310b0621682c08027004c1b341098a020422203c66b080d16162c286668beb00cc592448389060f2426e83a5002a137c20e4173834205ca04ac2530129175e17785f483bb079c0ee4281841602742eb427b84f60a0416f82e5115109ce1398d3302f10bae213843719e10a0649582eb116509ee462897d05ba2512110cd3304410396072828110ce09ec437428185020a1c48c4423884621f2344c0c902d11a165168c4504763292340c635055212da228c15108a1175e0c785d6806f0edc01b45ab99f216ac6cb46798b7612a2334c85912020a344734417882e05ba333c2af0449199603e80830035198e1d78b9e873f0bfc1cf82f88cbf23cc23288588be718142f946338ca218ca05cc183010e02e232ecb950702337232dc66b062d14e601983cf0a7105ce1ee81728cb304ac23f45c58066171230ec00d0c3a04f216ac2d51149076e71e84cd03b6302232ac30f02f2006c0b480c904ed194e043813b8e7a04ea326c30d02d1097e12f81e504be077c644464b8ce215b43288e4e8c87193432e856c8c83133431fc1df181118e631c838106ea32fa31ec63d0702097a31ec1df03ca2ec231dcc7703be30da21ec647087918e65be8373171118de1d78c0a8c2b077c0f38bec8c1f183c5a381e11699183e0ef81e516c5097e12f8c228c07136c6d1460187022d422ffc36906d62d6a160c021058117f65a881df16cd17ee59981e7169517de0f281e717e912d60f38c5e85772f6c0f18c2284fb17dc18684b5057609f41af85511cc112d600b84b502d117e65ab81e7167d0d4e1a981e317cd0d4e5e881df17c50b5e1a9895305ae25b22fbc1d303a2138c6af45f38ce218ba2f8c16b129117be155822509d227222ebc537029d126e702849b133d154e2a9832e8a37146c2f585bd0379096e03e825a8b8314cc2e045cb8c1e2c122e2c3030121170e38887548b830acc0e94397872e25221d9c3b31a5504ee0c1813a8b7f193c15782768b6f05cc13042fb8c460bea2bfc57f02dd16ce620823f184d16b6155871081db1d7c07645ab887633e2072c92b01ca21d220bc4170b86053a1e3c3c7185e31822d0cd2708e5164e14282a085f718a40b742b1856204ac17d458f822a0d6a2bfc5c50b82053a2bdcb6b03be2d6a061c0c3092115d6274822a8a6314c40b74573850a39222aec5dd0bc605ba2a9c2b102d115462ef85e702dd153e03280ac86cf05445324365991a0d942eb8b6686cb0d941b38b6a8a97153c2a58b988a9f152c1b58cd28a970da41c08b8e8a8f303c6b18c028a83018430681d08117017c045453980be343a28bc1a107ba05a40bc82608a0f19bc31744f982ca37f2278c64f0c8a17aa266c4cd169e0e0462944cd86e6132e1ba8b5a899304cc096816885c3132417182e1117913264b982ed1161130e1298cbc898306f4130810f1ac912d62248358895f092c625448d82e606f223fc0b7016a05a206ec50901b905f60be862c88c31184418446788ce250a23dc2470496318223cc0c501e911861fc88ee889f1414509442b8ba627a203ac0290b5a00a403a442983ce149c0ee441984a6337a20ac187044d0fde1fb89ba88270fdc45b4409926e0fdc4a043bf877e077c0f38be8874f14c41d344058c36133a1f1c99b07f2211a01bc053006d0f1e129823b19650efe5eb81e3183d0ec654182be873f060c0c043058a8e0c121cdc50718590e260f78300807f00fc01d8168870f0fcc477432d8ab225241f58cc881f7061408782ef027103e619680f901f62d2a196ce3b16ad005e00b832c822b005c08a435f802e17ba1a8c01719590cd600b84b4865f005c1cd4315802e105213fc01704fd0c4e00b8a1c8607005c6c742a7802e37e213ec0171a7d098600b8cfc841f005c73241d9802e17c20c4c0170d41061e00b8dbc8303005c6ff4175802e18020b9c0171b1905c600b818682df) (ReplayFast.packedGroup 6 0x26c3a280b30202150c0e24045808a01fc0428207052e19bc10180b5016e03046a9809103261c8c1668e3c8327181c28340c18cde1a02042c07f008a081c0df8203016e02140548091879e18d2042c085053609941818091006602a62398442810b0a6c083838f0422052432e82cd0a82181c0b1844b0c5d01fe0228193040e0a5c33782f7040602d405b80a9032a0ab4062864d08fe105406081c900fe02140a8846a8393030426f84e9032a359423c823f08922892054c2f70c0a19bc0e480a91ca2110a0e4c2f70c0a19bc2a889d903923944392864111b1072617b86050aa227642e5866f096e18b20c9c045040e06fc05a80b705ee0a6c182829b05ee181410880a90326364c1e78442832709dc18c8193039102a617b80a90066110a054cae3015108be0308dd4815302440308db2808b081c346827d032a02a40df8203016a02dc062822f00fe021400d82a5052e17a4251875f0c9a088c27284e90b02242422882c302c601142218a7b01360d5a152c68d015209ec152846308310a96233865c845f09f434680a9016e02d4101827b041608bc14b84a30c9a088c27482a51aae12ec24e809b0e5a0fca117c29b088609942e240a984fa0654105876300fe021411782970bce06fc10180b5016e0314378801b015211aa117c763010a01fc346827d053608bc132826708fe02d405b80670caa18f4105846f0152104a31ec63d11b11d8e10589ae84fb081c346827d04f61cc213ec27d05260a5c3adc1bf042109f6346827d040e09ec71e473b8416236449a894084fb1a340838a7b1b5e01fc1038203016a02dc14d85e711b21cec31e81610dc609f23acc0870b6918f631e860e8b6b060c2da47498e9223aa0ffcccd03ce07fa287cb3107020aea094c50f02511d5e28a8dd8851f1d5c1c0828e8eaf34041b58bca8e930ff447f474584160e1a38ec04101e91b964c288e912ce260c48786e512b10cfe19f8b0c865f0aec1c18b30826b04d4197813503011046132806702d10eae129871c8467104411983aa8d4f255410586a68c5317b425485a8891304541ae43218a021cd2089c629064101a60348489022516462c6859111b51d0e484854109d21932166c27b020e0b323a0cc7b03be30f2166cc5105991cfe63181df19311cee512854b0bea18d413d45af83d22d32244c48907490ad659888f106f60aea033c067056a16bc36b46f1818a1bc232acd470ca91ce639c8b7706e62dca39cc38106ea32aa378c6f11a8a10521b1c3bf17b20d8c478468d840e0bfa333c20b0e7110d634684350ccd1ce66b38e0a86df0aec598836f077d1cde3aa81c08aeb0aac2ba88ba8e6b13d427e8c6487e724cc1f98940828b13f40a2461583d22f6a15dc61505751c9e1d78e5a870f23ac1c388fe806f335c624803717f919ee180872e8ae7077c5f7454f83be31fa076ca6f01d906ae01a81aa882b19ec20a40ad80ba02b224fc1730379127624f88b5118a127446044c383f2153a24dc49b0985109e05f84270d05141649c8945093224fa1b3c50506cd00de0f38036890b0bc424241fd8a5e07f20e2c1c501390406080809c847f13942b941a7847e069a260c30d098118760c1861c8a2f064428b4129847e04a2261c727117112be48188fd0942227204bc09710750b9e47f883107f623ba16ec1bf0156083216ac2d505ce0b7447342d5913a0b6c45940e781ce05ba064c227044a032448d41b183620832166c2cd123e0b5446741fd83fa3322074c8cd11aa234446988d701d2232a252c4a5048e090c25744a5898609341288c4084470314111441988320934683449f894a127a398c65d06fa0dfc5cc472d988e094c671441988323112394c94907d2157c1ae4725945e0e0436946e19282100c419467b861a088a1cbc01b014e0e5a190c3210cf50b46168837306ea2f2a24fc98f093e26da01ec03d0159160e41d88470932210220dc44508350af615e82ea84230844236449782ca057409c4443882e1b8215cc26504ce0ae4089816885a32ea41c08cfa814f029c1684315818a0c5202ac25500aa0de41bb8a02882f0dfc1b8837d174d0b7e1b983751771045e2878116857305a415c86d685a7048c60840e9892e03a2164c72508850afe15f82d305be0b244b242cf8c8e105a15fc2cf12550af63b68587057e0af42c18baa8e4f231424c88c086a318141a84723818a105220bc64f0cae105a38fc25118c9193632682268d9b24cc36689408e3b2bdc72e8ceb06de33ea073c533056e039c18a45998a86166238dc20512111c561ff8830832f133c6a1819689ef27b436040cb8016032a160c5cd09ee0b022a3c5470e2a2d0c1bb8b368e2b0de41c18c068e271c3c4ed445588d6163c22a4711802202b4062436586ca077c62641d983b2164e105809d0aaa155c2c94423825e12fa078c42312d102a607880a88e1f14a438140a98152290a31dc52903be15a22cdc63b0e1e166c43a470f85160a1c4bd470b8c0a0bda384c205060118ee4a1892b051a219a2cdc28911190b5e16b88ea890f166c31d422b845638c424347038a02275c0cf470184a62e2a37dc0430441135628084d48df314a42b446f5913223a406b88d08de7380c5fd42759cc609d2378c0c5044d1bbe29481dc8ddb0c942e0816e8a3314f44d24275973a0d5c532851904e902ae2b180aa842f)) (q (ReplayFast.packedGroup 6 0xff60288550807f014401f43fb80a211fa0a6c0510299005e0288016822b014408a435f80a20d7a19ac05106690c4e028831286070144181426180a209820c4c0510311061e028818682eb01440ba417180a205c20b7c05102dd05a6028816887f30b3402b890887ef01440de8261016e1a7a1f6c0510b56005438840c9819231421dac051044a36b4302801102de068c246431187da382a08bc4fb022d0c3608e830d10f21ac4431430d81a2034c498430b8016087413942a780a20a9a10dc29d043507f6700830103f9018e1e5806285af077c354401980a2006212ac3890381086610c81e903ce312a10ccbdd03ca2ffa05fc571085a02fc21f41038206122c61d41af96561b0c3a682470b9a10e430b84d080a3014410c850910f606ba10cc21914120e04594421985ae095410c830b1406008c73f830d076a066a186c30d0622079c0ef8a291c322a121dac25500a20d1c36087470d8a1a6402883a90a9a185c59083cf079228a46a08afe86170b5c1858381139a094c014830d062215ac0f383c1069a1c4c73389ee86170b5c10c80510bea0c2c1c089fc86170c2c016830d06220e044f782530c2e0ed470c867e861701441e5834685af294c1c089d08433190c10c425589f6395210cc0510066357470941778662014c0bb41af9aba385202ac3c9043101460d78af105ae014412a89d1078a079c2b7823500aa10dc5048a4913f90b5e1ba825480a309541b98255061a0c441858ac11cfe13fc529803103ca066c360874707ee153430881af05ae01b4028869d15090fde12a83c5035d036605e80d887eb029c1f442d385a6049c0928bfc85a70b4c6704139830a04e21e1c4dd10f504d624b813483c307840f2854e83c330740f08c42870f16bc597426387822f6c1db83a9077a30441318c0d0433120c651800900160862131c3a904c616246094263805a0ef46088501076e0ea412983c3085a11d413182bb0e0a1b1436186a30e9a34bc25e8e4485ab0e1c10582d487bb01846a542a987ba12fc25b847309b219bc17d82a887bb12fc312861f09b205ba1dbc3a908fa36bc1db43c384a613f42b8842d028e1c8438c86c70ea2166438243b7878218da0b1c16502c50ec601d84c2875b0c2c376425b8306096a09fc13f0bfe18021cfc39f19860dac5c4439f86d20e045bf421f843e053c0dc8226871b19ec1e94377977623fa1b7c3f7133506b629383af071a06b468f84031a6d0d461298cfa812f025c35c84990b0626541fd89b2868320cc1fc893686333714060817085b32ecc65e861719710b56475883107ea23ba167c3b71a76014c71241fd87ce07f41f442cd83de07020b3cb1107a5058e0b181670aa5038e0c380e2857300a40f38e1f13d10ab6167844c854b142443d42a38246227213ec5bd0d2d06365bc8381196d041628e8043020a0d7203cc9e903ba1afc2698e7880a3014436786950e8e1c3403c82d9031909c61388bcb17520ddc5e3427184e20de41bd8d1084e333ec1c18cf484cb05bc1af8dd1028508fe2318db68217027400580110ec2042a11cc60516d905f627184dd1ba205f2119c76101e907260d9820c838b08340d0c1f50381064e0d1820c82f713c4316415184ea0a8a0a4c20d02270a642904103881e17442e78c64820309ac0de40e38572193206bc1a107ba06442bf40c18c9218ca03fc437078601ba022c4b3028100de25986348033011400c8207006e01fa042c66f1aa60d44283407f8b6a01fa01bc5b505aa021200cc019008a00dc04f84b30275027e04f80a180fe213c06a88b8813f01fc06880d7110501fe43388a901a624e201bc07f008a027c103820b0e4a245401b409f8306199a01bc50f0e9100660228207003216d413d80370b6a021610580771bd21a9a01bc2070b6a09ec10180af11b21cbc18080e3006d01de03b884880ff082c03dc94107fa24ca00cc045037e081c1d6839f05fe0be40ae809f01420294042829700f6030403f873d0032138c0a681008183021406083ad073e029405082f9020235fc26d84e50696002c113872482030eb4220875f0b0a0aac1b7865f175a177c2f3845481830eb406040e38416038a060c39f014a01fa059c11f14cd021617f813b075a0e7c05280a105f2082c14d85bf022611cc231858f175901fe105840880f70eb41cf815d0ccd0116022818300f6081c10180b500fe030414d80b3020e0404042812d0c690216042847e820319bc6cc8083010e082c65184dd1aa6355c04d83f28183003405a807d010605e4264863480ff011432c807f010b110c512844908d501fe09b812b010e060c263407b808a081c0df820300fe01ec14b8183016a0214059c2230c9a043c3048743058502462a0810f1c31021608380870e7501ee00680b50416021c03e808303060a6c0bc847f099206040888e19010a01ec3b986d705d613a411c82330dc901ee0c18107071e09dc323865700f60bac49c4085810a10cc36b4085820e0e3c0a488d908e21b4203fc0b50406081c022807d0106060c1cf807f052e02440428195018a054438e8a24810b02d403e8087041602146ea8e0a812302d404180870306024404284330c9902464328908810b0be4095820b010e0d041d885cb1aae194404d8e0a80ff0be405a839f00fa020c043829b02f2139c27584e109de040c0bd82710ca2) (q (ReplayFast.packedGroup 6 0xacc2044173801e1bea0aac08901020552056c03b01590556185801a82a3193c2dd844a82972cbc0f28b34828f1404227861709ed050e695822a82731b0c26b8686826715641c98339088a144208ac02d089e1b1435186bd0e32094c0a58147094234ba079c27b1bf60afa055c26d02d1024e20886aa802315f404980f30b3e00442de82970c5100460798045012615f45778ac91c520aac008813301560452099c85307f62f62008c0f30b3e18ac310857d044e002c1a58e290c4e0044049875f1592114c22582ab15de0cdc42a813307f60d8a099c62b0c4203cc049875f0afa2b242298e290b3e089c005834b066e2154313801108960aac055836281e7024c0798e2905e2118c14d8d9e81e703cc251826704d6070208acbd910a503ce08a80f3012615f42d3850910b9045607980930afa06546ce81c70a12110a079c0930c56189c310857d032a171c6958a6f094603343b9811502fa10746b883df01e6082c101856481e7171c251809314de34ac3b9862b0afa033420e8d7107be18843138413001e36442d3850901560f62049c4730afa04cc313862b0286065409c862108d6171c25181a3038e03cc10585e50baa05440d28173019a10740498d708287167c23941338272050c0aa862b02160bdc09980ab0d960f640c782090d9a37d4145887c831f080431386210afa06542cf820f0412071c19183ec82ab18ac08581430afa08a400a81330156189c310819502aa075c26e852f04c9055617b83d90d960c7c1a986f4828704cc31580ab02160f6436582ab056a1bd209cce2905e2386c09c82ab02860d4c1798852828738a41788e1b0c4e15f40ca82490b3e176c1da81c0827315f45648aef07f602aa099c0ab0c5615f40ca8509027208a411284ed001600542d3887702660f5209cc5090afa065409c818f0a12055209cc57d0272087400582f1055614240558621032a064c25185a710ee050c2ee8537072a0b9c0728352832715f41788509032a064a09cc57d0a12189c0ca84890afa0bc42848195032618ac2be82270a12189c3108195041e05f418740ab821604e406582f10afa089c0d081b1055608340558842834315f4085869f0c4e18840ca843d0946063c2ac85090293104c51241398afa042c06582288267189c310820f04260e9a096c1f103a1042e022810b0a1202a2086c4cd049a38f2085c0451be503d605a825a808b16742cf80450c5603d408581bb027204cc09d8149030604b4086855f07420c1c531413b841602740c74133808a0bcc08580e90c4216742cf81330aae0a02099c59f0b3a042c0dd8045029203d409941398b3e16740858657027218a2096cdd70125042e0858045094610f407a862b02761b82085c0f50272011431084090cde128c21e820f0b760bd4085845908b603942b586f282170bcc71482f516a615ac4a886f681eb011433786210b3e167409681bb09161024101820f094616ec0f58333049e04ac098862b03820b340d0803f0a6e10cc07a810b072a210a096c045025604c4310866f025a1024107840f038104b602282f50b3a167c0e4809d0259072609c8083010e167c65184428273011431082f30b3a167c33785e50bb60d7c2c981bb029204e40c1808300fa02d4095843f038209cc20741bb83d60ccc0d141398bca0114310835f0b260524099c62b027503a60f98d5a808b16742cf866f001a0114302896301d217942ed826503b2068c4ec8149030604d2074c66f008a08e425989630dbe1814074806102661b8c204816f041e07042dc86ab03f21302074c0450b3a043c302800d0b3e04e455b80e90812068c096c18f041903a6022810f156e19bc4b1800d0b3e12a4249824f039a15b40a440458cde35640f0812d008a06ec33c84a9038216f471480e90e5e0b3472540e988b21a1407441bb83c219bc2cf859d0a4204b40a0861f001a09940d1818f0b6a0832096c2d503c204b4290800d0b3e122c0e2820d036207dc0e481b50632035c25984410b7608ca096c1e10b3a060c05a843f04060d24101807d0106060c2ed81bb04e603040968058869319bc2548d891b8a16f4096840e837700342cf866f0bb609940b8861f0376187216ac1c103c30a6416a81e1087627220f0c48b0bca167c22a808706921d24368860f06f2078222ac5dd001a16742cf866f041a11540d1849d09f10b560a0800d0b3a167c259861f0812084c0d18d5b0e5e0b5200ec01d0d6d128e313862102dd127630f816e84bb181412e417b8cde05ea24cc831080623fa246c6450ce22a1a245c675041602742ce859f0913063c2b642e385c620d2071c0e3020d120e1238a7688ff029412d8dd688fb0f04599447982da352223ac10f05de04f2059c0b3144911c614c86d488cf14cc1af4455813a08340d187ce83ef07dc10644518c6a1c2c316436d8e8e0db2154c5b304a608ec0c6405180a20aa2226c05114310c66028831884cb014413242ad80a20ab2122c051048904d60288134810b0144042444b80a21222208c0510821038e02880e2860b0144182406780a2019a111c0510445039e02880e688470144211431580a20c52220c051099110fe02886d6818b0144062412f80a204ba12dc05104b510ee028843a88670144344441980a214b21d0c05107410bee02882fa882701442c7440f80a216da204c0510ab9) (ReplayFast.packedGroup 6 0xbcc085863480d30c942d040518306021c6d8873d0299001e5128275000e02a40e08257091e13342e48639048e18c436186eb0522014404d838901660aa2028ca2507be0352003c2070c7202a451281c10eaa02dc2de80071a6609d423f85c9041608941348303099a091c12b848f0c621b0c375829101ee014410982c5049d014651282750152029422185bd03821d540038d3308fe089413483fb040608bc28e809b00d2035c02885e105fe0a2c71e40af99ee0e045d2407583ce04fa036c06707022d32033cc491732008c0368501056e019c5fe81d904c602c44f48b450ba61cc403a81ac80cf0adc0338091879636ba033cc490a022e64011806703361b043a382b719ae102c15285f503e1019e15b8033012201b412f806700c6241411586e7079e13e44a486a080eb01d41694091856e02bc5cc806d0126159c62482050122322412f86f88123159c624806d0602335c293856903b2024411540af9732081405785270a52335c1808c88815f01b40498c490a02159c011856904be076403386e700c21434325819d1d0e023426e86c1079e1d1c67085450c2e1acc672409384c6018c1db40758792335a036c2b700da0ea46d7806d04c60ada036c06d17fa312415b8033016a01d412f80610e62152c6d785f51b6a0f2c6708ce502c2045412e8cda80eb14045cc802303361b043a382b7006636bc2fa8db5079633846728cd70c2e102a036c2b7015e01b462481d90a0201d45a28cd705a60f24154406783b2312421a824704a6019c65d8ce50afa024c56a83fa8127091c65d825319ca024c6cd843b1ba1024e373806101260c9c0d5860703aa0834204830e8357024c19386e703d607bc63681ab1c720ade6688375173106ae0308ce1077a06ac6688d810a12042c48341ab99c20cf421b839b0e0e1b2418c83d110d60adc20481ab05350c663b08dad03572e6412b81aa862730cc0f38bf2856b0ad4512430f8cda2282186c77706210c2e03088a10a190c2634586c10e8e08e460443079c560c1c6f940c3813a030c6c2869e85c70c04604401d86120072147c3e305c6118211bc46d051d07860f08243049a08dc61340d597d621f4105898101aa01ea113c20b12f2082c11343079d0e04ec24042fb8cb61bfc3ae840685cf398c1f5810485c3398c0e042d782de1d5c24840e783e6039a128c24d04a22d7216ac4e90af215f455a42138c261d5a046c033011905c6109817081a735ac06980d511510b2e0f28b4e839329240e442c9805210aa162c3bb0cc5067e6a1819e857b084c25140db81b6268447982990a421462145cb1b057a0b8212ec4450515088e237845d175906ce337855a8227044c022866f0446210c52b84b304ba083468e85631c0206d40d981bf01ad088e15f84b304450afe6e98310856b0f2c1f342af96822d643778b6882ff05fc1648a388553082c3a442a38bee079c2b942a183a216b4726428f88ba2e12145c35706b2139473d428987762cda140c32304190636154824b031909ce448859510b509b619f88f5067e23e429d88e884cf00cc115808b0589088e02284788303060411142658c2e0a3a12dc301181509160f482a2822b109408a42398a020b5a0b9c1ef048901a620c8068825b0bcc11c406580ca04b2003c00702e5087e2848ce882c705640b1406782ca019a0c8c191043d019e0ac8066838f105413581c6831b063411882a8849f0c3445a42398dbe042c2f942338016331c11c8233175908e610581ac84670254104800b0b36331c5c240b3966203dc1a9400b846616241508095068a0d1c26f800b016619d411c83108167398449680b2847314ac52b42338b1217b2115c0611b01052e0a581e7070d08a61b686c0844f182c4348289112108962e1858a844335bc04e83f4804b0094110413b8a1215f409d4221805a009c5ea4151970a07947108b7b044a089c0a88b7d044210c40374151805a38dc362873300c2140401981511b0224145c3811d075210bc25586830c2e02ec05e8b8b081a2dba113ce2103ca2dec0308b85016a02dc101890902c60dc42718b7d0066145c0e04225805608ec5b7422187762df210ec5bd044105461e783dc81af19bc3aa815101ae3982107c591083d07e621e874e80f3140403c41f19ad233920f0cdbb048e08c461441d99a62079430a41cb8afa00442d4401d803a1b6c0e541d78282342c45a41cd863e2a1a0e4c62b07f100be017802d15bd06b618881ad14ad071e0b782af0625038e07184a4835b15640b68188831f00b40f2824d1cf9051600c81c0823f077c3874095868e001c1a284db06ba11146d78d17023e16240dd8145023e0d1c003834509b60d7422281bb088e2bd418d83db0016137c2798daf1a2e162404a8263181a2efc0f380b102a606b45a28c951a0604740c7830103e60bec25f409587b60e042b58b3d178202540f383c1035a065c5da86110c320f842118b9283772d541c08c5c828b06ec6068d09177e34340f380b104a605120ddc3810ad62cf45de8bc103ce0f0426a40638066018a0d2c3d317d622d20abc1570d5103ae6a183428063061423a402b8556272403085ef09d204b41148aef087e002c07583fb05950096015802500622cba0d1c1a3048e1c020d1ca691695003e007850c832b187c312816e8327179400c418f99b6048c606417d8946)))) (q (q (ReplayFast.packedGroup 6 0xa430d8b4b03ca23fc060890280ab0f540eb40278052002c0bc8b7d03c6009c1e581411665009e04881d68017078c0bc8b7d03f238e45998b8909ea15ac0138055005207a40918157059e2d845c0806b0a6a0f241d2800b116a12c42d2405582f22df40fc81e30c56072c5c083c900aa018c4c08b8308422e120e5c17916fa07e428481cb16de38e45998b4b04760d320fcc1f902f217d45be41f996662e2c0f1817916fa2d2c0d1834d17020f2402a8b83085a26020f1c17916fa0ebc23e8091170105e619e86388283050412240dd8b4a07e40f180578b4a015c71586750eee3a1c221850901ba36d443d89a302f200245d6850d065e11620f1c1e3043f19c43bb80f483c7087c0f180c10297052c1c081d8843f011433887770cda110c10f846313462eb20f1c045002208243ad41b3808a17b2042c0451aa619b40d98045052e0214083814e836706cc022c045013d036e10480da825f10cc09783d682ff0a340bf417d8bba05f20abc1e302ad04e62808d3d027235ca107c5f5054a18d2105c2c7041e28443928943127224ac48c89450b1a082a107c2250a1e083a112c2a311ba239c1058900843b191c3bb4213859a028a106c10b0dbd082e14182fa840f10cc08842038ab2123413b83010be107de1e0828883e3305c0f18bce82d705ac61e8243188d05ae1268247197102be05b8093812619d418640938126023c09b82050182039418f82c704f20c440ea85591416023420b84cd02d602bc1de898f12d2252c4c6861705f505ae060837306ea2f242bd807f0aea0c2c3924093887a06fc049816b00ba09dc046802b181213340ef81d5822a23aa049c31f01820be40b6808f026208141828a87045e0c42003c00701250716003828e8187001c06141c3800e0f8a046c007011900f6003803c8227001c08941b1800e0a020d7c007038506b60038df682ab001c0d6400d801a0552056c007015906ae00383408343001c0fb419f800e12620cec0071069064e00381b08307001c6c0417b800e07120bcc00d055905c600382dc82c3001c1d8414f800e1b820a2c00d072d029e00680a6822b001c38a40cb800e032a088c0070d3d0426006828481eb001c230408b800e022a078c007066903be006826e81cb001c3b040d7800e2b9205cc00711ed02de0038a56816b001c42140a5800e37d2047c007011d028e003820c8037003400d409d800e20ba04bc00710610256003882a810700340a7407d800e20a203dc007108901ce003882480a3001c4164019800e211a006c09d000f001c028819300a2001c04f80731b6202e40518443001a0064003820b0bc61424153407380a2027c0c180730ccd014604f818308e601443338daf088501462318473000e027c5d68051001a180c00c4073800e006435d85e5088501c60ef819f021100362598652800f082c00683a90e9214fc00683a90622001c6eb820700e2089c04a4071801a0ea418880071bae01f4041820b040e01ec0388755043a1abc04a4071801a0ea418880071bae01f4041820b1c82081c0388111089a05e4039407b801a0ea418880071bae082c720820701ea16ec077835500e71abc1cf4007841601cc003888b08ca2682039c00d0752082c29f8748800f00341d4820b040e1d24461807300f602d43578daf000d02566d7863880f700341d4807b16662e141ba836b17ee02545fc407b8416003444583a9040e22bc143807a801b081c006859b016d003605b820701ca02dc00682070289003604b8207001a36c411685bd05fe0af413e4097812e02940058006814b02dc103838a812f081c07880b6801b045406b875901ae060c103800d016e0e2c04b85bd014a375c077827f0cc9035e08a80d7040e003405b81450b3602942de866f0bd613142cf84a702e1035e06b814980520e040334145841614c208ac20701ca02da06bc20704f502de05a80b705c20e7a05bcdd7013d02d611f8639016e081c00580b5017217d40198db502f60bfa05bc639047e080c05b80b50bea082c152817b05b20dbc1178487120502de1b0820b06ee375c429409784160fcc1f8828712dd021e61c82531981018e2d285e5001500a65a68063166a00a40a4814b010e019c27d81150ba608141808b9080c7052471e8087016e019c2b584fb00662414373822b0182018c1d483cf1d0e04745c88b970a4e051c5cd85091c6a2e4c213823b0d662dc2043c0d7016e019c0a48e3d0ad623fc0a5803300c22414115806307520f3c5c884f9172e149c0a381611736021c4e484e90876371a043c0871ae2025a06bc0b700ce052471e856b01ae23fc166814b041a00cc482822b1c320f3c01840d796f6019c0a48e3d0ad607041c48b910a4e0ebc0ee8233166a0f3c06b40b78416019c0a48e3d0ad623fc0a580b5006602dc0df8db5028902de05b806100662dec10181c11212138c28b853901af035c5cb41499c7a2d8c30785290292019c27d856b0a9205363a586c7167505261d483c11b5e2cd208ac4fb1542140c59a40d780ce091c0d7807f17360a945c640c181ae0304338820b011e1a7c1e7877702da052206bc0c109660afa060c2bf018219b206ac23b032d030633887770416245c06081a10aae1944105820901aa1a7c17b8a5f04ce289206ac089026204ac6da814d144902a6239833a8137125c1dc40878dbe) (q (ReplayFast.packedGroup 6 0x704102803f003602ec006802118f9003601f808901020c7470c84e3037a145c006821d015900865b580f71241007600383a90002159c001800500ce007400fc0070752159c00185270002001403384290a022fec10486310d821d1c2a2861105fe14042b380070752000c214800117f618c436286a3005a149c00b8aad0576001403382050b820e1408e8b03168603dc2bb80d9181a161c5f940178ace001c1d480010006091c00b401d81820e6200bc00500ce10a45fd801703be31f401586ac802f149c2b4800a800b149c0f28569155a09040054003800a019c0f285010002001c1d48567002e33141208199005a2ab436286c1023e148c34c87471926018403380070752302c00181ec800b001400bc7090a02000400383a90ace005c1e483cb0576007429481dd155a091c5fd401d8576001c1d48c9917da04945a280b116d5005e3848501000e0ea42b38017079a0aec012819b0d821d1c3548309191d005e00080070752159c00b81df0e7e31f4647824700fd005e2808017029a08e200bcc7d1932120c64740058a020004662800503ce077c6058c93041208140608e190562242414e82ab09c619ac65786310d7a1b7410b825704b231c41fb813104c100160008cc50a02001c1d48567048e00b43188aad023e1af426b852319261b7410288bb03a6086c657400380961432000c0070752159c02b800100060f2c019820502da030c104800518b234145dc801700ce007431d8c92802f079430d824d032d001602b8007000608240df8001040a007c5ad8c6302da0f2c01980c30182008400280670c36005c045810f1b4a097c481401798c6019c093861b004205b41e5803301860304481825f121227642a084dd1d0e25f435982db0e6a31942c3839118b9001660a803503160cc401980c10752035c00e8c2305fe016c04081310bb2005c00d80bb000a1c5c3938e7107b611dc07880c718b9007e0038003041205b421e8205018200041d485670a4e007c5e4856903ca1cfc03389091c322764031829d00e232d468980bd00d5007e00f818f00cd007e2938057000e000c104816d0796000401980c3040a03041d48567003a0d3c0e6829d0046007c28483068047077c0d48238803f051c64d401d82da10f4060890913b2018c0388a2f0a09000e001801f03ce000400383d5003e000c00080070752159c1028301037e0464058807d0a0227a40ee82b902a62d1435e84d30a4a013c0268c9918d20484364801d0ece03846f7401f800e0ea400f8c0b040a014418082ba803f000435a800680072f6c5ad8001000e0ea42b3820507aa0c0415d8c230e560dfc34d8c5f0e961aa426783210c2238aa000c057000e0f3c1e48205087a06fc104800117b6316460a8b5b06d6007c19880530a4e062c01a8c5500060aec0ec8063062601bc39a8c6506fe317c39280bd034e05dc002875107b61c8405f825d0375000e01a818b00a60cc4058801f1a821a44349867d0d1e0124067809c8003015c00383c9079e00045a18047004e2ee2000c0010a02015c0038209037e10f410283c9079e008c01c82bb03ce018c6058be106260cc4293800300f2304c72c81a70d7901e6000806f949218ac06e40038006012c6be81d11d0e0a740358d7b182500e62808057000e08141e483cf0752159c03c8569004e02c40a98523057200e464940018a02015c003820907920f3c1d4856700ce076403c8503004e1b143608bb90d321d1c0588001099e0b9404a4061800e0ea42b386a91a761524202852300c20f3438d8c9280c31c6c64c405780c2048c08a848f0182001c1d4856700de1a2c2b786c10e8e34ec04c8057074502661e682de80df132c0914061899a04540f2806703be048c060820500c208242bd8b270e7e01fc1bc8253192e38ac64d4061822a026403081230182001c1d489091afa07441558071145e01bc1d18209164d048e08a80c118a6048c0f281df00ce323c10286e7013238645d38909053a0aac65580bd00d601c467d412398a6123c0a6848f000e0ea42b386a91a76323c3848cec822b001c08a83d28233001c1d485670dde2daa08ac2050602001c1d482bb00f204542668567000e0ea41844115800e0ea42b38c8f0dde314a03cc20500a101c620488a080d70d9c11e821480c722ec0ba8a1080a3159c5a18bdb0ad214a4293825b17d9011e5ad81e71685001e0318155000e21f402384651301011e5e28c5f008e014425a81e500d5001e0aa8007088501ae057806680c7018c18885590cda0ffc08a85430031018e10482330622156431c8e870715015601480671972338c1608cd8804f1404164400b82f22df40f18055171215ac5a5800b001200cc3718b330bf6018c03c88ff0b9219b42d2400b804e01545a5817916fa2e242b5800b03c600b403586110db22e2c03881dd1666026408c86e7170203540a8835f0b49035627a8229033501c602a852704aa2e02035c02700aa2d2c0bc8b7d171215ac0f1806b0a4e2e04289809116de17ec06a406b969605e45be8b890ad613d40f185450e961b1c2278db51715018e0058b8b0db22e1c0f181a3087204e202ac17916fa38845a58b610a52078c01680550a122e242b58703047623fc5b7813b1d0e37ca02acb4b005a14045b0800b03c62e2c0d186d900e1009e0f1800b004e01545c4856b170e) (ReplayFast.packedGroup 6 0x80414a805c80b306fc0198059001e080402e81b7076606e41ae836480bb00cc726836480b300cc0df802d0492388463c83791709008e0df803b0046015c007884d1c52032c1ce86e880af07840124023802607bc00684870c1e0fac07b8022806700cc6da803b837e016c01d8013001a01061f5801c807706fc100832500b200ec056805d0a3601041f280570306289202bc06f00ae03b41114041837e01bc100832500b2017c135803b0a36003c0c3807100c6148406680570286010411b4071837e01bc10083250646016402f826b02de061c0dc805d001a023c06581830b2e142c07784b907a1017e0078e7480b306fc0378323064a003c100805f02d209a402c831480bf06fc0378323018a003c02f812b0236023c03884ad05f901c6095808f00be060c00683d080df0634012404f80b60ca41938070801b01bc03a804f003e0f2c1c48e5f0712007c1e5856b0c7e0f2c0068b4e80eb007c03783cd071201d421b83730e7d003607b800c80eb01bc027801f07960ea406f84cc809f0e240df801f00de0f2c1e6874118f210dc027845e80e7004401682ff02621aaa038c0e3004900c613c803080df0e240338279016600342b582ba80d706fc034c0b300a9019e0df835280c70c9401281c70319015602a887c8063015c0188521001e169406d8137004a0024031877300ce08c412384371855019e11882471861018e09b80250012091c62740618ad600fa02bc031001e00940c6813700121dcc17580db08e500c629086d500cd003e00782ef0062034c06d4041804a091c07c8103008100c60308031004a11cc231847b047d00c618f800f801e043c02b829304020ca4306803101ca10544ec85d68063009401883cf0219015e0078201021e16c432282c3121211c402b88a100b5003e100800f0196016c0318677065605640ad860d004a36b414a85d5037201a44ec860706bd01a6042805b0eda36e4084849b02d5019e2d2805a80c7003c02d806180ae169202dc4a50049003e012829900ae01dc007800d0a7a223a007c0d1118a14f400740578ce60bc43028d790c5e083417884850222080402b8ce702b2183448d89d9121206540e084e30201015e17882d5052603246e8890880ab00342008072809f15ac0274019848e0d4a004c0091b5e0f2c00e83eb002500260198db500120c7c0344009801236bc1e583cf003a00cc6da801900aa13e44a44055830a0074324851507ca1dd457a8293030201460838024801336bc1e583cf003a0fac01c8057006636d406581110306022c11080a7028a1ca432b86490ca2111422480510606126c193832300aa0284176800880af00cc6da8daf079e083c48b82f51416060a00cc3cb079e29c41f484f90305002600c84030011014e201807a80030004109405180020b5a027c00113410136000826c809700040d84049800206ba020c00104e500fe00088fe807b00040d040398002067a016c001032500a6000817a804f00040b840258002053a011c0010d49008600081fa803f000405b401d800202d200dc001135d005e00080a480270004051400f8002230a006c0011115002e00089b8801300044dd40078c1e0e0c3684005811e02bc21984490e6d000610480008007058401f80ab093d000610280010ace0dcc1c08007000607dc59b84cd085207745cf852905c5000e00380050ab23a1c000856707020df4001816d040a002c1d48009001a004c0078b3f16ae10a45db40138752159c1e48301072612bc157400f87aa12e40998468801b001c002855900020e041be816d031217e2005c1d502aa17e2004c007000a00041c0800302da0814004800b0602026a005c0f300510026002816d151e001c3bb86610ab23a1c000836907020df40048b31120219a400581bf10b2239c04b817f01fa23ec46e80a9071d002600380050ab23a1c3bb800106fa000c21e820506020cb40fe815f0556137427481050b46080c1054007800a156474380010702000c0b682051416002400383cb079e00cc0c183b9014e05940ae813d001a0f0c484400d85f203fc124829b0015001e00280090ab2001c000838106e6000c0b68205099a003471e82cb01e60c045cf802f01a90036000856706e613341be83811746123c1d48205005e00345b281df01d608e2006c3011212386415583d1173e148c14e81050e7207241988b5f02520b42004c559000e282c000838106e608140ea808d0596133471e81df012630240e082a10e6d001e5058a25056a0232002c00106d20e0400180050cea0c440e18007001228941e785a504ca2eba004c00700020e0400181c500520c4410282ff010202240958131007a004c0b44007800a03d400181c5038606741888675035a1984000836907020df41028b31000e0c0473183d50382125413c83170dfe1bf43ae87530ac206aa002c56d01ea155c000836907020014373860f0bfa0d6c6bf8041040d00162aa800106d20e04002800780ea2ce2001c43d040a000406086710cda05d43bb855707020da410f8003000a0efc6ad850d025a00246da8d530356245451840058aae0d6c0078b30800700041b98a2511e2003c1ad4001800600042ac8e8716b60dfc2398c5e800300040e08e63027e000e0018001000e0ea42b385010a4e00140338017155a077c00f801d023a0204044812b0262))) (q (ReplayFast.packedGroup 5 0x6fc00385e50421001e0038011802a0034012831f0021001e2be8007053e01146e34015804a004e12681488023068c12382530702332a003c025021a110c00380111c5600941238638800f001c009831f00560052003c013063e001c00b80250032151c13883c5046900661d5837503ee15bc20d8ba0802f004c18f8007002600941a8802f002e06fc1298c6f006a045c0f58048802f094c5d44013804a068c1238253010e0dec665400f848e1ab2006c039000f001c009400b80160e04128400b849a1c7a004c23b16e900160028002800f001c004800b03fe12d2005c00906fa0dfc0234009800e110c0488040800f390c00081c1000e00340098009001600640f9817c800f003c22b800b0bda009400c8017000d00660068014801f000400781c0802f0034004800b1422044c48a400f801a003c00ac0270039003e005800d0012004c0f9817d004a005450882b3001d0056005800d0012004c0f9817d004a19bc08984510c462454007c3fd078d0036004831f0005002600580850002002439881c10532009416d82e912f900260a5800b00020034004800f03b62724074806508ce013a006c1c10026002400585e50bce177c14b81db01ce0142003c6d3145e0e0c1e3400584020c7c1938005001a3864003825e801b04d439740079c32076c00480068017014c0054005801e03ea001c1c1000300540018005000200340128019002600f40df802d03ea06d403382310496005c151857d0022161456482ff0a6e04bc28480828033005418f802500060014000800d00ce08c41258017054615f4008829f07a5005e00c81f0802b0084001c01503de06fc001805700b615f400280011b8e0e3200ac1ef037e000c02b805b0afa00040028085053e0e32001c1ef002605cc155800d05ce000a002c005002a07bc009817305e2006a00ac1bf000201a2002c0010e5e0004188800503de004c0df8043001a057c012801702ba06146ea894900aa00540e7865101a2129455a81910a12069200bc1ef0026000418881d9037e0d840068ce70656192433b8949002e366c2e688a10431001600281fd06210016002802180021cba002c00100d6000e0f781fd0b82058c009804b00420c9400183ac800300cc0118001000a003c18f81730052023c05c8521006231e43a08437009900a6011803b000a003c019800d02ce0f4431582fc800b004c0fa802300020034014800507de0c42014c03300460034014816705ed00a60118033001a059c00981ef004600ec0fa80730b9600cc006882307a100060df802903de00040078e18805300ec01181bf00b236240d9805d005201cc543405d80b2) (q (ReplayFast.packedGroup 2 0xe2000c025001a0c7c04f8001010a001c0858005086a240428f803e800f00dc00f4001801a0a64006831f004a1694000800b00d9000601280090002001c007400180120704000806080130094004831f002500260128015002200241be8007165900260038008802b0044012800707020dfc5a940118022) (ReplayFast.packedGroup 0 0x10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20306 : (runProg 6 (evenMask 217) (s20306,get4 s20306 0) p20306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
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
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h10 h36 h40 h48 h54 h68 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20306 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4606 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z6016 u68 68),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2046 40),Z6993,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u127 Z3152 127)⟩,⟨⟨Z282,(R (R (R Z5032 u48 48) u76 76) u112 112),Z282,Z282⟩,⟨Z1400,Z6331,Z1400,Z1400⟩,⟨Z2319,Z7436,Z2319,Z2319⟩,Z3320⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,(R Z6619 u116 116),Z1553,Z1553⟩,⟨(R u54 (R u49 Z2548 49) 54),(R Z7795 u116 116),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3618⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6821 u68 68),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R u113 Z2953 113),(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4744 u76 76) u106 106),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1277,Z6082,Z1277,Z1277⟩,⟨(R u10 Z2140 10),(R Z7197 u82 82),(R u10 Z2140 10),(R u10 Z2140 10)⟩,Z3210⟩,⟨⟨(R u79 Z331 79),(R Z5102 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1464,Z6446,Z1464,Z1464⟩,⟨Z2358,(R Z7575 u116 116),Z2358,Z2358⟩,Z3417⟩,⟨⟨Z686,(R (R Z5525 u90 90) u106 106),Z686,Z686⟩,⟨Z1645,(R Z6690 u116 116),Z1645,Z1645⟩,(R Z2669 u20 20),Z3706⟩,⟨⟨Z917,(R (R (R Z5847 u48 48) u106 106) u112 112),Z917,Z917⟩,⟨Z1919,(R Z6842 u68 68),Z1919,Z1919⟩,(R Z3012 u106 106),(R Z4127 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4894 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1299,(R Z6196 u82 82),Z1299,Z1299⟩,⟨Z2212,(R Z7237 u82 82),Z2212,Z2212⟩,(R u63 Z3242 63)⟩,⟨⟨(R u1 Z423 1),(R (R Z5183 u48 48) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1496,(R Z6522 u116 116),Z1496,Z1496⟩,⟨Z2401,Z7651,Z2401,Z2401⟩,Z3491⟩,⟨⟨(R Z722 u74 74),(R (R (R Z5581 u48 48) u90 90) u112 112),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1737,(R Z6727 u68 68),Z1737,Z1737⟩,(R u54 Z2771 54),Z3774⟩,⟨⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z5907,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R u54 (R u40 Z1940 40) 54),(R Z6873 u68 68),(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,(R u127 Z3057 127),(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4968 u76 76) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1366,Z6256,Z1366,Z1366⟩,⟨Z2252,(R Z7286 u82 82),Z2252,Z2252⟩,Z3264⟩,⟨⟨(R u15 Z518 15),(R (R Z5356 u86 86) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1514,(R Z6559 u116 116),Z1514,Z1514⟩,⟨(R u113 Z2529 113),(R Z7727 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3563⟩,⟨⟨(R u79 Z746 79),(R (R Z5694 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z6781 u68 68),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R u127 Z2850 127),Z3863⟩,⟨⟨(R u54 Z1085 54),(R Z5988 u68 68),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨Z2016,(R Z6929 u116 116),Z2016,Z2016⟩,Z3109,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z6026 u68 68),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2096,(R Z7006 u116 116),Z2096,Z2096⟩,(R u127 Z3163 127)⟩,⟨⟨Z291,(R (R (R Z5047 u48 48) u76 76) u112 112),Z291,Z291⟩,⟨Z1407,Z6348,Z1407,Z1407⟩,⟨Z2341,(R Z7441 u116 116),Z2341,Z2341⟩,Z3325⟩,⟨⟨(R u15 Z634 15),(R Z5420 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6654,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7837 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5807 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1892,(R (R Z6826 u68 68) u116 116),Z1892,Z1892⟩,Z2961,(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4784 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1286 u90 90),(R Z6090 u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2144,(R Z7216 u82 82),Z2144,Z2144⟩,Z3219⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1471,Z6456,Z1471,Z1471⟩,⟨(R Z2370 u48 48),Z7587,(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3437⟩,⟨⟨Z695,(R (R Z5535 u90 90) u106 106),Z695,Z695⟩,⟨(R u88 Z1650 88),(R Z6706 u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u54 (R u49 Z2707 49) 54),Z3737⟩,⟨⟨Z937,(R (R Z5853 u48 48) u112 112),Z937,Z937⟩,⟨Z1924,(R Z6847 u68 68),Z1924,Z1924⟩,(R (R Z3016 u90 90) u106 106),(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4905 u76 76) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1303,(R Z6210 u82 82),Z1303,Z1303⟩,⟨Z2224,(R (R Z7245 u82 82) u116 116),Z2224,Z2224⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z449 65),(R Z5314 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1501,Z6536,Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7684,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3498⟩,⟨⟨(R u15 Z728 15),Z5606,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1761 u100 100),(R (R Z6751 u68 68) u82 82),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u54 Z2776 54),Z3814⟩,⟨⟨Z1046,(R Z5942 u116 116),Z1046,Z1046⟩,⟨Z1955,(R (R Z6878 u68 68) u116 116),Z1955,Z1955⟩,Z3071,(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4976 u76 76) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,(R Z6282 u116 116),Z1381,Z1381⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z7304 u116 116),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5383 u86 86) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1518,Z6572,Z1518,Z1518⟩,⟨(R u113 Z2534 113),(R Z7738 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3579⟩,⟨⟨(R u79 Z750 79),(R (R Z5721 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z6789 u68 68),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R u54 Z2860 54),Z3873⟩,⟨⟨(R u54 Z1096 54),(R Z5994 u68 68),(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨(R Z2025 u104 104),Z6937,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R Z3118 u116 116),Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4696 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1236,Z6040,Z1236,Z1236⟩,⟨Z2108,(R Z7031 u116 116),Z2108,Z2108⟩,Z3177⟩,⟨⟨(R Z298 u86 86),(R Z5054 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1418 u20 20),Z6420,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2345,(R Z7458 u116 116),Z2345,Z2345⟩,Z3372⟩,⟨⟨(R u79 Z648 79),(R (R Z5504 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6664 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2607 49),(R Z7847 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3661⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R Z6831 u68 68),Z1897,Z1897⟩,Z2981,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u10 Z1291 10),(R Z6172 u82 82),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨(R u10 Z2151 10),(R Z7223 u82 82),(R u10 Z2151 10),(R u10 Z2151 10)⟩,Z3226⟩,⟨⟨(R u40 Z366 40),(R Z5141 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1481,Z6474,Z1481,Z1481⟩,⟨Z2384,(R Z7624 u116 116),Z2384,Z2384⟩,Z3458⟩,⟨⟨Z711,(R (R Z5552 u90 90) u106 106),Z711,Z711⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6716 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2743 113),Z3746⟩,⟨⟨(R u84 Z948 84),(R (R Z5859 u48 48) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u54 Z1930 54),(R (R Z6853 u68 68) u116 116),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u63 Z3024 63),(R (R Z4258 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4937 u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u10 Z1307 10),(R Z6219 u82 82),(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2238,(R Z7253 u82 82),Z2238,Z2238⟩,(R u127 Z3254 127)⟩,⟨⟨(R u10 Z471 10),(R (R Z5331 u86 86) u90 90),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1505,Z6547,Z1505,Z1505⟩,⟨(R u49 Z2511 49),(R Z7694 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3524⟩,⟨⟨(R u15 Z734 15),(R (R Z5647 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1783,(R (R Z6755 u68 68) u82 82),Z1783,Z1783⟩,(R u63 Z2815 63),Z3842⟩,⟨⟨(R Z1070 u86 86),(R (R Z5962 u68 68) u82 82),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6905 u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3091,(R (R Z4354 u48 48) u112 112)⟩⟩,⟨⟨⟨Z263,(R Z4989 u76 76),Z263,Z263⟩,⟨Z1389,Z6310,Z1389,Z1389⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7374 u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5397 u86 86) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1530,(R Z6590 u116 116),Z1530,Z1530⟩,⟨(R u113 Z2540 113),Z7758,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3593⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z6807 u68 68),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,(R u49 Z2920 49),Z3880⟩,⟨⟨(R u88 Z1158 88),(R Z5999 u68 68),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6960,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,(R Z3123 u116 116),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4718 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1259,Z6062,Z1259,Z1259⟩,⟨(R Z2131 u106 106),(R Z7190 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u54 Z3195 54)⟩,⟨⟨(R u15 Z314 15),(R Z5079 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u84 Z1438 84),Z6434,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2354,(R Z7483 u116 116),Z2354,Z2354⟩,Z3378⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,(R Z6679 u116 116),Z1629,Z1629⟩,(R u113 Z2634 113),Z3697⟩,⟨⟨(R Z886 u20 20),(R (R Z5833 u48 48) u112 112),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1905,(R (R Z6836 u68 68) u116 116),Z1905,Z1905⟩,Z2990,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4879 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1295,(R Z6190 u82 82),Z1295,Z1295⟩,⟨(R u10 Z2155 10),(R Z7228 u82 82),(R u10 Z2155 10),(R u10 Z2155 10)⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R Z5174 u48 48) u106 106) u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1492,Z6495,Z1492,Z1492⟩,⟨(R (R Z2397 u106 106) u112 112),Z7639,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3465⟩,⟨⟨(R Z718 u74 74),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6722 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u54 Z2762 54),Z3765⟩,⟨⟨(R u84 Z952 84),(R (R Z5869 u48 48) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z1935 40),(R (R Z6860 u68 68) u116 116),(R u40 Z1935 40),(R u40 Z1935 40)⟩,(R u127 Z3049 127),(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1343,(R Z6230 u82 82),Z1343,Z1343⟩,⟨(R u36 Z2244 36),(R (R Z7269 u82 82) u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u10 Z480 10),(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1510,Z6552,Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z7719,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3539⟩,⟨⟨(R u79 Z742 79),(R Z5673 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R (R Z6760 u68 68) u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z2840 127),Z3854⟩,⟨⟨Z1075,(R Z5968 u68 68),Z1075,Z1075⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6912 u82 82),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3096,(R (R (R Z4406 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨Z272,(R (R Z5022 u76 76) u106 106),Z272,Z272⟩,⟨Z1394,Z6320,Z1394,Z1394⟩,⟨Z2303,Z7424,Z2303,Z2303⟩,(R u127 Z3299 127)⟩,⟨⟨(R u10 Z580 10),(R (R Z5402 u86 86) u106 106),(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6608,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),Z7765,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3613⟩,⟨⟨(R u15 Z760 15),(R (R Z5747 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1833 36),(R Z6817 u68 68),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u113 Z2943 113),Z3886⟩,⟨⟨Z1167,(R Z6011 u68 68),Z1167,Z1167⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6973,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u63 Z3137 63),(R (R Z4538 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4610,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z6018 u68 68) u116 116),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6996,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R u127 Z3153 127)⟩,⟨⟨Z284,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z284,Z284⟩,⟨Z1401,Z6334,Z1401,Z1401⟩,⟨Z2326,Z7438,Z2326,Z2326⟩,Z3321⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6620 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7805 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3619⟩,⟨⟨(R u79 Z786 79),(R Z5799 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1838 36),(R Z6823 u68 68),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u113 Z2955 113),Z3998⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4746 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1282 u90 90),Z6083,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2141,(R (R Z7199 u82 82) u116 116),Z2141,Z2141⟩,Z3213⟩,⟨⟨(R u79 Z334 79),(R Z5103 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1465,Z6448,Z1465,Z1465⟩,⟨Z2367,Z7577,Z2367,Z2367⟩,Z3418⟩,⟨⟨(R u10 Z688 10),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u88 Z1646 88),(R Z6691 u116 116),(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z2700,Z3718⟩,⟨⟨Z934,(R (R (R Z5848 u48 48) u106 106) u112 112),Z934,Z934⟩,⟨Z1920,(R Z6843 u68 68),Z1920,Z1920⟩,(R Z3013 u90 90),(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4898 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u10 Z1300 10),(R Z6198 u82 82),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2214,(R Z7238 u82 82),Z2214,Z2214⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z5187 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,Z6532,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7657 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3493⟩,⟨⟨(R Z723 u74 74),(R (R (R Z5582 u48 48) u90 90) u112 112),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1757,(R (R Z6728 u68 68) u116 116),Z1757,Z1757⟩,(R u54 Z2773 54),Z3794⟩,⟨⟨Z1025,Z5911,Z1025,Z1025⟩,⟨(R u54 Z1941 54),(R Z6874 u68 68),(R u54 Z1941 54),(R u54 Z1941 54)⟩,(R u127 Z3061 127),(R (R (R Z4298 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4970 u76 76) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,Z6260,Z1369,Z1369⟩,⟨(R u36 Z2256 36),(R (R Z7287 u82 82) u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1515,(R Z6560 u116 116),Z1515,Z1515⟩,⟨(R u113 Z2530 113),Z7729,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3572⟩,⟨⟨(R u79 Z747 79),(R (R Z5703 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1820 36),(R Z6782 u68 68),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u127 Z2852 127),Z3864⟩,⟨⟨(R u54 Z1086 54),(R Z5990 u68 68),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2019,Z6934,Z2019,Z2019⟩,Z3110,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6027 u68 68),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2104,(R Z7013 u116 116),Z2104,Z2104⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1410,Z6404,Z1410,Z1410⟩,⟨Z2342,Z7443,Z2342,Z2342⟩,Z3326⟩,⟨⟨(R u79 Z645 79),(R (R Z5424 u90 90) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6655,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z7839,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5811 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1893,(R Z6828 u68 68),Z1893,Z1893⟩,Z2965,Z4038⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4788 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1287,(R Z6091 u116 116),Z1287,Z1287⟩,⟨(R u10 Z2145 10),(R Z7217 u82 82),(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3222⟩,⟨⟨(R u79 Z346 79),(R Z5112 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1478,Z6460,Z1478,Z1478⟩,⟨(R Z2374 u48 48),(R Z7594 u116 116),(R Z2374 u48 48),(R Z2374 u48 48)⟩,Z3452⟩,⟨⟨Z705,(R (R (R Z5538 u48 48) u90 90) u112 112),Z705,Z705⟩,⟨Z1655,(R Z6707 u116 116),Z1655,Z1655⟩,(R u49 Z2719 49),Z3739⟩,⟨⟨(R Z938 u20 20),Z5854,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1925 40),(R Z6850 u68 68),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R (R Z3017 u90 90) u106 106),Z4178⟩⟩,⟨⟨⟨Z194,(R Z4912 u76 76),Z194,Z194⟩,⟨(R u10 Z1304 10),(R Z6212 u82 82),(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨Z2229,(R Z7247 u82 82),Z2229,Z2229⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5327 u86 86) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1502,Z6538,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7686 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3500⟩,⟨⟨(R u15 Z730 15),(R (R Z5621 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6752 u68 68) u82 82),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u54 Z2777 54),Z3817⟩,⟨⟨Z1048,(R Z5943 u116 116),Z1048,Z1048⟩,⟨Z1957,(R (R Z6882 u68 68) u116 116),Z1957,Z1957⟩,Z3085,(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4977 u76 76) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,Z6292,Z1382,Z1382⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z7321,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,Z6580,Z1519,Z1519⟩,⟨(R u113 Z2536 113),Z7740,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3585⟩,⟨⟨(R u79 Z751 79),Z5723,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R (R Z6790 u68 68) u116 116),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,(R u54 (R u40 Z2871 40) 54),Z3874⟩,⟨⟨Z1129,(R Z5995 u68 68),Z1129,Z1129⟩,⟨(R Z2027 u104 104),Z6941,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R Z3119 u116 116),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4698,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1247,Z6042,Z1247,Z1247⟩,⟨Z2109,(R Z7035 u116 116),Z2109,Z2109⟩,(R u54 Z3188 54)⟩,⟨⟨(R Z299 u86 86),(R Z5056 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u84 Z1425 84),Z6430,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2347,(R Z7465 u116 116),Z2347,Z2347⟩,Z3373⟩,⟨⟨(R u79 Z656 79),(R Z5509 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,Z6672,Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R Z7850 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5824 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1899,(R Z6833 u68 68),Z1899,Z1899⟩,Z2984,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4822 u48 48) u90 90) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1292,(R Z6176 u82 82),Z1292,Z1292⟩,⟨(R u10 Z2152 10),(R (R Z7224 u82 82) u116 116),(R u10 Z2152 10),(R u10 Z2152 10)⟩,(R Z3227 u118 118)⟩,⟨⟨(R Z374 u24 24),(R (R Z5144 u48 48) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1482,Z6476,Z1482,Z1482⟩,⟨Z2394,Z7626,Z2394,Z2394⟩,Z3460⟩,⟨⟨Z712,(R (R (R Z5555 u48 48) u90 90) u112 112),Z712,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6719 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2744 113),Z3747⟩,⟨⟨(R u84 Z949 84),(R (R Z5863 u48 48) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1931,(R Z6855 u68 68),Z1931,Z1931⟩,(R u63 Z3025 63),(R (R Z4259 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u10 Z1308 10),(R (R Z6222 u82 82) u116 116),(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨Z2240,(R (R Z7254 u82 82) u116 116),Z2240,Z2240⟩,(R u127 Z3255 127)⟩,⟨⟨(R u10 Z472 10),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1507,Z6548,Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R Z7702 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3525⟩,⟨⟨(R u15 Z737 15),Z5654,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,(R (R Z6756 u68 68) u82 82),Z1808,Z1808⟩,(R u63 Z2826 63),Z3847⟩,⟨⟨(R Z1071 u86 86),(R (R Z5963 u68 68) u82 82),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6906 u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3092,(R Z4370 u90 90)⟩⟩,⟨⟨⟨Z267,(R Z5003 u76 76),Z267,Z267⟩,⟨Z1390,Z6311,Z1390,Z1390⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z7396 u116 116),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1536,(R Z6591 u116 116),Z1536,Z1536⟩,⟨Z2541,(R Z7760 u116 116),Z2541,Z2541⟩,Z3594⟩,⟨⟨(R u79 Z755 79),(R Z5737 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z6808 u68 68),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R u49 Z2921 49),Z3881⟩,⟨⟨(R u88 Z1159 88),(R Z6007 u68 68),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2033 40),(R Z6968 u116 116),(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z3124,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1260,Z6063,Z1260,Z1260⟩,⟨(R Z2133 u106 106),(R Z7191 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u54 Z3197 54)⟩,⟨⟨(R u15 Z317 15),(R (R Z5081 u86 86) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6438 u116 116),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2355,(R Z7487 u116 116),Z2355,Z2355⟩,Z3380⟩,⟨⟨Z669,(R Z5519 u90 90),Z669,Z669⟩,⟨(R Z1630 u24 24),(R Z6680 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2635 113),Z3701⟩,⟨⟨(R Z887 u20 20),(R (R Z5834 u48 48) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1911,(R Z6838 u68 68),Z1911,Z1911⟩,Z2991,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u10 Z1296 10),(R Z6192 u82 82),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨(R u10 Z2156 10),(R Z7233 u82 82),(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R u63 Z3235 63)⟩,⟨⟨Z406,(R Z5175 u106 106),Z406,Z406⟩,⟨Z1493,Z6514,Z1493,Z1493⟩,⟨(R Z2398 u112 112),(R Z7640 u116 116),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3467⟩,⟨⟨(R Z719 u74 74),(R (R Z5569 u90 90) u106 106),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6723 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u54 Z2767 54),Z3767⟩,⟨⟨(R u84 Z953 84),(R (R Z5870 u48 48) u112 112),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u54 (R u40 Z1936 40) 54),(R Z6862 u68 68),(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,(R u127 Z3050 127),(R Z4271 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4950 u76 76) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1355,(R Z6232 u82 82),Z1355,Z1355⟩,⟨Z2246,(R Z7279 u82 82),Z2246,Z2246⟩,(R u127 Z3260 127)⟩,⟨⟨(R u10 Z481 10),(R (R Z5339 u86 86) u90 90),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1511,Z6554,Z1511,Z1511⟩,⟨(R u113 Z2525 113),(R Z7720 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3540⟩,⟨⟨(R u79 Z743 79),Z5679,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z2846 127),Z3858⟩,⟨⟨Z1081,(R Z5970 u68 68),Z1081,Z1081⟩,⟨Z1977,(R (R Z6914 u82 82) u116 116),Z1977,Z1977⟩,Z3100,(R Z4410 u90 90)⟩⟩,⟨⟨⟨Z273,(R Z5024 u76 76),Z273,Z273⟩,⟨Z1395,Z6326,Z1395,Z1395⟩,⟨Z2304,Z7430,Z2304,Z2304⟩,(R Z3316 u112 112)⟩,⟨⟨(R u10 Z581 10),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R Z1550 u86 86),Z6610,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2545 49),(R Z7767 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3614⟩,⟨⟨(R u15 Z761 15),(R (R Z5748 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1834 36),(R Z6818 u68 68),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u113 Z2946 113),(R Z3911 u86 86)⟩,⟨⟨Z1168,(R Z6012 u68 68),Z1168,Z1168⟩,⟨(R u40 Z2040 40),(R Z6979 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u63 Z3139 63),Z4542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4634 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z6019 u68 68) u116 116),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2083,Z6997,Z2083,Z2083⟩,(R u127 Z3154 127)⟩,⟨⟨Z286,(R (R Z5039 u76 76) u106 106),Z286,Z286⟩,⟨Z1404,(R Z6338 u116 116),Z1404,Z1404⟩,⟨Z2327,Z7439,Z2327,Z2327⟩,Z3322⟩,⟨⟨(R u15 Z630 15),(R Z5417 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6626,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R Z7812 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3620⟩,⟨⟨(R u79 Z787 79),(R Z5801 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R Z6824 u68 68),Z1871,Z1871⟩,(R u113 Z2956 113),Z4006⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1283 u90 90),Z6086,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2142,(R Z7201 u82 82),Z2142,Z2142⟩,Z3215⟩,⟨⟨(R u79 Z335 79),(R Z5104 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1469,Z6452,Z1469,Z1469⟩,⟨Z2368,Z7583,Z2368,Z2368⟩,Z3420⟩,⟨⟨(R u10 Z689 10),(R Z5531 u90 90),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u88 Z1647 88),(R Z6692 u116 116),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u54 (R u49 Z2701 49) 54),Z3722⟩,⟨⟨Z935,(R (R (R Z5849 u48 48) u106 106) u112 112),Z935,Z935⟩,⟨Z1922,(R Z6844 u68 68),Z1922,Z1922⟩,(R (R Z3014 u90 90) u106 106),Z4142⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4899 u48 48) u112 112),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1301,(R Z6200 u82 82),Z1301,Z1301⟩,⟨Z2217,(R Z7243 u82 82),Z2217,Z2217⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5189 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,Z6534,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7664 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3495⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6730 u68 68),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u54 Z2774 54),Z3810⟩,⟨⟨Z1037,Z5915,Z1037,Z1037⟩,⟨(R u54 Z1943 54),(R (R Z6875 u68 68) u116 116),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u127 Z3062 127),(R (R (R Z4300 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4971 u76 76) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1370,Z6272,Z1370,Z1370⟩,⟨(R u36 Z2257 36),(R (R Z7291 u82 82) u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z525 15),(R (R Z5366 u86 86) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1516,Z6566,Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R Z7731 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3574⟩,⟨⟨(R u79 Z748 79),(R (R Z5704 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1821 36),(R Z6783 u68 68),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2855,Z3866⟩,⟨⟨(R u54 Z1094 54),(R Z5991 u68 68),(R u54 Z1094 54),(R u54 Z1094 54)⟩,⟨Z2022,Z6935,Z2022,Z2022⟩,Z3113,(R (R Z4454 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4678 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z6034 u82 82),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2105,(R Z7024 u116 116),Z2105,Z2105⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z296 u86 86),(R (R (R Z5052 u48 48) u76 76) u112 112),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1413,Z6410,Z1413,Z1413⟩,⟨Z2343,Z7444,Z2343,Z2343⟩,Z3327⟩,⟨⟨(R u79 Z646 79),(R Z5430 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6662 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z7841 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5812 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1894,(R Z6829 u68 68),Z1894,Z1894⟩,Z2977,Z4042⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4790 u86 86),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1289,(R Z6092 u116 116),Z1289,Z1289⟩,⟨(R u10 Z2146 10),(R Z7218 u82 82),(R u10 Z2146 10),(R u10 Z2146 10)⟩,(R Z3224 u118 118)⟩,⟨⟨Z349,Z5118,Z349,Z349⟩,⟨Z1479,Z6462,Z1479,Z1479⟩,⟨Z2382,Z7604,Z2382,Z2382⟩,Z3454⟩,⟨⟨Z706,(R Z5540 u90 90),Z706,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6708 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2738 113),Z3741⟩,⟨⟨(R Z940 u20 20),(R (R Z5857 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1926 40),(R Z6851 u68 68),(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u63 Z3019 63),Z4182⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4913 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u10 Z1305 10),(R Z6214 u82 82),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2236,(R Z7248 u82 82),Z2236,Z2236⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5328 u86 86) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,Z6539,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7689,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3517⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1763 u106 106),(R (R Z6753 u68 68) u82 82),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u54 Z2778 54),Z3823⟩,⟨⟨Z1064,(R Z5954 u68 68),Z1064,Z1064⟩,⟨Z1959,(R Z6902 u82 82),Z1959,Z1959⟩,Z3086,(R Z4310 u86 86)⟩⟩,⟨⟨⟨Z247,(R Z4980 u76 76),Z247,Z247⟩,⟨Z1387,Z6298,Z1387,Z1387⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z7350 u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z551 79),(R Z5389 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1520,Z6584,Z1520,Z1520⟩,⟨(R u113 Z2537 113),(R Z7745 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3589⟩,⟨⟨(R u79 Z752 79),Z5724,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1827 36),(R Z6792 u68 68),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R (R Z2906 u104 104) u116 116) u118 118),Z3875⟩,⟨⟨(R Z1153 u24 24),(R Z5996 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2028 u104 104),(R Z6943 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R Z3121 u116 116),(R (R Z4498 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4706,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1248,Z6050,Z1248,Z1248⟩,⟨Z2121,(R (R Z7185 u82 82) u116 116),Z2121,Z2121⟩,(R u54 Z3191 54)⟩,⟨⟨(R u15 Z308 15),(R Z5073 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1427,Z6431,Z1427,Z1427⟩,⟨Z2348,(R Z7476 u116 116),Z2348,Z2348⟩,Z3375⟩,⟨⟨(R u79 Z657 79),(R Z5510 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),Z6674,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2632 113),Z3666⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5828 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1900,(R Z6834 u68 68),Z1900,Z1900⟩,Z2988,(R (R Z4066 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4855 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1293,(R Z6184 u82 82),Z1293,Z1293⟩,⟨Z2153,(R Z7226 u82 82),Z2153,Z2153⟩,(R Z3228 u118 118)⟩,⟨⟨(R u88 Z382 88),(R (R Z5161 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1490,(R Z6484 u116 116),Z1490,Z1490⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7627 u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3462⟩,⟨⟨Z713,(R Z5558 u90 90),Z713,Z713⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6720 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2745 113),Z3756⟩,⟨⟨(R u84 Z950 84),(R (R Z5864 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u54 Z1932 54),(R Z6857 u68 68),(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R u63 Z3037 63),(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1310,(R (R Z6223 u82 82) u116 116),Z1310,Z1310⟩,⟨Z2241,(R (R Z7262 u82 82) u116 116),Z2241,Z2241⟩,(R u127 Z3256 127)⟩,⟨⟨(R u10 Z475 10),(R (R Z5334 u86 86) u90 90),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1508,Z6550,Z1508,Z1508⟩,⟨(R u49 Z2515 49),Z7708,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3536⟩,⟨⟨(R u15 Z739 15),(R Z5656 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1809,(R (R Z6758 u68 68) u82 82),Z1809,Z1809⟩,(R u127 Z2834 127),Z3848⟩,⟨⟨(R Z1072 u86 86),(R (R Z5964 u68 68) u82 82),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6907 u82 82),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3093,(R Z4374 u90 90)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5008 u48 48) u76 76) u112 112),Z270,Z270⟩,⟨Z1392,Z6316,Z1392,Z1392⟩,⟨Z2295,Z7412,Z2295,Z2295⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z5400 u86 86) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1542,(R Z6592 u116 116),Z1542,Z1542⟩,⟨(R u54 (R u49 Z2542 49) 54),Z7762,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3595⟩,⟨⟨(R u79 Z757 79),(R (R Z5739 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6813 u68 68),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R u49 Z2930 49),Z3884⟩,⟨⟨(R u88 Z1161 88),(R Z6008 u68 68),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2034 40),Z6971,(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u63 Z3127 63),Z4522⟩⟩⟩,⟨⟨⟨⟨Z35,Z4726,Z35,Z35⟩,⟨Z1273,Z6068,Z1273,Z1273⟩,⟨(R Z2134 u106 106),(R Z7192 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3200⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,(R Z6439 u116 116),Z1447,Z1447⟩,⟨Z2356,Z7567,Z2356,Z2356⟩,Z3397⟩,⟨⟨Z671,(R Z5520 u90 90),Z671,Z671⟩,⟨(R Z1631 u24 24),Z6686,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2636 113),Z3703⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5839 u48 48) u106 106) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1912,(R Z6839 u68 68),Z1912,Z1912⟩,Z2992,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4889,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1297,(R Z6194 u82 82),Z1297,Z1297⟩,⟨Z2189,(R Z7234 u82 82),Z2189,Z2189⟩,(R u63 Z3237 63)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R Z5177 u106 106),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1494,Z6516,Z1494,Z1494⟩,⟨(R Z2399 u106 106),Z7642,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3488⟩,⟨⟨(R Z720 u74 74),(R (R (R Z5573 u48 48) u90 90) u112 112),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1712,(R Z6725 u68 68),Z1712,Z1712⟩,(R u54 Z2768 54),Z3771⟩,⟨⟨Z969,Z5895,Z969,Z969⟩,⟨(R u54 (R u40 Z1938 40) 54),(R Z6870 u68 68),(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,(R u127 Z3051 127),(R (R Z4286 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4966 u76 76) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,Z6244,Z1356,Z1356⟩,⟨(R u36 Z2250 36),(R (R Z7280 u82 82) u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u10 Z483 10),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1512,Z6555,Z1512,Z1512⟩,⟨(R u113 Z2526 113),(R Z7724 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3553⟩,⟨⟨(R u79 Z744 79),(R (R Z5683 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R (R Z6763 u68 68) u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2847 127),Z3860⟩,⟨⟨Z1082,(R Z5980 u68 68),Z1082,Z1082⟩,⟨(R u40 Z1978 40),(R Z6916 u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3101,(R Z4418 u90 90)⟩⟩,⟨⟨⟨Z275,(R (R (R Z5025 u48 48) u76 76) u112 112),Z275,Z275⟩,⟨Z1397,Z6328,Z1397,Z1397⟩,⟨Z2312,(R Z7431 u116 116),Z2312,Z2312⟩,Z3317⟩,⟨⟨Z590,(R (R (R Z5408 u48 48) u86 86) u112 112),Z590,Z590⟩,⟨(R (R Z1551 u86 86) u90 90),Z6611,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u54 (R u49 Z2546 49) 54),(R Z7784 u116 116),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3615⟩,⟨⟨(R u15 Z763 15),(R (R Z5749 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z6819 u68 68),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,(R u113 Z2947 113),(R (R Z3959 u48 48) u112 112)⟩,⟨⟨Z1171,(R Z6014 u68 68),Z1171,Z1171⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z6989 u116 116),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,(R u63 Z3140 63),Z4550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4636 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z6020 u68 68) u116 116),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2084,(R Z6998 u116 116),Z2084,Z2084⟩,(R u127 Z3162 127)⟩,⟨⟨Z288,(R (R (R Z5043 u48 48) u76 76) u112 112),Z288,Z288⟩,⟨Z1406,Z6346,Z1406,Z1406⟩,⟨Z2329,Z7440,Z2329,Z2329⟩,Z3324⟩,⟨⟨(R u15 Z632 15),(R Z5419 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6628,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R Z7816 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3632⟩,⟨⟨Z811,(R (R Z5803 u48 48) u112 112),Z811,Z811⟩,⟨Z1886,(R Z6825 u68 68),Z1886,Z1886⟩,(R u113 Z2958 113),Z4030⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4764 u48 48) u112 112),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1285 u90 90),Z6087,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u10 Z2143 10),(R Z7215 u82 82),(R u10 Z2143 10),(R u10 Z2143 10)⟩,Z3216⟩,⟨⟨(R u79 Z341 79),(R (R Z5108 u90 90) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,Z6454,Z1470,Z1470⟩,⟨(R Z2369 u48 48),(R Z7585 u116 116),(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3434⟩,⟨⟨(R u10 Z690 10),(R Z5533 u90 90),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u88 Z1649 88),Z6698,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u54 (R u49 Z2706 49) 54),Z3735⟩,⟨⟨Z936,(R Z5851 u106 106),Z936,Z936⟩,⟨Z1923,(R (R Z6845 u68 68) u116 116),Z1923,Z1923⟩,(R (R Z3015 u90 90) u106 106),Z4146⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4900 u48 48) u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u10 Z1302 10),(R Z6204 u82 82),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2223,(R Z7244 u82 82),Z2223,Z2223⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5313 u86 86) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,Z6535,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7679 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3496⟩,⟨⟨(R u15 Z727 15),(R (R Z5604 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z6749 u68 68) u82 82),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u54 Z2775 54),Z3813⟩,⟨⟨Z1038,Z5935,Z1038,Z1038⟩,⟨(R u54 Z1944 54),(R Z6877 u68 68),(R u54 Z1944 54),(R u54 Z1944 54)⟩,(R u127 Z3063 127),(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,Z6276,Z1371,Z1371⟩,⟨(R u36 Z2262 36),Z7296,(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z530 15),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1517,Z6568,Z1517,Z1517⟩,⟨(R u113 Z2533 113),Z7736,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3575⟩,⟨⟨(R u79 Z749 79),(R Z5718 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1822 36),(R Z6784 u68 68),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2859,Z3868⟩,⟨⟨(R u54 Z1095 54),(R Z5992 u68 68),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z2024 u104 104),Z6936,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3116,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4694 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,(R Z6036 u82 82),Z1235,Z1235⟩,⟨Z2107,(R Z7028 u116 116),Z2107,Z2107⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z297 u86 86),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1415 u20 20),Z6416,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2344,(R Z7450 u116 116),Z2344,Z2344⟩,Z3352⟩,⟨⟨(R u79 Z647 79),(R Z5474 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6663 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7843 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5813 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1896,(R Z6830 u68 68),Z1896,Z1896⟩,Z2978,Z4046⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z4792 u86 86) u106 106),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1290,Z6098,Z1290,Z1290⟩,⟨(R u10 Z2149 10),(R Z7222 u82 82),(R u10 Z2149 10),(R u10 Z2149 10)⟩,(R Z3225 u118 118)⟩,⟨⟨Z353,(R (R Z5134 u48 48) u112 112),Z353,Z353⟩,⟨Z1480,Z6472,Z1480,Z1480⟩,⟨Z2383,(R Z7609 u116 116),Z2383,Z2383⟩,Z3456⟩,⟨⟨Z707,(R Z5541 u90 90),Z707,Z707⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6714 u68 68) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2739 113),Z3745⟩,⟨⟨(R Z941 u20 20),(R (R Z5858 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u54 (R u40 Z1927 40) 54),(R Z6852 u68 68),(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,(R u63 Z3023 63),Z4186⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1306,(R Z6216 u82 82),Z1306,Z1306⟩,⟨Z2237,(R Z7251 u82 82),Z2237,Z2237⟩,(R u127 Z3253 127)⟩,⟨⟨(R u10 Z463 10),(R (R Z5329 u86 86) u90 90),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1504,Z6546,Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z7693,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3521⟩,⟨⟨(R u15 Z732 15),(R (R Z5643 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1774 36),(R (R Z6754 u68 68) u82 82),(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R u54 Z2779 54),Z3830⟩,⟨⟨Z1069,(R Z5955 u68 68),Z1069,Z1069⟩,⟨Z1968,(R Z6904 u82 82),Z1968,Z1968⟩,Z3087,(R Z4315 u90 90)⟩⟩,⟨⟨⟨Z261,(R (R (R Z4987 u48 48) u76 76) u112 112),Z261,Z261⟩,⟨Z1388,Z6302,Z1388,Z1388⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z7361,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1529,Z6588,Z1529,Z1529⟩,⟨(R u113 Z2538 113),Z7755,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3591⟩,⟨⟨(R u79 Z753 79),(R (R Z5728 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1828 36),(R Z6806 u68 68),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2912,Z3879⟩,⟨⟨(R u88 Z1156 88),(R Z5998 u68 68),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,Z6945,Z2029,Z2029⟩,(R Z3122 u116 116),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4710 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1256,Z6054,Z1256,Z1256⟩,⟨(R Z2130 u106 106),(R Z7189 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u54 Z3194 54)⟩,⟨⟨(R u15 Z309 15),(R (R Z5074 u86 86) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1429 84),Z6432,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2353,(R Z7480 u116 116),Z2353,Z2353⟩,Z3376⟩,⟨⟨(R u79 Z659 79),(R (R Z5514 u90 90) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1628 u24 24),(R Z6678 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2633 113),Z3670⟩,⟨⟨(R Z885 u20 20),(R (R Z5832 u48 48) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1901,(R Z6835 u68 68),Z1901,Z1901⟩,Z2989,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4872 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u10 Z1294 10),(R Z6188 u82 82),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨(R u10 Z2154 10),(R Z7227 u82 82),(R u10 Z2154 10),(R u10 Z2154 10)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u88 Z393 88),(R (R Z5168 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1491,Z6494,Z1491,Z1491⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7631 u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3464⟩,⟨⟨Z717,(R (R (R Z5562 u48 48) u90 90) u112 112),Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6721 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2750 u118 118),Z3763⟩,⟨⟨(R u84 Z951 84),(R (R Z5865 u48 48) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u54 Z1934 54),(R Z6858 u68 68),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u127 Z3045 127),(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4946 u76 76) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1341,(R (R Z6224 u82 82) u116 116),Z1341,Z1341⟩,⟨Z2242,(R Z7264 u82 82),Z2242,Z2242⟩,(R u127 Z3257 127)⟩,⟨⟨(R u10 Z478 10),(R (R Z5335 u86 86) u90 90),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1509,Z6551,Z1509,Z1509⟩,⟨(R u49 Z2518 49),(R Z7709 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3538⟩,⟨⟨(R u15 Z741 15),(R (R Z5659 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R (R Z6759 u68 68) u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 Z2837 127),Z3849⟩,⟨⟨(R Z1074 u86 86),(R Z5966 u68 68),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1975 u118 118),(R Z6908 u82 82),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3094,(R Z4402 u90 90)⟩⟩,⟨⟨⟨Z271,(R Z5010 u76 76),Z271,Z271⟩,⟨Z1393,Z6318,Z1393,Z1393⟩,⟨Z2300,Z7423,Z2300,Z2300⟩,(R u127 Z3297 127)⟩,⟨⟨(R u10 Z579 10),(R (R Z5401 u86 86) u106 106),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6600,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2543 49),(R Z7763 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3596⟩,⟨⟨(R u15 Z759 15),(R (R Z5743 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1832 36),(R (R Z6815 u68 68) u116 116),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u113 Z2940 113),Z3885⟩,⟨⟨(R u88 Z1162 88),(R Z6010 u68 68),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6972,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u63 Z3128 63),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4730,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1274,Z6080,Z1274,Z1274⟩,⟨Z2135,(R Z7193 u82 82),Z2135,Z2135⟩,Z3209⟩,⟨⟨(R u79 Z328 79),Z5093,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1452,(R Z6440 u116 116),Z1452,Z1452⟩,⟨Z2357,Z7573,Z2357,Z2357⟩,Z3412⟩,⟨⟨(R u10 Z676 10),(R Z5521 u90 90),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u88 Z1643 88),Z6688,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u36 Z2664 36),Z3704⟩,⟨⟨Z889,(R (R (R Z5843 u48 48) u106 106) u112 112),Z889,Z889⟩,⟨Z1918,(R Z6840 u68 68),Z1918,Z1918⟩,Z3002,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4890 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u10 Z1298 10),(R Z6195 u82 82),(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨Z2191,(R (R Z7235 u82 82) u116 116),Z2191,Z2191⟩,(R u63 Z3239 63)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z5179 u48 48) u112 112),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1495,Z6519,Z1495,Z1495⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7649 u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3489⟩,⟨⟨Z721,(R (R (R Z5577 u48 48) u90 90) u112 112),Z721,Z721⟩,⟨(R u36 Z1723 36),(R Z6726 u68 68),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u54 Z2769 54),Z3773⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z5903,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z1939 40),(R (R Z6871 u68 68) u116 116),(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u127 Z3056 127),(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4967 u76 76) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1364,Z6248,Z1364,Z1364⟩,⟨(R u36 Z2251 36),(R (R Z7284 u82 82) u116 116),(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u10 Z484 10),(R Z5354 u86 86),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1513,(R Z6558 u116 116),Z1513,Z1513⟩,⟨(R u113 Z2527 113),Z7726,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3561⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R Z6769 u68 68),Z1817,Z1817⟩,(R u127 Z2849 127),Z3861⟩,⟨⟨(R u54 Z1083 54),(R Z5986 u68 68),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2015,Z6921,Z2015,Z2015⟩,Z3107,(R Z4419 u90 90)⟩⟩,⟨⟨⟨Z277,(R Z5027 u76 76),Z277,Z277⟩,⟨Z1398,Z6330,Z1398,Z1398⟩,⟨Z2318,Z7434,Z2318,Z2318⟩,Z3318⟩,⟨⟨Z618,(R (R (R Z5412 u48 48) u86 86) u112 112),Z618,Z618⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6618 u116 116),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u54 (R u49 Z2547 49) 54),(R Z7788 u116 116),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3616⟩,⟨⟨(R u15 Z764 15),(R (R Z5792 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6820 u68 68),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,(R u113 Z2952 113),(R Z3986 u86 86)⟩,⟨⟨Z1181,(R Z6015 u68 68),Z1181,Z1181⟩,⟨(R u40 (R u36 Z2043 36) 40),Z6991,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,(R u127 Z3151 127),(R Z4593 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20306 ok20306)
