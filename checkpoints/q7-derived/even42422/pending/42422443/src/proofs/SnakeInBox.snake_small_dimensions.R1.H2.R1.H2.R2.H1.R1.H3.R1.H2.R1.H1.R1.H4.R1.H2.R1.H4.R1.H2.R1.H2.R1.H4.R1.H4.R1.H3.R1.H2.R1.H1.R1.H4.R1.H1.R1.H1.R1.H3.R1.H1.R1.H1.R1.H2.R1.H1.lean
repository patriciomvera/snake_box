import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s17815 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10939531328) (lf 155655) (lf 155655)) (node (lf 102816082665643) (lf 115459861659686) (lf 102816082665643) (lf 102816082665643)) (lf 1876069) (lf 3391773)) (node (node (lf 2885787659) (lf 131948912050200) (lf 2885787659) (lf 2885787659)) (lf 30239992635415) (lf 16846250155) (lf 3408225)) (node (node (lf 5570224147) (lf 9298275998224501112872) (lf 5570224147) (lf 5570224147)) (lf 14430036103) (lf 16577880275) (lf 1080971122617221136)) (node (node (lf 10477894764999764770828) (lf 1135023662652096576) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 134704470319253) (lf 16846250203) (lf 94568939257900))) (node (node (node (lf 1597587) (lf 981901280086278228) (lf 1597587) (lf 1597587)) (node (lf 892973) (lf 129754318340146) (lf 892973) (lf 892973)) (lf 16443547845) (lf 3359023)) (node (node (lf 1946263557) (lf 774704904257503260) (lf 1946263557) (lf 1946263557)) (lf 32439015923739) (lf 1135039063399416036) (lf 3375473)) (node (node (lf 15944596496389) (lf 981879282807078956) (lf 15944596496389) (lf 15944596496389)) (lf 1053955576127045770) (lf 139104933028083) (lf 116561319460888)) (node (node (lf 1319055) (lf 1114120) (lf 1319055) (lf 1319055)) (lf 16577650839) (lf 1056879) (lf 107214061174830))) (node (node (node (lf 13221601413) (lf 1117024662070427760) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 127557442535506) (lf 131403384971407) (lf 131403384971407)) (lf 15503777959) (lf 3506497)) (node (node (lf 1171471) (lf 85768349941788) (lf 1171471) (lf 1171471)) (lf 8389091373) (lf 16175194319) (lf 3187075)) (node (node (lf 1677910035) (lf 95663954591790) (lf 1677910035) (lf 1677910035)) (lf 131405532717199) (lf 16577880279) (lf 837759151358033948)) (node (node (lf 10805805200) (lf 1146892) (lf 10805805200) (lf 10805805200)) (lf 14698586269) (lf 8658034785) (lf 107214464090164))) (node (node (node (lf 13356032135) (lf 1134992876326060056) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376418857106) (lf 9003074065242245660740) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 136905372803241) (lf 3457359)) (node (node (lf 7600842263877932630150) (lf 774711501327269928) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 614467) (lf 1153054011731837160) (lf 783715955024183312)) (node (node (lf 3959644171) (lf 117653516058678) (lf 3959644171) (lf 3959644171)) (lf 133605361344659) (lf 17249018089) (lf 878304193193394216)) (node (node (lf 1035923583015338118) (lf 1212436) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1892581) (lf 3211529) (lf 102265520652346)))) (node (node (node (node (lf 1138821) (lf 136350381572160) (lf 1138821) (lf 1138821)) (node (lf 129205167038635) (lf 108862791794726) (lf 129205167038635) (lf 129205167038635)) (lf 860261) (lf 3490079)) (node (node (lf 9597722763) (lf 6346436651858344083484) (lf 9597722763) (lf 9597722763)) (lf 1396180759362191382) (lf 8389533805) (lf 3514795)) (node (node (lf 10403094675) (lf 810742495222071340) (lf 10403094675) (lf 10403094675)) (lf 1908935) (lf 16309182643) (lf 107213658325016)) (node (node (lf 88521223348365) (lf 136347495694400) (lf 88521223348365) (lf 88521223348365)) (lf 16443416773) (lf 8389615733) (lf 963877534184423468))) (node (node (node (lf 1409359877) (lf 1080981571400237142) (lf 1409359877) (lf 1409359877)) (node (lf 15839109290) (lf 115461874925636) (lf 15839109290) (lf 15839109290)) (lf 7047274567) (lf 3162419)) (node (node (lf 95117487743115) (lf 783712103512260636) (lf 95117487743115) (lf 95117487743115)) (lf 102816283967642) (lf 1135037413930598572) (lf 3506545)) (node (node (lf 83418980840614172431630340) (lf 1135001672419377196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 7315480589) (lf 139104664461493) (lf 10939531288)) (node (node (lf 87971266216078) (lf 111059801817096) (lf 87971266216078) (lf 87971266216078)) (lf 2040021) (lf 1720445434587955310) (lf 95668451147822))) (node (node (node (lf 1006706695) (lf 774698305040252944) (lf 1006706695) (lf 1006706695)) (node (lf 130853629116558) (lf 107764085456946) (lf 130853629116558) (lf 130853629116558)) (lf 66528037642281) (lf 3260741)) (node (node (lf 5301723147) (lf 9298113862040845713436) (lf 5301723147) (lf 5301723147)) (lf 8389140533) (lf 16040911055) (lf 3359103)) (node (node (lf 14429642899) (lf 954862082686713908) (lf 14429642899) (lf 14429642899)) (lf 130855776862350) (lf 66528440393833) (lf 963877533110681628)) (node (node (lf 1315106070263595048) (lf 9002893890470824935436) (lf 1315106070263595048) (lf 1315106070263595048)) (lf 14631469212) (lf 8657838145) (lf 10939269174))) (node (node (node (lf 22541666230281) (lf 92365419511832) (lf 22541666230281) (lf 22541666230281)) (node (lf 7852171315) (lf 129755660517446) (lf 7852171315) (lf 7852171315)) (lf 1925227) (lf 3293523)) (node (node (lf 79724190736521) (lf 837761893963087912) (lf 79724190736521) (lf 79724190736521)) (lf 1663171) (lf 140753663525096) (lf 89619861782544)) (node (node (lf 10537361547) (lf 131948912312374) (lf 10537361547) (lf 10537361547)) (lf 8929206032956583854226) (lf 8389615707) (lf 954855490918711336)) (node (node (lf 57727112241161) (lf 134150351650836) (lf 57727112241161) (lf 57727112241161)) (lf 1876131) (lf 3375377) (lf 981886984287633466)))) (node (node (node (node (lf 1138823) (lf 963883583041880142) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 129753781469226) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 7852564549) (lf 3260709)) (node (node (lf 11476787339) (lf 756690505747988508) (lf 11476787339) (lf 11476787339)) (lf 2031796) (lf 8389500973) (lf 3260771)) (node (node (lf 14161207443) (lf 927836086473244716) (lf 14161207443) (lf 14161207443)) (lf 1613961) (lf 68727597867109) (lf 107214061027352)) (node (node (lf 720662262378037388) (lf 1135043453861691456) (lf 720662262378037388) (lf 720662262378037388)) (lf 1761367) (lf 139105067245805) (lf 107213927219244))) (node (node (node (lf 106501) (lf 1117012567442522202) (lf 106501) (lf 106501)) (node (lf 15839109260) (lf 1622086) (lf 15839109260) (lf 15839109260)) (lf 6912794663) (lf 3424567)) (node (node (lf 95118293082253) (lf 85766202376220) (lf 95118293082253) (lf 95118293082253)) (lf 1126002723126591642) (lf 7584211047) (lf 3309941)) (node (node (lf 99516339626117) (lf 981879283209945132) (lf 99516339626117) (lf 99516339626117)) (lf 182526178574348) (lf 9298262528114529304756) (lf 136350381572120)) (node (node (lf 6509830173) (lf 134149546344456) (lf 6509830173) (lf 6509830173)) (lf 1558312547387064394) (lf 2056439) (lf 1135002774548742190))) (node (node (node (lf 4765048839) (lf 8855247882485865283600) (lf 4765048839) (lf 4765048839)) (node (lf 11289920815357093109778) (lf 9002902928456405270596) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 13282196226605860028456) (lf 3211591)) (node (node (lf 9731956871) (lf 9298239962830412316700) (lf 9731956871) (lf 9731956871)) (lf 3557138461) (lf 1974385) (lf 3506559)) (node (node (lf 18143619751945) (lf 1135006070465888308) (lf 18143619751945) (lf 18143619751945)) (lf 47834460741651) (lf 1693423836756623464) (lf 1080953531236483100)) (node (node (lf 1368103) (lf 115458116829196) (lf 1368103) (lf 1368103)) (lf 23623368801) (lf 141304157634800) (lf 117660831105078))) (node (node (node (lf 9731907719) (lf 1135001672419213336) (lf 9731907719) (lf 9731907719)) (node (lf 434197) (lf 129755928952906) (lf 434197) (lf 434197)) (lf 7181262891) (lf 3490135)) (node (node (lf 79724123619464) (lf 954855485616947240) (lf 79724123619464) (lf 79724123619464)) (lf 1026937276495052932) (lf 7852679251) (lf 107212047908880)) (node (node (lf 14698111123) (lf 1135009369000771642) (lf 14698111123) (lf 14698111123)) (lf 64327135158293) (lf 8255266907) (lf 107213658783784)) (node (node (lf 128104447402121) (lf 115458653700116) (lf 128104447402121) (lf 128104447402121)) (lf 1892515) (lf 3522833) (lf 1116994973108994106)))) (node (node (node (node (lf 1204363) (lf 1080977173353726030) (lf 1204363) (lf 1204363)) (node (lf 368683) (lf 129753781469226) (lf 368683) (lf 368683)) (lf 16443580645) (lf 3309863)) (node (node (lf 1155085) (lf 774704901438930972) (lf 1155085) (lf 1155085)) (lf 3959840811) (lf 139104396091621) (lf 3211625)) (node (node (lf 7748434236364146507923) (lf 837764095133827116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7181295691) (lf 68727329169461) (lf 107214866432024)) (node (node (lf 188431) (lf 91268592222216) (lf 188431) (lf 188431)) (lf 14430134471) (lf 17249050869) (lf 878300895061114926))) (node (node (node (lf 9463472261) (lf 136352529055840) (lf 9463472261) (lf 9463472261)) (node (lf 1360147563759878158) (lf 1720402) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 16040911047) (lf 3350935)) (node (node (lf 774698310208405636) (lf 8855274910680699322396) (lf 774698310208405636) (lf 774698310208405636)) (lf 8389140539) (lf 7449960495) (lf 3424633)) (node (node (lf 954862087519248530) (lf 9150666019036560490540) (lf 954862087519248530) (lf 954862087519248530)) (lf 1504245711217672206) (lf 7986667575) (lf 774708756574732316)) (node (node (lf 4362346513) (lf 7748398199865981878284) (lf 4362346513) (lf 4362346513)) (lf 14698569931) (lf 2105473) (lf 107214463828020))) (node (node (node (lf 11208351879) (lf 774704900767711256) (lf 11208351879) (lf 11208351879)) (node (lf 133603213598867) (lf 115461874925636) (lf 133603213598867) (lf 133603213598867)) (lf 136905372803301) (lf 3391821)) (node (node (lf 13892706443) (lf 6862963506918730334248) (lf 13892706443) (lf 13892706443)) (lf 175930450911264) (lf 1657395039200723048) (lf 734172510832263184)) (node (node (lf 1269787) (lf 1080962874132398132) (lf 1269787) (lf 1269787)) (lf 102158438020455122562727954) (lf 17249018101) (lf 774711505823563816)) (node (node (lf 127005338443943) (lf 91269397528596) (lf 127005338443943) (lf 127005338443943)) (lf 193522637217824) (lf 3285391) (lf 131952334995510))) (node (node (node (lf 11342520453) (lf 102258876825624) (lf 11342520453) (lf 11342520453)) (node (lf 12148170901) (lf 134154512400466) (lf 12148170901) (lf 12148170901)) (lf 15906726059) (lf 3473755)) (node (node (lf 1204243) (lf 954855486422417448) (lf 1204243) (lf 1204243)) (lf 12027736550504384708614) (lf 16577896691) (lf 981891930814890000)) (node (node (lf 1286173) (lf 9298276008120105762874) (lf 1286173) (lf 1286173)) (lf 16443416787) (lf 16980599003) (lf 783720904101576748)) (node (node (lf 32438747504683) (lf 97867675353126) (lf 32438747504683) (lf 32438747504683)) (lf 1990851) (lf 3326229) (lf 116561319460928))))) (node (node (node (node (node (lf 155659) (lf 13087014976) (lf 155659) (lf 155659)) (node (lf 96218878664843) (lf 127554489745446) (lf 96218878664843) (lf 96218878664843)) (lf 7315726437) (lf 3359007)) (node (node (lf 5033271307) (lf 136347495432216) (lf 5033271307) (lf 5033271307)) (lf 65424633258023) (lf 15772246187) (lf 3440993)) (node (node (lf 5570256915) (lf 783720897457799212) (lf 5570256915) (lf 5570256915)) (lf 8486466157489704943750) (lf 16577880243) (lf 1116982327450206224)) (node (node (lf 86322065875085) (lf 119853210615872) (lf 86322065875085) (lf 86322065875085)) (lf 1745093) (lf 16846250171) (lf 107213926957100))) (node (node (node (lf 7158066364012550996100) (lf 116561319559252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 108864805060676) (lf 7315234829) (lf 7315234829)) (lf 1099008067021611204) (lf 3440943)) (node (node (lf 3020136461) (lf 8855211860285916020764) (lf 3020136461) (lf 3020136461)) (lf 67623924949035) (lf 9298240007368016167084) (lf 3441009)) (node (node (lf 46731190542357) (lf 94564442964012) (lf 46731190542357) (lf 46731190542357)) (lf 1053962173196812426) (lf 139104664576181) (lf 117658683621400)) (node (node (lf 1269911) (lf 127552476479496) (lf 1269911) (lf 1269911)) (lf 1108003719927611542) (lf 1007735) (lf 927848737299611694))) (node (node (node (lf 13221666949) (lf 1135043458626453624) (lf 13221666949) (lf 13221666949)) (node (lf 96218677297294) (lf 134154512400466) (lf 96218677297294) (lf 96218677297294)) (lf 9076870068535266164902) (lf 3522881)) (node (node (lf 1140973579) (lf 1080949679992602652) (lf 1140973579) (lf 1140973579)) (lf 8389091357) (lf 16175194287) (lf 3219847)) (node (node (lf 3691192343) (lf 1080959575597252654) (lf 3691192343) (lf 3691192343)) (lf 130855776895174) (lf 16577781975) (lf 878304192388087836)) (node (node (lf 1368227) (lf 127552744914956) (lf 1368227) (lf 1368227)) (lf 16980336797) (lf 8658034753) (lf 1080962877555081268))) (node (node (node (lf 7305658333200028598407) (lf 774711497837576216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 111063962566726) (lf 1482805) (lf 1482805)) (lf 16175145129) (lf 3490127)) (node (node (lf 1187857) (lf 8855211866882985787432) (lf 1187857) (lf 1187857)) (lf 680003) (lf 132507124990184) (lf 878297594512916496)) (node (node (lf 6107127819) (lf 6442975286) (lf 6107127819) (lf 6107127819)) (lf 8929206034056162730178) (lf 2105593) (lf 92369916002344)) (node (node (lf 1384489) (lf 115458653700116) (lf 1384489) (lf 1384489)) (lf 1925349) (lf 3293449) (lf 107214866481210)))) (node (node (node (node (lf 1204357) (lf 136352529055808) (lf 1204357) (lf 1204357)) (node (lf 102816082649227) (lf 134151559610406) (lf 102816082649227) (lf 102816082649227)) (lf 7852630117) (lf 3522847)) (node (node (lf 10403029131) (lf 6862945485923151052828) (lf 10403029131) (lf 10403029131)) (lf 16711590057) (lf 68727060930605) (lf 3539297)) (node (node (lf 12013707411) (lf 810742497369554988) (lf 12013707411) (lf 12013707411)) (lf 1630345) (lf 9224480056519836713138) (lf 94568939094040)) (node (node (lf 10805813397) (lf 138546787385408) (lf 10805813397) (lf 10805813397)) (lf 14295802005) (lf 8658067573) (lf 981879287706239020))) (node (node (node (lf 73733) (lf 1117010368419266646) (lf 73733) (lf 73733)) (node (lf 129753983303820) (lf 127556503011396) (lf 129753983303820) (lf 129753983303820)) (lf 7047274535) (lf 3227955)) (node (node (lf 95118293049483) (lf 6862999529118679597084) (lf 95118293049483) (lf 95118293049483)) (lf 137451504287914) (lf 1135039063399366828) (lf 3539313)) (node (node (lf 83418980840616371454885892) (lf 927836087681400876) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7315431437) (lf 139104664330421) (lf 13087014936)) (node (node (lf 1318945) (lf 115457848393736) (lf 1318945) (lf 1318945)) (lf 16644751572) (lf 2105595) (lf 107214061436974))) (node (node (node (lf 1543577607) (lf 774698307187736592) (lf 1543577607) (lf 1543577607)) (node (lf 1071952929991475342) (lf 108863597101106) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 13282160193960349040680) (lf 3293509)) (node (node (lf 5301723143) (lf 1080949679992864796) (lf 5301723143) (lf 5301723143)) (lf 4362444829) (lf 16040911023) (lf 3383707)) (node (node (lf 14429642887) (lf 98962489475124) (lf 14429642887) (lf 14429642887)) (lf 1071970524325265550) (lf 70926621122665) (lf 981891931620196380)) (node (node (lf 1315106069726691332) (lf 111060070252556) (lf 1315106069726691332) (lf 1315106069726691332)) (lf 16913219740) (lf 17249050873) (lf 13086752822))) (node (node (node (lf 9740061023700435124228) (lf 1134999473395925016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3557187605) (lf 134153707094086) (lf 3557187605) (lf 3557187605)) (lf 7315742795) (lf 3359063)) (node (node (lf 88520417976457) (lf 7822257249148155150376) (lf 88520417976457) (lf 88520417976457)) (lf 1728707) (lf 1990771) (lf 107212047826960)) (node (node (lf 12550643867) (lf 102261024358458) (lf 12550643867) (lf 12550643867)) (lf 1744981) (lf 8389615675) (lf 954870334661230632)) (node (node (lf 7046766601) (lf 9002812830075578630164) (lf 7046766601) (lf 7046766601)) (lf 1925351) (lf 3440913) (lf 102265520914490)))) (node (node (node (node (lf 1204359) (lf 981897981551394894) (lf 1204359) (lf 1204359)) (node (lf 8633913990596238000266) (lf 107763548586026) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 958565) (lf 3309861)) (node (node (lf 11476885643) (lf 8855193845887406506012) (lf 11476885643) (lf 11476885643)) (lf 2031784) (lf 139104396091627) (lf 3309923)) (node (node (lf 12013756563) (lf 981879282806997036) (lf 12013756563) (lf 12013756563)) (lf 1908873) (lf 68727597867093) (lf 107214463729688)) (node (node (lf 270351) (lf 1117024657037197408) (lf 270351) (lf 270351)) (lf 65426781003847) (lf 16980599029) (lf 1080958479508570156))) (node (node (node (lf 172037) (lf 1135026965952036954) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 127556637229126) (lf 1433647) (lf 1433647)) (lf 16040927463) (lf 3473719)) (node (node (lf 95118293049477) (lf 1134992876326273052) (lf 95118293049477) (lf 95118293049477)) (lf 4362559541) (lf 7584211023) (lf 3252619)) (node (node (lf 117110136348821) (lf 1080958476085887020) (lf 117110136348821) (lf 117110136348821)) (lf 182526178525196) (lf 2023543) (lf 136352529055768)) (node (node (lf 2214797329) (lf 7231790286609372577804) (lf 2214797329) (lf 2214797329)) (lf 1558295504352788506) (lf 2056431) (lf 1135014320159031342))) (node (node (node (lf 9597689991) (lf 954842291477331984) (lf 9597689991) (lf 9597689991)) (node (lf 102816485367955) (lf 111063828348996) (lf 102816485367955) (lf 102816485367955)) (lf 136905372803303) (lf 3293511)) (node (node (lf 11745239183) (lf 9298275991627431346204) (lf 11745239183) (lf 11745239183)) (lf 8389042221) (lf 13577380161132323242088) (lf 3539327)) (node (node (lf 1261025489527685140) (lf 8855364995867386429492) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 63228026216531) (lf 16712130805) (lf 1116999920441557020)) (node (node (lf 30239724216359) (lf 127552744914956) (lf 30239724216359) (lf 30239724216359)) (lf 23623114784) (lf 3162371) (lf 119859854393398))) (node (node (node (lf 11342520455) (lf 98960341893144) (lf 11342520455) (lf 11342520455)) (node (lf 958517) (lf 134153975529546) (lf 958517) (lf 958517)) (lf 16040960235) (lf 3539287)) (node (node (lf 87970662170764) (lf 92365419708456) (lf 87970662170764) (lf 87970662170764)) (lf 1630279) (lf 7852679219) (lf 927831143100301328)) (node (node (lf 12550627467) (lf 1080966172667281466) (lf 12550627467) (lf 12550627467)) (lf 64327135043605) (lf 8255135803) (lf 1080956280485314600)) (node (node (lf 15637749897) (lf 127553281785876) (lf 15637749897) (lf 15637749897)) (lf 1990891) (lf 3178773) (lf 1135009371618508858)))) (node (node (node (node (lf 1335435) (lf 1117005970372755534) (lf 1335435) (lf 1335435)) (node (lf 3020251149) (lf 134151828045866) (lf 3020251149) (lf 3020251149)) (lf 15638241477) (lf 3162411)) (node (node (lf 1140957189) (lf 6862963500321660567580) (lf 1140957189) (lf 1140957189)) (lf 8254873651) (lf 132507057823917) (lf 3309929)) (node (node (lf 1220629) (lf 8855274919476792344620) (lf 1220629) (lf 1220629)) (lf 7181393995) (lf 112434676557187077582389300) (lf 10939269144)) (node (node (lf 1288047087359016974) (lf 93467615510536) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 16577650899) (lf 17249050861) (lf 107214061092910))) (node (node (node (lf 10000343173) (lf 138549404860512) (lf 10000343173) (lf 10000343173)) (node (lf 1360147563759845390) (lf 1900648) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 16040911015) (lf 3375425)) (node (node (lf 774704907479523466) (lf 9150422815860589019164) (lf 774704907479523466) (lf 774704907479523466)) (lf 3959857197) (lf 7449731119) (lf 3449251)) (node (node (lf 954862087049461892) (lf 9298276000423524368428) (lf 954862087049461892) (lf 954862087049461892)) (lf 1504262753983479822) (lf 16712130803) (lf 783715955829489692)) (node (node (lf 6509830161) (lf 8560054939110678544396) (lf 6509830161) (lf 6509830161)) (lf 16846119115) (lf 8658067577) (lf 927848737702264884))) (node (node (node (lf 13355835527) (lf 837755296490422296) (lf 13355835527) (lf 13355835527)) (node (lf 837768498751226002) (lf 127556503011396) (lf 837768498751226002) (lf 837768498751226002)) (lf 16175145189) (lf 3457357)) (node (node (lf 11745222791) (lf 774711499179786280) (lf 11745222791) (lf 11745222791)) (lf 1597507) (lf 132507192107241) (lf 878287698908119056)) (node (node (lf 3959660571) (lf 1116991671688233012) (lf 3959660571) (lf 3959660571)) (lf 102158438020456222074355730) (lf 16712114409) (lf 878297596123529256)) (node (node (lf 1035923583082487970) (lf 91269397528596) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 843877) (lf 3293443) (lf 131954482479158))) (node (node (node (lf 11342585993) (lf 102261024309272) (lf 11342585993) (lf 11342585993)) (node (lf 16443154611) (lf 134155988795496) (lf 16443154611) (lf 16443154611)) (lf 16040943819) (lf 3490139)) (node (node (lf 1812111379) (lf 9298113868637915480104) (lf 1812111379) (lf 1812111379)) (lf 14430101703) (lf 16846332147) (lf 89619862126608)) (node (node (lf 15944730714125) (lf 113256140750912) (lf 15944730714125) (lf 15944730714125)) (lf 14295916693) (lf 16980598971) (lf 810742501865848876)) (node (node (lf 58827026554891) (lf 107763280150566) (lf 58827026554891) (lf 58827026554891)) (lf 1990819) (lf 3375385) (lf 117660831105088))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 131952334995520) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 129204361732267) (lf 134151559610406) (lf 129204361732267) (lf 129204361732267)) (lf 7852597349) (lf 3440927)) (node (node (lf 5033385995) (lf 138546787123224) (lf 5033385995) (lf 5033385995)) (lf 1396180759362289702) (lf 1941613) (lf 3473761)) (node (node (lf 5570453523) (lf 783720899605282860) (lf 5570453523) (lf 5570453523)) (lf 1630405) (lf 16846315731) (lf 1134996725959720976)) (node (node (lf 10537361557) (lf 1080983764853276736) (lf 10537361557) (lf 10537361557)) (lf 2007253) (lf 16846119099) (lf 927836092177694764))) (node (node (node (lf 1089541) (lf 981902379597906006) (lf 1089541) (lf 1089541)) (node (lf 130303739125901) (lf 111063828348996) (lf 130303739125901) (lf 130303739125901)) (lf 7449944167) (lf 3457327)) (node (node (lf 80999653353768227677749252) (lf 9150359765465805717532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 102816351084699) (lf 1080994218402152620) (lf 3457393)) (node (node (lf 46732801155093) (lf 1080958476085624876) (lf 46732801155093) (lf 46732801155093)) (lf 7315480645) (lf 139104933028069) (lf 117660831105048)) (node (node (lf 1269903) (lf 134149546344456) (lf 1269903) (lf 1269903)) (lf 1761493) (lf 1007727) (lf 963877534318641198))) (node (node (node (lf 882786900221427845) (lf 79169132363792) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 130853629149350) (lf 134155988795496) (lf 130853629149350) (lf 130853629149350)) (lf 1908841) (lf 3547567)) (node (node (lf 3154255887) (lf 1116978477548437532) (lf 3154255887) (lf 3154255887)) (lf 4362510381) (lf 16040943823) (lf 3391869)) (node (node (lf 5838675991) (lf 98960341909556) (lf 5838675991) (lf 5838675991)) (lf 113813011087502) (lf 1117028513516142806) (lf 89620667170844)) (node (node (lf 1400995) (lf 129751768203276) (lf 1400995) (lf 1400995)) (lf 16980287645) (lf 8657969249) (lf 1135014320561684532))) (node (node (node (lf 1122313) (lf 92363272028184) (lf 1122313) (lf 1122313)) (node (lf 434227) (lf 115462009143366) (lf 434227) (lf 434227)) (lf 16712016041) (lf 3162451)) (node (node (lf 1224996691971784716) (lf 92363272142888) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 1614019) (lf 140753663541484) (lf 810737552788455440)) (node (node (lf 6107389979) (lf 131948912050230) (lf 6107389979) (lf 6107389979)) (lf 8043744303020015894674) (lf 2040041) (lf 107213658521640)) (node (node (lf 2751782921) (lf 127553281785876) (lf 2751782921) (lf 2751782921)) (lf 1990885) (lf 3326217) (lf 927843788759089210)))) (node (node (node (node (lf 1335429) (lf 138549404860480) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 1392682) (lf 129205167055019) (lf 129205167055019)) (lf 7315693637) (lf 3178789)) (node (node (lf 11476770955) (lf 756690503600504860) (lf 11476770955) (lf 11476770955)) (lf 1474728) (lf 7584194605) (lf 3162467)) (node (node (lf 14161191059) (lf 9297969755648862617644) (lf 14161191059) (lf 14161191059)) (lf 15637995657) (lf 2007157) (lf 107213926793240)) (node (node (lf 10805813389) (lf 1117024657037197376) (lf 10805813389) (lf 10805813389)) (lf 16443416773) (lf 8389566573) (lf 981891932693938220))) (node (node (node (lf 4630585349) (lf 119859854442586) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303820) (lf 129755526299716) (lf 129753983303820) (lf 129753983303820)) (lf 7449927751) (lf 3277107)) (node (node (lf 86321394720901) (lf 810733699129049116) (lf 86321394720901) (lf 86321394720901)) (lf 137451504287898) (lf 1957999) (lf 3178869)) (node (node (lf 99516339626131) (lf 963864884700430380) (lf 99516339626131) (lf 99516339626131)) (lf 182526178574404) (lf 9298276040563618513108) (lf 131952334995480)) (node (node (lf 2214830105) (lf 127552476479496) (lf 2214830105) (lf 2214830105)) (lf 1794139) (lf 2105591) (lf 1080959579020197934))) (node (node (node (lf 2617319431) (lf 810727102059282448) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 127555295051826) (lf 1466419) (lf 1466419)) (lf 13282196222757368004648) (lf 3342661)) (node (node (lf 5301985295) (lf 1134992876326617116) (lf 5301985295) (lf 5301985295)) (lf 8389140525) (lf 16040714415) (lf 3408255)) (node (node (lf 117657878806662) (lf 1080962874132135988) (lf 117657878806662) (lf 117657878806662)) (lf 1728595) (lf 13872528070710259515496) (lf 89620667432988)) (node (node (lf 1315106070263562244) (lf 8707773006888699510796) (lf 1315106070263562244) (lf 1315106070263562244)) (lf 138553096568988) (lf 17249050865) (lf 113262784528438))) (node (node (node (lf 9740061028098481635332) (lf 94562295316504) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7852171315) (lf 115462277578826) (lf 7852171315) (lf 7852171315)) (lf 7315742763) (lf 3424599)) (node (node (lf 720655664502898824) (lf 837761896110571560) (lf 720655664502898824) (lf 720655664502898824)) (lf 1613893) (lf 7986913395) (lf 837759150552727568)) (node (node (lf 14698127515) (lf 1080966172667019322) (lf 14698127515) (lf 14698127515)) (lf 64327135158341) (lf 8255332443) (lf 963877533915988008)) (node (node (lf 11342766217) (lf 107762072190996) (lf 11342766217) (lf 11342766217)) (lf 1990887) (lf 3457297) (lf 107214866743354)))) (node (node (node (node (lf 1335431) (lf 113260637192270) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 8707773023381373927466) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 827461) (lf 3326245)) (node (node (lf 13624369291) (lf 9297915703657241051164) (lf 13624369291) (lf 13624369291)) (lf 16644473000) (lf 132507057873069) (lf 3342691)) (node (node (lf 14161240211) (lf 94564442882092) (lf 14161240211) (lf 14161240211)) (lf 127556637982856) (lf 66528305913909) (lf 13086670872)) (node (node (lf 221207) (lf 81372987424776) (lf 221207) (lf 221207)) (lf 1540295949585891350) (lf 16980599021) (lf 1116987276527599660))) (node (node (node (lf 4630683653) (lf 131952334995552) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 1654858) (lf 61026049777679) (lf 61026049777679)) (lf 16577798375) (lf 3506487)) (node (node (lf 6346382602072256233604) (lf 837755296893321244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4362559533) (lf 7584210991) (lf 3375481)) (node (node (lf 117110136283269) (lf 1116987273641721900) (lf 117110136283269) (lf 117110136283269)) (lf 61028197556295) (lf 8121147479) (lf 138551552344088)) (node (node (lf 4362346521) (lf 6272640659568023879692) (lf 4362346521) (lf 4362346521)) (lf 1558312547387064346) (lf 2023663) (lf 837768497676632116))) (node (node (node (lf 10134560903) (lf 79171280175120) (lf 10134560903) (lf 10134560903)) (node (lf 133603213615283) (lf 7748542345840383574084) (lf 133603213615283) (lf 133603213615283)) (lf 16175145191) (lf 3342663)) (node (node (lf 13892722831) (lf 6420241649148895789096) (lf 13892722831) (lf 13892722831)) (lf 8389042205) (lf 13577380161132323242088) (lf 89619861536784)) (node (node (lf 1261025489527685128) (lf 954862083492184116) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 50033618214931) (lf 16712130793) (lf 1134996726765027356)) (node (node (lf 10847144907794660253702) (lf 129751768203276) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 193522637217824) (lf 3187075) (lf 10939531318))) (node (node (node (lf 92918464454789) (lf 98962489376792) (lf 92918464454789) (lf 92918464454789)) (node (lf 7852171285) (lf 9003074068540780544074) (lf 7852171285) (lf 7852171285)) (lf 16846266603) (lf 3359067)) (node (node (lf 87970662170760) (lf 1080956277062369320) (lf 87970662170760) (lf 87970662170760)) (lf 56630687948871) (lf 7986896979) (lf 963877532305375248)) (node (node (lf 14698111115) (lf 1135009369001033786) (lf 14698111115) (lf 14698111115)) (lf 1745107) (lf 16980599027) (lf 1080971124227833896)) (node (node (lf 127554691580040) (lf 134150351650836) (lf 127554691580040) (lf 127554691580040)) (lf 1925315) (lf 3277077) (lf 113260637044800)))) (node (node (node (node (lf 1597579) (lf 1135020368882270286) (lf 1597579) (lf 1597579)) (node (lf 7315234859) (lf 1458226) (lf 7315234859) (lf 7315234859)) (lf 16443613413) (lf 3244331)) (node (node (lf 1946296333) (lf 774704902110019612) (lf 1946296333) (lf 1946296333)) (lf 3959775259) (lf 139104396091565) (lf 3342697)) (node (node (lf 15944596496403) (lf 9150422824656682041388) (lf 15944596496403) (lf 15944596496403)) (lf 1053962173398212802) (lf 112434528969722038816768052) (lf 13086752792)) (node (node (lf 1319067) (lf 107761266884616) (lf 1319067) (lf 1319067)) (lf 16577650887) (lf 16980549869) (lf 837765199141748782))) (node (node (node (lf 13221568645) (lf 138551552344160) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 1933420) (lf 96218744414351) (lf 96218744414351)) (lf 16577781959) (lf 3440961)) (node (node (lf 774704907278172292) (lf 9297996768450533867548) (lf 774704907278172292) (lf 774704907278172292)) (lf 3959857181) (lf 16175194347) (lf 3506553)) (node (node (lf 954862087519248516) (lf 810743594733699118) (lf 954862087519248516) (lf 954862087519248516)) (lf 1504262753983447054) (lf 16712130791) (lf 878300893853155356)) (node (node (lf 6510092321) (lf 9002776796880513089548) (lf 6510092321) (lf 6510092321)) (lf 1126020317460381850) (lf 8658067553) (lf 981891933230809140))) (node (node (node (lf 11208417415) (lf 85766202163224) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376486105250) (lf 129755526299716) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 15638241449) (lf 3359055)) (node (node (lf 13892706439) (lf 7600833269868454576168) (lf 13892706439) (lf 13892706439)) (lf 565315) (lf 141303419347177) (lf 756694357259911184)) (node (node (lf 6107144219) (lf 1135006070466150452) (lf 6107144219) (lf 6107144219)) (lf 133605361377491) (lf 16712114409) (lf 107213658439720)) (node (node (lf 8486285992611741450374) (lf 93468420816916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 942181) (lf 3482023) (lf 136352529055798))) (node (node (node (lf 756683911430455428) (lf 1135009369000722456) (lf 756683911430455428) (lf 756683911430455428)) (lf 16443154581) (lf 16040943787) (lf 3318163)) (node (node (lf 3422724115) (lf 9298122875837170237480) (lf 3422724115) (lf 3422724115)) (lf 13893165191) (lf 16443662547) (lf 107212048171024)) (node (node (lf 1946378261) (lf 1080977167783411776) (lf 1946378261) (lf 1946378261)) (lf 14295916741) (lf 16846315739) (lf 94568939175980)) (node (node (lf 10994736874783114616842) (lf 108862791794726) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1597603) (lf 3424537) (lf 119857706909760))))) (node (node (node (node (node (lf 1106053) (lf 131954482479168) (lf 1106053) (lf 1106053)) (node (lf 102815948431499) (lf 107763280150566) (lf 102815948431499) (lf 102815948431499)) (lf 7047258181) (lf 3473695)) (node (node (lf 5033517067) (lf 131948912312344) (lf 5033517067) (lf 5033517067)) (lf 1396180759362289686) (lf 8389501035) (lf 3490145)) (node (node (lf 10134659219) (lf 6862999537914772619308) (lf 10134659219) (lf 10134659219)) (lf 15637995717) (lf 16846315699) (lf 107212852920344)) (node (node (lf 10537361549) (lf 131948912312384) (lf 10537361549) (lf 10537361549)) (lf 1745045) (lf 2072701) (lf 927848737165393964))) (node (node (node (lf 872488965) (lf 117660831187030) (lf 872488965) (lf 872488965)) (node (lf 11611226252) (lf 1605700) (lf 11611226252) (lf 11611226252)) (lf 7986815079) (lf 3506479)) (node (node (lf 86321394720907) (lf 9297933718055750565916) (lf 86321394720907) (lf 86321394720907)) (lf 138001260109995) (lf 1135039063399415980) (lf 3482023)) (node (node (lf 83417800140907063963435012) (lf 1116987273641459756) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 5033730061) (lf 139104933028021) (lf 119859854393368)) (node (node (lf 1237135) (lf 97865662087176) (lf 1237135) (lf 1237135)) (lf 2040023) (lf 974959) (lf 981891932828155950))) (node (node (node (lf 1105927) (lf 79171279847440) (lf 1105927) (lf 1105927)) (node (lf 130853629149326) (lf 134156257230956) (lf 130853629149326) (lf 130853629149326)) (lf 66528037642343) (lf 3178821)) (node (node (lf 5301739535) (lf 1134992876326354972) (lf 5301739535) (lf 5301739535)) (lf 4362510365) (lf 16040943791) (lf 3416479)) (node (node (lf 5838921751) (lf 837768491032854580) (lf 5838921751) (lf 5838921751)) (lf 130855776895118) (lf 2039929) (lf 107212853215260)) (node (node (lf 1466531) (lf 107761535320076) (lf 1466531) (lf 1466531)) (lf 16913219796) (lf 8657969217) (lf 102265520603190))) (node (node (node (lf 13745036271623) (lf 954855485616750616) (lf 13745036271623) (lf 13745036271623)) (node (lf 3557187605) (lf 127556637229126) (lf 3557187605) (lf 3557187605)) (lf 9150666052579048063144) (lf 3277139)) (node (node (lf 1224996691971784712) (lf 92365419626536) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 1630403) (lf 140753663541480) (lf 878300893047848976)) (node (node (lf 10537361555) (lf 138546787123254) (lf 10537361555) (lf 10537361555)) (lf 8929188018558074372242) (lf 2056315) (lf 927848736896958504)) (node (node (lf 7046766631) (lf 129752305074196) (lf 7046766631) (lf 7046766631)) (lf 1876163) (lf 3293453) (lf 963877535123947578)))) (node (node (node (node (lf 1597573) (lf 138551552344128) (lf 1597573) (lf 1597573)) (node (lf 8633913991695816810658) (lf 127554758180906) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 893029) (lf 3195173)) (node (node (lf 13624254603) (lf 7822176177757792567324) (lf 13624254603) (lf 13624254603)) (lf 16644473000) (lf 8389501029) (lf 3195235)) (node (node (lf 12013723795) (lf 94562295398444) (lf 12013723795) (lf 12013723795)) (lf 1908933) (lf 68727597867123) (lf 95668450738200)) (node (node (lf 10537312397) (lf 1135039055815114816) (lf 10537312397) (lf 10537312397)) (lf 14295802005) (lf 14020102025499227619436) (lf 94568939520044))) (node (node (node (lf 1409392645) (lf 1080983770423492698) (lf 1409392645) (lf 1409392645)) (node (lf 129753983303820) (lf 134153572876356) (lf 129753983303820) (lf 129753983303820)) (lf 7986798663) (lf 3359031)) (node (node (lf 95117487743109) (lf 9297969746852769595420) (lf 95117487743109) (lf 95117487743109)) (lf 137451504222362) (lf 7584211051) (lf 3277173)) (node (node (lf 117110136283283) (lf 9298122878036193493036) (lf 117110136283283) (lf 117110136283283)) (lf 182523896823820) (lf 9150688575524852891828) (lf 131954482479128)) (node (node (lf 4362346525) (lf 129751499767816) (lf 4362346525) (lf 4362346525)) (lf 67626072694811) (lf 2105583) (lf 1080971124630487086))) (node (node (node (lf 4764803079) (lf 810727104206766096) (lf 4764803079) (lf 4764803079)) (node (lf 11289920813158069854226) (lf 7453376426261984362564) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 13282196226605860044840) (lf 3162439)) (node (node (lf 9731956875) (lf 9150666010240467468316) (lf 9731956875) (lf 9731956875)) (lf 8389140509) (lf 8855513644349823500462) (lf 3473791)) (node (node (lf 13745439023113) (lf 1116991671687970868) (lf 13745439023113) (lf 13745439023113)) (lf 50033618231379) (lf 1693423836756623476) (lf 107212853477404)) (node (node (lf 1315106070263595012) (lf 9002920912068589207564) (lf 1315106070263595012) (lf 1315106070263595012)) (lf 16913170588) (lf 17249018097) (lf 116561319460918))) (node (node (node (lf 92918464454791) (lf 94564442800152) (lf 92918464454791) (lf 92918464454791)) (node (lf 64324987412501) (lf 127556905664586) (lf 64324987412501) (lf 64324987412501)) (lf 8255266891) (lf 3473751)) (node (node (lf 720655664502898824) (lf 9297996775047603634216) (lf 720655664502898824) (lf 720655664502898824)) (lf 11953940565910645915652) (lf 8255348851) (lf 89619861864464)) (node (node (lf 12550627475) (lf 1116994970222854202) (lf 12550627475) (lf 12550627475)) (lf 46734814781461) (lf 8255332411) (lf 981891932425502760)) (node (node (lf 15637749927) (lf 111060607123476) (lf 15637749927) (lf 15637749927)) (lf 1892547) (lf 3490065) (lf 1080966176089964602)))) (node (node (node (node (lf 1597575) (lf 113262784675918) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 115460130095146) (lf 1417261) (lf 1417261)) (lf 15906709733) (lf 3162407)) (node (node (lf 13624500363) (lf 6641602571436743295004) (lf 13624500363) (lf 13624500363)) (lf 1531963) (lf 139104127639725) (lf 3178857)) (node (node (lf 14161436819) (lf 1135001672419295276) (lf 14161436819) (lf 14161436819)) (lf 6107553867) (lf 68727329300565) (lf 102265520603160)) (node (node (lf 221199) (lf 81372987424776) (lf 221199) (lf 221199)) (lf 1540295949585793046) (lf 141304224719085) (lf 1135001675037114412))) (node (node (node (lf 565253) (lf 131954482479200) (lf 565253) (lf 565253)) (node (lf 1360112928808026126) (lf 129755928952906) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 15638257831) (lf 3522871)) (node (node (lf 702640716170477700) (lf 837755299040804892) (lf 702640716170477700) (lf 702640716170477700)) (lf 4362559517) (lf 7449960527) (lf 3408249)) (node (node (lf 954848892909928580) (lf 1135001672419639340) (lf 954848892909928580) (lf 954848892909928580)) (lf 1504262753983479878) (lf 8121147447) (lf 878294296783290396)) (node (node (lf 6509830169) (lf 7231889365801174908940) (lf 6509830169) (lf 6509830169)) (lf 1558312547386998810) (lf 140754267586798) (lf 98966985769012))) (node (node (node (lf 11208302727) (lf 756690501989793816) (lf 11208302727) (lf 11208302727)) (node (lf 133602810945683) (lf 9002920942854914785348) (lf 133602810945683) (lf 133602810945683)) (lf 15638257833) (lf 3375437)) (node (node (lf 11745222795) (lf 774711498508697640) (lf 11745222795) (lf 11745222795)) (lf 8388976669) (lf 1657395039200723052) (lf 107212047581200)) (node (node (lf 1261025489527668744) (lf 8855419039062914973748) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 102158438002440724053245970) (lf 2040055) (lf 1135014318951071772)) (node (node (lf 96218610196615) (lf 9003074034455920082956) (lf 96218610196615) (lf 96218610196615)) (lf 193522637217824) (lf 3219847) (lf 13087014966))) (node (node (node (lf 9731907717) (lf 1080962874132037656) (lf 9731907717) (lf 9731907717)) (node (lf 7852171285) (lf 127557442535506) (lf 7852171285) (lf 7852171285)) (lf 15906726091) (lf 3391835)) (node (node (lf 87970662154376) (lf 1134999473396121640) (lf 87970662154376) (lf 87970662154376)) (lf 12027736546106338197510) (lf 7718199347) (lf 981874338628845584)) (node (node (lf 14698373275) (lf 9298239979323086733370) (lf 14698373275) (lf 14698373275)) (lf 14295916741) (lf 16980599019) (lf 1135014319756378152)) (node (node (lf 1400875) (lf 93469628776486) (lf 1400875) (lf 1400875)) (lf 1925283) (lf 3293461) (lf 113262784528448)))) (node (node (node (node (lf 1335443) (lf 963886881576763476) (lf 1335443) (lf 1335443)) (node (lf 368653) (lf 127555295051826) (lf 368653) (lf 368653)) (lf 15906676933) (lf 3260715)) (node (node (lf 3020038157) (lf 7895981168451274506268) (lf 3020038157) (lf 3020038157)) (lf 8254873643) (lf 139104127590573) (lf 3285391)) (node (node (lf 46730922074131) (lf 927836086473326636) (lf 46730922074131) (lf 46730922074131)) (lf 981897982089117834) (lf 112434676543674628493180980) (lf 113262784528408)) (node (node (lf 1319063) (lf 111059801817096) (lf 1319063) (lf 1319063)) (lf 14430036119) (lf 1153060609606975724) (lf 95668450885678))) (node (node (node (lf 10000375941) (lf 1117024659922944112) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 1998964) (lf 131403384971431) (lf 131403384971431)) (lf 16577781927) (lf 3473729)) (node (node (lf 774704907479523460) (lf 954848888547180572) (lf 774704907479523460) (lf 774704907479523460)) (lf 3959791645) (lf 16175194343) (lf 3539321)) (node (node (lf 1237015) (lf 810743596881182766) (lf 1237015) (lf 1237015)) (lf 131405532717255) (lf 16712130775) (lf 107212853133340)) (node (node (lf 10805813393) (lf 107761535320076) (lf 10805813393) (lf 10805813393)) (lf 16980336853) (lf 8658034801) (lf 98966986031156))) (node (node (node (lf 13355901063) (lf 85768349646872) (lf 13355901063) (lf 13355901063)) (node (lf 1089970077883973778) (lf 9003056050843736145988) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 16712081641) (lf 3408207)) (node (node (lf 13892968591) (lf 8043555127638289121320) (lf 13892968591) (lf 13892968591)) (lf 581699) (lf 1153054011731837160) (lf 774708755769425936)) (node (node (lf 6107127827) (lf 1135009369000722486) (lf 6107127827) (lf 6107127827)) (lf 133605092909203) (lf 2040053) (lf 837761900606865448)) (node (node (lf 1035920284480454790) (lf 107762072190996) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 13060808272824844976194) (lf 3383707) (lf 138551552344118))) (node (node (node (lf 1138699) (lf 6442975256) (lf 1138699) (lf 1138699)) (lf 134152566751380) (lf 16846250187) (lf 3375457)) (node (node (lf 5570207763) (lf 1080956277062631464) (lf 5570207763) (lf 5570207763)) (lf 15503909063) (lf 16443662515) (lf 1080953530431176720)) (node (node (lf 1946329101) (lf 1080980466318344256) (lf 1946329101) (lf 1946329101)) (lf 14295916693) (lf 16846315707) (lf 837764099630121004)) (node (node (lf 10994736881380184383498) (lf 1359910) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 8929278100447367282850) (lf 3490073) (lf 119859854393408))))))
set_option maxRecDepth 524288 in
private def p17815 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c9c26b4b338bde1902598c0d3048d2cbe3438626963f034c58f4b2d8d4a1362595c08f01792ca632186aa964f2c8c1ec4b258bfe1902591c6870d512c860698201163f130c1234aed899a091a564c4bb047517e62fc860a84570264242822a876b15a41da40558c961822029c05300aa06a2551c0050c112a6e20b84669533066c34945f181ca135c2f886aa952313041a446d3802201f2368c4110a391b3e20b8af88d9b15a455a46cb8b7a0f62363c36d13bd1b1606b82428d83130c1224653807e194a28ac4110a291aee01f8a988d4f070c57643d58b820f52344c02d159107f623881fc8cfb00cc548467b88262a6a322c03515450be616f82f886af0b8c1ab42f785be0bda1adc2e306b5181632286048c87191432146378c8a18da2f8c6450be1066e344819a8cc71a2433146398d1219ea2f7c6890bdd17fe34485fe8c2b18e430a45e58c721792002c67d0009179e33e85e68cd319f433446a58d4e1a92330c6a70cc1189635386248cdb1aec33646af8d8e1b1233bc6c70ced196636386588d231b2c34845db8d96176a33ac6cb0ce919ae365866a8cbb1b2c32e462f8d9618ba34fc69f0d5d1a36360868c8ba71b042e946658d8219922d4c6cf0b511b2636985a88d2b1b342d446938da216a2348c6c90b510f7e34883de8d1f1a3c1ef468d8d1a0f7a305c69507bd182634983de833718240cd46078c0e066a302c60b0335180e302819a8bb7180c0cd40058bb600122e9c5d300091a5e2058696871f010c1c782f086b30b8c1ac4b0b85ca2c2a580c1bd16012b9e0e18ae694fb0b9453e4ae3838a2b8a578c2eb15e12c260dd83d6955317245544ac788e22b1a55dc2e915752ace1748ab294bb0ba452e46c385be1b0a54bc041152d08460e28210841f071410742f185ca0bc218fc2e9063d0c76174831c9507071c541436385d60d8a0efc1c303bd076e0e181da83c3070c0f04213838a084a12dc1c704b5097e0e3825e86cb0bac1b24261838e098212ec1c704b908560e2821486070b9c181432185d20c82191c2e906450da6175836895e70b9c5844ad3838a2b4a1fec3fd15e52a960e38aa489d3070c2744b1d8986139a02cc0f500b2077258dc15316331a0c2fec6bb0bf9036e12180db01a601f258bc03505dd2c560958ac505dd2c4e31a86718d1219c2318c6bb0c612c4626184e08a3b1474587c2ef0c961ac2586c5f70d612c2e20f82f0961301842208302960f071c2bd857504c12c1606d80d700450bbe16e82ee96070fbc00b81dc960317241ea436785d60d9a57fc0d30d652bf62bd82aa95f712fc25e83fe8a9b17041ea854d0ecb1a0c35cc6bb0d711d860d883d48e6f1cdc3b282b70ec123ae15b88ea95f310dc23349cf864a0cac4e74af785ba00d40948ac505dd0d9e2848366923b247446288bb056a229257ac5cd093a167a521ca2f13d20dbc5214367822e0d9a571c2e909060ffa48ecae3124e0adc48e4af387de005c0ef4af1821a0da2577c00f002e01f2576cae515cd2bae01d813715d3004c03e4ae780ae077a572c43f087616da571c2bf059625ba570c2eb021a0d9a56fc57b05592b7617583668bc719f42f14adb8b962adc31483ff08e6167a56cc1c3086e076a56bc0c504752b562bd82ae95a7120c04b821295a306fc05880f2959f101c2264acd848a2b2e26584c707fd2b2620382ee958f021c0ff464b8cfa192a2fbc67d0bed2b1632685f98c7217e22efc4410bbd2b0e25a80c504712b0606980f287af17141eb4653816202ac329805900452afe30d860c8c532adc2e585b683fb021c0fe40f78d8218a2078c0f7034203c255ec2e700b6037c1814abb811e0c7a55cc4ab0046059c0d446218d961882300c6c70c012ade2bb857507fd29c64ff81e5134102fe23d84ce817702ec00480be83bb070c0ee4a5d811e0c822efc1c30bbd275651e83251469272e4e58a5d138e294a4e5c9cb064e0c944ea49cb94e20cac4e54ab582ba0eda4e3c329064a271a32dc0df0cb52ace04783229563105c23b84a4955f034c0784aad837a2aa41eb8aab8c821a1e3448686955306f416c4aa7807e04240114aa58a12045c12f4aa384de0dcc07e812a954310240e646c38862014417c45e180d6183c36185e0953f130c272469784e608840e745158c1a191c34b81cd05de14542264a9d83d6072a54dc2730432073a54cc0b5030606240d44a9787f20f941784a9589ba136c2db4a9386e203fc0954a91882609dc0e74a8f8362066c1ea86030d9619fa546c12b151718442fac69f0be929fe2ff86890d791ace26182488ac3050c29b82890aa204f631786cb0d6904e609e800b027115562aa85610b6d1a66174869889d310dc0f7805d03bd138e27185af09d11a6624180970641199e1ff84cf09f616da084c109020e06a232dc4cd068d194e0c18189015606a408381c3016e008c0c1818914fd193e33e86528bab175432746518d4e196a30dc6c10c3517662ec86668baf175c34c462d8bb218b2315c5d70ca1185e36086168c3b18ac359861c95131a142f6c6a70bd912ae0a4814b0045129e25583e3094d2a1e248809f06612a16272841709cd177e03081de8bbb12d42e280c503760f5c33f86850bbe177433a85ed0d4a0edc072832909ad2a0e13c810b04bd01be037807500452a0602c8a7f80ba06a253ec04105e1) (ReplayFast.packedGroup 6 0x28223aaccbf19821fcc15b875499830ae41678740997f1f8440682c30e8932f60208b2a961b0dc458640a585c2020c05285d2997700ec09d4cb9886610d42db44ff89fe09ec29742878a6e0a1a65bc08d0112091a19ec3d9176e0cf265ac473082e0ffa02dc05b03510ce60638338996706fc06881a899630a2c0ed4caf88560752656c0d503511c960da81528e471c8c39283fe9957120c04b83c3064532a627381f5097e0782653c4c507fd32960628a891611328e0468212822b170408a4b0d806609dc5864ca185be1754346831918c9327e279824e972317040db8b9117b1327611280b8993703f41358af6951b00cc54681cc957f19f455f81fc9933193c309451d89e2101c01a836f0a39325e0f581cc97df2fbc0e64c1b83d6306a64ac3f307ca12a232ac08d042117962f2865499270e1c1e44c1988063062648c10504a12a762048a9c991f11e41094c8d85c60db43444c8b970a236a62cc04316152c8e59184d685ef105462c405180a210c417b4b0d89e22c3454947658eca1542644c145036e16f45ef4c87809a174a60ac3e5182931161f08c44990b107c1c74c838b420f62640c0c90196174a63fc043071604ea586cb0d0a3d2de60668b78965b2cb416c44d98b8a2c2459184d8965b2cb431f4c7d84ee073263dc58502ee0aba43cc2cf058621e263cc76507b103be0ce80ee98ef01440ea4c71843e31c263ac12b06b219942f94c7388f21292638c27102fe2a340e74c6f88ee0c82636c4830645029603380a498d70f1c0b683ce98d30f1c1e78c6782da0ef2632c429009e0bda631c57b0b3d1136214844c98c316c42d68c5f8a52167a62cc037039d18b6082826504a231640e7461f80660a6407e81ff0c3e186c316860d04a20f740e74c5d803202f25fcc27d17f1316e00c80b898b303dc30640038006094262bc1b505b11afe2e1854f0d7e190c16c4b0f961e147a62ac5d30be5314e00880b898a3002c00c80b6989f15941494c4d8852112a625c4fd15b9312601b8b63039530ae01b8c2a988f08c41138479042931161f584a89887178c6174c418c62180a61fc3eb094130f6330866e98770e441d54c39883a14b41f984a0986f29fc0a94c3588ee2972619c41d0b3a14b2618c3b906c52b3e01b8acf039930be027806c959f183c2eb8ace985b121c3464c2b96c60732614c05505dd309e12e825b07da309600981e09847023410a4c2187720c8a60fc3eb03c1307624180970429306e015826d15413066236868c982f001c1784c1580160bc25ddc62f17752dde2048b77154117760b285730bb9304e066819a9823110403081e0981f00440f04c0d88ee2aca605c011016d302620d838e980f0ee45594c0188423002602c6110d3e146a601c4fd0a5930061c68a7c97ff16ec2b04bfd822e14241304bfb88ee12825fcc55f05212fde20c852e97db107c5f64bf587520a4217cc429009e0be25f9c03302522a2c0e64acf88522b3a570c39915c12fc6086813a97df1a7c3084bed807a0bc25f5c4b509ad2fa62b5869097cf07140e1824486bf0d7c1d14b7b8a0e2dea5d7c023160a2eba5f2c247049208140ec83fe96ff11e425045d9819a2dfa1efc5d907bd2f8e29a8145072d2ee60dd80c717720f625f0c5c1036e2f7e0a985fd0d060f625eec0cf01a2008a599cb3305b12e660dd8b9897b714e40a3828897b3051429a83948c1718543054bd7849a143413f4bd5882a0bba31bc3d917a218dc3454bd384a60ab2553c08d038a2a9a5e8c1430a6e0a222a6c5130a992f3e56981c5077a024c0b8821307ea008a5e6c1b702a9045629a854e8223045408881a8979704cc0c84bc98b822d9e0db8b66978f001c00880bc978b05ac1574bc3899a037c1a44bc1829a06a25dfc08d08f208425dec16b15bd2eee31d82d88d431a443504a89951203922f8c5c5037617c2303c60701c92d865b080e6976713345d94bb986762ede33086848d9318dc3644bb5960a09225d9c0df04912ec632d8ad315d902d601f80b4975f080c1234aed81be2bb25accb5905b12eb60208b0a80a7014c03e4bab834a03d25d4c63d05b1055e0d8812302ae1d825d3c10b02752e960bb82ac974727545134a19844228625d0c12303012e7e1ec8b9d95122dba5cdc6770d012e6606380e496c72d8c17745f18966031c2f84b97844228f25cac5cd093a2a7a5c9c06506292e46335867f07b12ae60568ab882d3059c0b48022971f05bc0d44b8d82860552303c5ed0c0d2e2e33b865e8d431a8426b4b8982d62b525c3c3d902af2c640ab495b8402089a4a7c95b129e2e162e48aac970715042db4b81862e2dfe25d833a96fb15fc1568b7b8a0616da5bcc4bb04712dde2268b758bae183a5b9c60d039d2dc606284b50be12dbe06280e496db16cc1574b698986034c2738b6901e92dae04c833096d307c43594b6787b22c640aa4b6584860924263821296c718543264b6195120f625afc6210bd12d762b98317076d2d6e03a80af01e12d66592815496af16141de4b5588c6139a5a9c49b07fd2d4605780a900452d3e29c8b4d828e0e5a5a5c03f016d2d260698201048d2d1e03d80f0968b118c2714b4381aa03d25a0c165076d2cfe0698ad0967b015c0ee430d81aa0d24273830d01e92cee0a28154967312cc19d40ef834a03ba59bc569076d2cd60dd84b3164f)) (q (ReplayFast.packedGroup 6 0x1a8e44389690b7e135c35186a90c621a1c1e8887f17a2258a4b4ccf112c9221e0d785c3170a0b6431e863f0c621a94067888717a225a2067c5c709ad018e03184db098212fc06783c500f62eac69580f119662eb418a8ca90605033e031849d09b625b2037c6c713c5018e239806300de129456880b1019e03c41138d77042901be0df8d2107d2353c2948ac101aa029c0c3818f01ea06a40378c07821e09fa031c28b00c51356085813680c734842398485095a16d40318ccd16b601ec6ab8d2b01e210cc22280a9099e035426a8cf31b3e0bf41a28c0d180e0e8a679c71b19e62012031cd2108e633345ad807b175634ac0788433015208942678ad501aa355c2228485095a07bc0318d9f1b4e2aa431f86a51b4a1d4415b87ee9b4f1d3415b87ea9aaf11cc03d8433099e03c46ab82fd062a30341d28bac999b11cc252841712db01ec0fa80f1178e353226ac445090a12b44c3898912c616fc26a4919924a230c15f896c916f171459344d599a2333426a48a1923222dc15a88a09b4b171c26a491b85960adc48d491985960adc48c4939862a339c1d5487b90de0ad443d48cf835e0b642e388cf059624e20d7cd5f036a06bc42f497592ea0ae416788b692eb25d415b88cc9b47098413f4da1840208a26cfc5b30b6a008c6c4852304ae09fc5e2c10d0a1525e62d985af0b3e317c2918aca91a708045e248bb91a60ae416788ba91a7234c15b89789b3b353c6c64ce78872339a6cdcc67078d31e62e08c79022935c623e82151ae202440d44d99877a0f1a6cbcb81176f2edc1e94d95838a089a6c9c2fb07453646291827e8c67095c13f46258c4a18ca6c7c2fd0629363623984a09b1706ec1ea4d8988e6361e24f83fe9b0b044c0114d83877a0f226c0cb81176e0f626a9c5b31aa6127462f8afa8ecb17043b24d7f822e0da2333c5b30b5e16d4114859f038a148c653847d0ccd35f60a68d4880c70bf40314c0b800e302a648c4f3192135ee1c381909af304b40c84d77844e348465f8adf038e081c129806e9aeb10742504d7384fe044e08781129ae3024c6ae43f187e20fdc2674d2185ce34826b7c8c112d60b0c4c54d6d8b660ef41df83670b3a09fc6b5c10d026d303606a8473068a30341d583bf0942117420f83149ad30c546b3c439060534861748d211acb03541a24d638b82170c4c340d181a2018a6b0c5b3055a35726afc1bd036206dc42e4d5d88fa08526adc1bf016203b26acc987036e22026a7c3e11a9d355e6a681f492ff048c4bf4d55931e230c161896c9aa7148c57a4d2b833e34aa6a8c87f035a2302219c433087607d26a7c3e3099d34861f78d209a9b16cc2d78d449a9711ec1904d49811602240d44d078116341a6a3c47d0421351657281e09a6b34d45654ca988c616bc1808ca8975706745d54d43978e0782691c4bd041e08440498d229a8300fc05e8d3f803204da69ecd0904fd34ee0d282b09a7316ec1ec4d27833e349a69bc0d500f603d2547c15d151d34d6291859e999f09546674d338a46142a66ec1430a6e33723b2c3d50a6a1d92698c1d317b534be3c08afa827b04f46684d2d86ba142a68cc3ed07e6133a5d2cb5d0ae63462483c2551749226e44d8897056e241a44dc2c70566226a551c2cf11310bd617a8aa29a57069c07a4d2989522d12693c1a701e5349654e8c9905f1348e25e85b3055a0abc0e382550422007457d4d2187ea133a68fc5b3178a346c0c84d1d88720c5268dc47d0ca9346633b86949a2f10cc2334d15830a04c45ee81a89a2711cc2524ca78992329a688c2550559343e007801d01792276084813685ab0b5444e4d0d807e04da685c5b30b5e167a684c1c705d614241ff47918e161c341ff478f8f1e1e441ff4d07830e02f2682c1c50386332a681c5350aa1340600381e099ff16f41e840e181c206a267ec09104212486491891f124206dc1ea8cfb976e2e0267ccadd077924c6495891912622e2e5ae8b8b17012c6e0db8143163533de07f8a8c967b0b3c450445b88b6138a02ccb3d00b130de61b854e96372c6c1e94cf5877a0dd41e74cd7828e0e525b2ccd716c9179603281f480d7013c17c85e500d51b2629c86c917b533ce0db84d2850f050c1434cf1931a22044c386378b8206dc31b4cef8b8a0f42676c2cf122d33ae2148b7699d304240a644d38b8a134c1ec4ce785f6133a672c5c916cd044e08981a894ff055453f854e99c700dc0e64c7786da285a218c43118ed338633a8b5c98bf16cc2d78c5e99a72bcc55e824295830f8c1f08ac119a603ca66fc55f0529335e06b8cd699bb17f431886b9050e054c137854e99b702f40784cd98b8206dc1ec4c8199021ab266bc08d04853356215844a99a703542674cd18a6e1542667c16b0559333635c86a29997034c12144d38d0a1a942694a7581a629860df80f493af298453a832713ad3326087825e998f0abc5e28173017933160df8190993f034c0df80ec8ca703f464f462d8386194a28ac2dd0a29187e27b862c84cf099c30f4baf97ce2eba5f2cacb17c92e1e0db8b8698e300c46384acf880e2b3a65ac433196932960dd8ca4992f102464b4cc3880e2c5a5c0c0cd17012d760b28b5c998306e45b74a9d80562a721afc54106bd2b861bd8ae08d130b743444bbf844a2efa548c0d5152132fe0ce81a501e5282621487f38856) (ReplayFast.packedGroup 6 0xc44242806500c6161c13184ad01e609e41b38cc502ae0fc628e88eb11c5055e22d847d1126224416585c510ca055c47840f39a42349c65f8adf04fe03cc0df812d195a0fc468a40f3890a12b421d80be81b724741d483a70d4e006c1528cbf00ee018c06980f3037e133446d80da91c7079c52289e5138629040bf8b0c91b71a646b683c88d4f006c03186a6918728ec0f389fe854b006c038891d0a4e0e9c152814d020e301a152c91d0a4e018c00d80e901d601c435380390352352415282251186036c6908942854b006c0758d4901d206a448e852700c601c43538039054a34844a188c28a3b280c50289d913f6147450042a5803603ac07481a90072018c06d8b65054a230a353c5b30b5e1a9a461c27f03060e1c44e48818b8a2c8c67740ed81a603b221dc1af1101076e21d81da910f149c1494881970a22dc4b28881110e2c6a441c8830d45228e0df88c29143102402785e0817f228405f489391ea224c16588e2912323cc44882cb11c1220e59480ce90af228c4924737843e08644da447d91b62e14470401b803603c222dc8571122248444942f785ee105401b8b62803716cc00d84c308b6127457a8bab015209ec6b0822888b7006c23e845b0986346c25f84bd1a16148c219878f170a1e0c697447d8036018c5d58d2b003e11f45d6866787520a4a23ec4db0982018c057c3151ace011e1d38292803f32cc5e3401b8cce006c02380631106007c2938d170a56148c05880af1a42368448c8736815f08a423e81c5015e0bc468e83fe8ccf006c0238063110610ec114823f1606199a023c0631106007c2938d17003602bc29582f1044a011c66584731271011e0318523038610ec1fe8d88803f006c2d985af0b3e08940238ccb123a0ea405780b1003e16cc2d7859f175a34840548565126213244c149319a4211cc2678d8f1b3d24760318292808f16cc2d7859f008e1b461c18bac808f006c2d985af0b3e089405880a9015e018c071893107520e9c1fe854711d610ec0e185b30b5e167c10b82631b12367c2758047002604dc13f8cb10aca0d9c11984cd1a9624742f0802b03d6291451589e512f61b42498c88300c6345c444491d934a266c4cf8abf132923b6600859e9113177c18a401b9106006c020805987060bc200dc9e30036063c0c381bf00c6220c2938d170a56148c18a805911120fdc49c48898a4e14ac1d582e7014e02b41808399073e008c13d811880b30b9c26680d3159606a400a839f1acd006e4418063131a278c02c85271a2e343c00d89791a3610cc498888912d2247447684491345222646d8889056e236202cc063087627f40df80f501a601624fec1c31a1e2f1c4bc81dd887607724f1cd0b131b220c68949878856079c5bb4985805a1b424c1c4731a32133c1f88cb51a3923ae2098415145d220e441849f18bd223e44788eb11e125fe279851e9107220c62f491b807e0dfc6b54883883e105c48d8882923325a448c89a292d307ac0f28a0292370f8c2668a5d0b660c544b481bf178e359c1d28399123525f6521897b86e20dcc5144883882e107c03183e3177e353c06a80f517560c540d581bf19ce0cfc441496b8016317248cc1eb03ce2662441c4170b660abc1f284ad12d60ea4441891d11da112451d48ed91462462441c8ed191623b45c28883123125ae4b58cf9079125ce278851e803f007c0e3813704fd25b62ce83c912d60ef409b8d3c92d716741e483bd021a045c13f49699a562eac07a8cad01a6353a4b0c5b30b5e167c62f852315f523b64798891056e23b2262c4c5156635922f0c02b0bc207324a1c1c71b09250601a83730da124ce027804d13f921ee278851a898f14246bf40bf92662302031c0bf00c62d1205fc5af00c616cc05f84c7099a341443d823112f2167c0588a5d05d614ac03d891a90f701ec145887a92372eac6c1487b817e034c53085af017e341426684c700c616cc0788bab1a1e2f1c52e887b08ba34d243dc4cd10f60e941c18d6890f716cc1d583c9077a0d7462f8aca817f01ec05f46ab891a28f205fc28b017d10ce1108219142106be0d7891a817f02fc0df80631a6e0f0c25680f11756029c0c780b11576351c68f86ab10f502fe4a180f100c625042198c01017e2e8a4a1cd2100c613244a18c5f0ccd250e078801b128214a42918ca69283018c685493392d60afc49149318b6616bc63d859f0a560f22461c191025a3452441c5c512c121ee43d8989131a220c46189218b8a06dc593487b90f616fc49883d10d0a1a9426b848d120624844364931930625ac4bd894112460c5c24681f9142921ee4a1897d130a261c6ac8d631b011aae4998b850d56033c246893112091aae355864310f606d43514933970a25cc15a89329237357c6a848a39236228c15a88b88037003400d80bc92c312345934729837a06d439448c3931a12344934887910225fc46144cb8b6616d4699406388e6018c26180d31a0a132c0df807b01da356c05680a7094a0f9c294841703ea063c0eb8d730045132e03184cb00f62aba351c5c705b1132e0318d0509961a8c05780a9044a332c0eb88871b3d233e29b8284910f0b94173807b03de0c52351c06300f611cc2618485094a0a2c20b81f503a21a8a354cbd112c11a8e25686a30d5226244c68d5f116d1aa625688cf170a18fc4c986a5019d))) (q (q (ReplayFast.packedGroup 6 0x2edc19d42238de22d8c3fb80c7037619441118331090a026c3ff8b3507b219fc32e833b0b4e0ce440785cd153d0ce617582e90b021f8c16187470782319c3fc85ab1622111422f854d1015088e5b187f70de2031c0dd865101361ffc17282e905d602743a383c30782319c40787f90ace16f41ec86810d5e088c1958a2484470ba4175832d0b1e0db4536409b8de206ec5b187f7166a031c16d83ad062e088c242865106620cb404f809b0f06127440783c70b7a1b2c2b4836b0cfe1a0432e86750d5e0ce419d83b10b1e10b425b84f1082230a2328c6570ca219743428c830675088e5b187f7062e1bc40dd8b3505d2234c5cd83d90cfe1a145c785ed0f06027c11189cc973716e42e08b1108be202a5c7cb630fee19d45ae87e3040208b2469c6f103762cd400e800f017202dc54f8b630fee16e42d583d911a619fc67087e28447088c5cc4b358de22d8c3fb880705ca0ba440185c5166a12145d14b63899a2d8a5bac7e30ad22d962c087fe96c70b9c17480df06952d7e22f831496af0b9c17484c106952d4e260834296672e645af8b788f9f050c3e74b298ff22e14411493b8bbe2eca452c93b059e2292132c27304c92c9e2cd85950b6d2c962808368964711cc23a85b6961b050c5e6433d819a12ec19e40e19a920382581c3e1187d2b6e20a8c489517130c5454ad1847a2e3c647497795960ffc23c8246917311cc23c8b30897f355425f88b9059e25da25fc2b7097d2b065d98d4b15812b26096827e95831a641224abb97661a62555c4f304a12a2e2e684e694c332dc05e4a43825a02da4e2c0ab12e905f60be80fb025510362d685b509cd07fe24e822880070a6400181fe8767105461543478b3a35d217ac4c11acd0606069824881970354260834681930c5c0ae8ab501460ecc2d2856d0ae20cbc0c0833106aa0cec19b840d006a032406582f48d1f11e41128ca28c57173c22f8b1c8807173458843518a6a051425980c7067630f41ca40818442087c4e2402785f625ea002c04f08520b8c0138403010211b434786090c5600141a882f8877711fc1dd832294831164576831e942b102c2788c2d12e527ae62186128cf30ee41b4426584e209944f546618286310414343b787ca12820c9c3170ae605945ae83b70cf2064c330833a871b0e3421082f087bb03fc638827107ba31d2508c1430c09280618b83b787b22e6c1db49fd8afe34420edc1db15b2139a26cc4b509b11496082852493c7270451383271469270e23b8322918706d446149bd99d206a24ddc3f707d212a21f5c3eb07c6119a4dcc3f507ce1282125c1c5049526de0848cba908f06d40dc8846936b238c2cf49a388262fbc4b9499f89e20d624cdc40903d62a745ba844c931b2c2455586a293072bec27346638cc62b420bac1751319023e01c808e86930eac17d89830691263e0bb85850559067e0cf819092d30ba420e8968931b05c40114983834e0e8a4bec579077916060bb8b568afb15f42c083fe92f703541a44979812a0c8a4bac0091a7d150621a854107fd25b61cc8375077230841f9836292d311dc1ff496587d612924a1c013026d023e04780229273185454e452589ee093a290c5210a4a329a498c49516a52496261888a88b3025c636445388b2114c1ff49218016316a359ca8103c113ee26186b309f6091248ecb7b04b9141600880d703be1aca280c5050a0216da48dcc6f0d32035c12344fb81ae084a27cc4fb09f216da483c5cf153d23d60668ac891d31274271453b8a7a14ec1ff48e3892e361a46dc1b91666039a468c06919c9230e0a285350b860b6431e85fd0cda1ae43928bd906e2153a451cb250d450ebe25d863d0c8218ec3368c130d220ebc1ca430d898217340df830c9127074c144436186c20ef221ec43d0b6d22465f38023160a015c124424b8386092a447c033039a049e54581268cc706840d280b1198a35e40988bdc8c4f11642298ab68bb32de42ec86630c4d222e23085cf09cd1da620b83eb08ea155423347378572222a353c097183a2f4c011451d911a23dc16188e8897f0ae446844bd92ea35ba1f8c5c50b7a263a1afc37305ed079e2098b0c83bb063c48d41578b7e358a0a4c585120d03ce0158c9681b715fc66740a582920d7a03bc0270149018e2148ca08037018c06d85b30036221c57a401b8a3a018c443801b0622036c26184991a46018c03b84db03ba130425f84bd0b6616d448e854707520e9c0798cbf07e20f0c6628279025a0d9428586a702ae079c2da876b0ed22b6a353c8c308f90fc62d982af062207742c3826312da0f2463783b9003204dc03783f1111d03ce48e83a700c6006c03b807101d203ac35380f3030e044c5e046a780ee01c407580bd12d635f206dc0db0a3b16cc2d7891d0a4e167a22dc2f7144d10ee20b84a4854b2bc41e18d6a83bb015c0ee415782ae087c10c89b906da26f20f3c21f04321cdc0f389ba82af086410f89b681e709fc1c38109052622741d381851781036e031888700360a946938cbf00ee24741d383a901b634840798d951146127c1e4843b044e35b40ab8c1d04aa329a21dc2a501e6365400d8cbf1a4e036c69088a30b6624741d483c9093e0e9c18580770b6a055c06a8345194e0ee4285406f92fa01bc521415791b6089a079c0db123a0ea41d385470d4e006c1528cbf0626) (ReplayFast.packedGroup 6 0xf9c1fa83ef05ce0ba41d281f70e461b5c29a81bb07b2075433f40638cae0e14031875302660f044188195074a20aa0cac1b7028a065429c87dc832b16f41ec86830cda15a433f82e705d20e541a981951036075634884ad06850656131831705ca0ba453989ef1282294a031c06302c317f43418cd880c7018c32b414182562a4c0af83b4822b17e40954063836e16f41b582db05ce0bac1ec86830cfe1ae40318675161a055439f813f032a05140a083c10fa21f4c1d18569166e0ed42998691063613d42a78551084a0d5c28883de80c706dc2de826305b618c40b084f500c6050c29b828719a22f440a9854f01fa10140f4842b009a00a454985f30c2e03dc34683d9195e08d433f84b917d1018e2de816109ea19b40db826306d60b6c1ec86810cb2075407f8029025617cc2fa85f70cca1924358835717c6045468184291986144450a8063065913d627a850f0a9d075664485a082c318c433681b704c62f640b08153028616820b0c1b70b7a0dac01483d90cfe1a2c0ea80fb025617cc07b81610cbe05942d082358a6e0a1c555854e82c30b6c17482eb0b020f043a1873f02c2321c5e841d58cea00a41b582e905d60ed432f858107821d0c2b5873f17d215441438a1117a208d421280fd009207a40ea812b0bee186232fc3a51049195e39a8843036e17041ec861d8d16190c55481008c17050c3ef46098b82153c2f4c5370fbd16861d287d08ad714dc39f454d81361c4227bcca50de9094627b825081ab03541a54517896612d4269c81716c61eaa251c4b309a5124610f82f6891703041a2442f896a22da207c09d19490ff618b86cc87af10546714251820a0a64128861d158d0e4e0b582a886b7103c235860b039d0cf6063833d0f762d8c3cc433d818a033437381f70f75072e20a81ca845b16c42cf416d888a1382080c16d020207de17382e91ac904064018101101e026c3d087f7019a0f5c3ff83c306321d1c0ac81b107a619fc1fe85da82db200c0b688070de2026c3d08ca50de2040440781f70ffe0f0c11641f78de20cf41d6809b0f4205b440386f1161219fc3108ac303ee040440783c90bba2e243f1433d8202203c1e2822d813a1d1a0b6c16d04590c6617482eb12f905b6378880303760c6404d87a1067a05b46cb87fe82db0404407849d013600741fa82e905d616040b6433d8de206ec04d87a105d20bac3c1809f16de2ccc2f481f90cba1f8c5c08b6486331bc400e800f016e040440783c30ffe026c3d088030376365c116c19d0fed040e0dd80e48203200c2de809b0f42040c37880c503760f6434285ed0202056e04c80e48207040c080c15b020212142c3809b003a0fd417482eb078e12442c0878302db0854116415b8202056c3a3809b0f420ba41e087ff0912201c18c86f101961fdc67d816c8633200c0ad874707821ffc04d87a10b7a06ec1ec867f0cba2e043fb810109120674403429d85ce0d0a081c10102b61d1c05884910f05040624588070b0e026c3d08101075a0f1c0818099033a1fdc5c083170cbe1964198419d85ce0ba45a94103820605b667f88028207122c403815b0e8e026c3d0867f0cba2e043fb8b57034a06846bd410182b61d1c3ff83c10ff20ba41758c670b66200c0ce809b0f420b9c1a187f702da04040db871c8203033425d85bd05b60b9417583d9067a19fc340865d0d221abc19d842f0b1e0c6427685170c1219a40808a59064e2742080c39306b6040408185da82db026c3d0815b0e8e0ba41758c670b660b9c1a187f7019a0f043fc85810fc600741fa821502da200c2de8017013206340c784a301621bc407081bb027e0f6433f86810bb6196414e8333142e0dbc4ee44a38fc60b043c1448b9006026c3d084b511010ff63e581430e39067617482eb0ad62dd20adc1790b0e0ba417583cb0b020b0c3f1409b833a026c1fe815b101e1d1c1f382c305ae1f8c3c18b491b1a36820cec15b01360ff4407874705860b5c3f18b210f05056e04d801d07ea0ba4175815b09161ffc2c0819d100e2c7c24e8212833b122c3ff857905d20bac1de819d02b616043f183fd0e8e026c069801707ce0fd41f784d1094a0af43dc801b04922cc411280ed00f6077a245cb6307af1fdc17483171469056e1fe801d05ca003c174815b017a272a0adc80316c61fdc1fe87471b421f8c0ad81b105ca0ba45ca89cb100e026425985c507ae064c34087ff0c020efc3fc8ba10e390ff604d8b3f01360f9c1fa848b15fe0ff4694809b09162bfc1fe81bf0b9a2da2245c78316c61fdc1f383f5100e122c252848d05d20f0c3ff8317146d122e5b187f7100e1e0c1f383f505d20bac40784a3091628dc16087e30b020c5c3ff43b18e4e160438c433982861f5a19ac3351072171442043358b7e170441b4223837622da04dc8030de22d8c3fb83f907ce0b9417382e905d606ec04d87ff0b021f8c1118339101e16f42b583d90d021abc1d883350a9a202c161874707821fe429685130b1e0c94528454d84462d8c3fb83b1066a169c37881bb0672203c2de83d90d0619b43e58b4d074e1fea1d8c6f103760ce440785bd07b219fc17582e901361ffc2c087e317d20ec43fd85390f950ec61d883a710150ec629b87ca86730bac174809b0ffe16043f18b3507861d1c15f8b950f05088e37881bb16c61fdc06382230b42)) (q (ReplayFast.packedGroup 6 0x13fc5de40c981aa0bac1748581019200741fc82e500de0f245418bbc81ab0bac1748581003a0f1a064c01d1651001600282b9020101564eb89cf14ae0ca44e44005800a20f400280c90eae035402a85e905ce0ba42e081211066047433f8691095a05741a1881c82bb0474670867e824301542e0800501921d5c06a85e9024220741e8867f0d161a4432184bb0f660506554809a82430014064875705d20bac63385b3053904761ea81b70e69035617482eb0ace15cc6338832819300740028179079d00160648005078601543a785c10c3a0f42064c2b70201001600280c901aa1e3402a882d0b8204840808b010d061ae447484450aa1035615a81008193001406a80c9020104560dd8d8b013e2e72064cb010cfe19d45ae819d0ae6173402a87cd0a6e032424e82b50f0d0356002810100aa170c1fc83e707ea0fbc0ce8817022a12ec3d58b95056a1e3a064c5c116021a0c33f86b90d223344256816c81470d3c66b4005823a015405180c916c6001441b882f0f5e1c040b280c50376362c34587db14221cba002c0a301922d8c19a8055000a15cc06a81e90f56145c37e85a90d2a03142f686a50cee135c5a0832901ca06cc39540d582ca15cc5b1833500aa0b9c17483d10d161a1c06a8693095a12d41a586e3018206ec3cd8a110e21035629b879b0bba1baa002c055003a0b9417382e905d6208441687a702421be41e880c509b212d40dd8ca50cfe1a1445b86210d2217b4194832b047215bc0738a4f000a2952051c33505ca028c04d81410966045441687a70df206ec5dc8ca5116e02644e340a3866a035408a882d105e1be41e881bd17721a1445b85ed014505064178b8b0f5d04760fb80c9023a050425984bb0f5d050619a8055022a20b441787a719de19fc343862102421a4c14f8b78824314dc3e9411d813607dc064833501aa0454556882c822b064c02a81e9174903562d284b3106e20bc0de81651401032619a8055102e206440985730f9a0f4429b86870d2612d43d18b850135028e1948b9881430b941758a5906e629e2035c6c713e9018e17589f0803b007402ac15f107100761d280a3003a018c1fc83e707ea0fbc391805510520efc4128cd90cfe197433a83c50e9201ac0508b6303ee1e9420786f4814320445c08b5d0f4a1f9c04d8da105961e22035ccd90d0a1a9434086590cfe197441481b70b82121406480d5013a028440884b3062e128c19d8337089206640358bc881ab2d8c5f587a481930cc418b881116c607dc27b87a480ab028c1fa83ef003a0f9c1fc8723036e018c1df88250b820dac16d82e505ce0ba4064819d10220c5c1ec83c514c6294c33f874906260e1c33a8ab514de27bc2b8856d080e330c21480548193028c1fa83ef003a0f9c1fc8723036e018c1df88250b820f141ec87490d06057435c81b70b820b94173819d062a20442228a010b461542051c235003b018c1df82e705d205040ca80a30e261c9c383811d0cba19d439581b1022a1a043008659003a006c06480d50e3d03261fc83e707ea0b6c1f780c916ba2e043c8871916921c4200ec7070dae027436b8707022a1a142f681b107f20f9c00e83f507de003c05b81210f22040466082b70e22256c38c412196de0b2c2a6411d8cfe1cac08ac5c10ec1028e0ca8063077e028c3a581ad022a19fc1df83d51059045603183bf032a028c3a581410cd62f641df882d0b0e0dac2e081ad028a2f7c63c8765023a267c20286650d5a25ca051c0a3020205142e181b516b1028e05185fd0c7a04042e18c56814701940b08063024205140ca80a30202045429585c30e4a046c19640a382c2018c0908145032a14d41fc83e707ea0fbc174801b0202170c0da874f03ee205c18b81d504ea20dc28b8ba50fda2d243c78d0f094a028c24689cc84eb00740078b9519b507563d583af05b105860a2853505ca0b9c2e081b702c207541ea86830d721544222831483ab01945e64121828a06540a08063077e1cf409087bd0dce1f042e0833d151d04860a081950e7a05140d687c117221704031858706d60b6c0fb87bb17c231e43b28121023a0efc27884050f7a147c6408a8e832b0f1403141418282058e395815f970a04020a0c1450a6a04042e181b5175217f435c815304ea153a08ac1ad03661b6a031c11500c61f144218735020206d4305883d07aa1a0c2fe86b902a609d4304411582020b240808063170a1f02033c1b71a71018e03181950e9e019c1e0882c80cf0654031874f026620f441c872b06d604543a781010e56019c0a080b1197e33120a0c83d07f20f9c1fa83ef059a1e3a033c31b0a1a20f419c826305b61bf40ea827f049a1f5c14386610c6a057c0b185ff0c7205540a9802900ce31540a0432d84fe09343eb8bbb050d04562b481e90b76153c35a86b70d221abc2c7848f090e045418dc1b5020104560f4854f0d7a19c419c826306d629fc61b8029022a08d61d28826822b0b6c5ec839706aa0d4c216811483d314dc3eb419580c6065441e41d5818e0314269419785d20bac1d840638cae018c0cac2cf0201018e32b85bd07f20f9c1fa83ef00c61c1c1e087270ad2065438f831707a219fc32e867517022d7459b87110e32065c04d8b390e5e075436b8b21059a1e420eac5bd07a21a0432c8a870e1a08046d08227090a2daa0cac73307f2) (ReplayFast.packedGroup 6 0x1e0437788010376030425a80c5038a2c2445b8685090a17b40ad822e802f005c06f813f028e1d8a06fc1c7038a026c57e80c101be048414587310e0620fc3f881b3096a0ad43ca80cf819e1a8a090c017038e071404d8afd0182051c36e87730ebe06e425a82b502ba1d6206fc017038e071404d8afd0242051c36e877301be1d7a0a3c0150386003403e891881bf06e42e180c1038a0ad40b0844901be1d62090c5c3028e048436a81b50d4618f408086e88243030406281c30bca048209fc28b027e200438d880902b21f240b6ccd902021a0a0b1c1bd01bf3654114809901bd051e41a872d037a17241458aa9107e051c3ec4161838e071450f8299141d005e22280c1027e05840b184b5002d058e5c2883482c3030440086ef09b220120aec229090a220a0acc5c90b8a2012092c125013505060ac81c7038a026c57e8141013603040e28229090a12740ae8745100220140d8842e82bb026c0e28229093a12140ae80c102c2057415b874c82c306f415b875102bf12d4441414182821e020aec159038e071404d8afd0efe1d043f581b1038e071404d8afd018208a4242849d085e1fba0acc1c7038a026c57e815d02b21f820aec2bf042e071c0e2809b15fa05043a24159842e071c0e2809b15fa050204dc09b042e07144dd8432819f18fc35286410bde03040e280cf045633020a3c1010c7905160e381c3038a27dc14c89f8827f1ca440081b70e35026e04d813f0f0205143cb413f813604fc0a3883b05721faa0a3c13f0eaa071409382270b9206f40608099028e0ae45cf86ec828f03045cf8704827f1d54400880d0b7a071411380c1013202c43778123818a06ec54483d8813707140e382a902d6026c1e540df890a2dc2060c0c1024604fc06f81c7038607146828be70d82090c25685b30dfe069415885c50dde1bb4379814705721c141e181930ded04fe09f8155838e07140a9ca1d0532283209fc123018204fc0e381c3038a2f9c36082430b6634ec3f7413f81be071409f87e502a61dfc6ca8229013212142f84153843e08842f840c18246037c40a8153106a12cc0e381c3038a34145f382430df616cc06081a505621f543f58801038e070c0e285c70372287450689ff05420a8c14082831531054e0e181c50d81051e37786ed056e1b620a2c2b90efd05060a08739056e1dfa0a0c2b505961d0209fc1c7038a0aa415581a50b66092a06fc0df099a092a091c13f0ef21e7c15a82cd0f3a048c3d8413f8f3e050439d813f059e1ec209fc125027d05060a0879d027e1e7c0e28229093a0ae43d8413f8f3e04fc3d882cf05721cec3ce8141838e07141c9413f8f5a1e7c0e381c515fa1e7415b873b0e1e1e7c0da81270dc226343d4412781623652092c1c503fd026e0bb809a8247071c0e28afc8243170c46d411d800a198a080c537028617f431886b902a60a1c2a7811b17ad03b62668d4a81cf10dc0f88ae681ab154c2ac85b6819309dc33e8033024d028e29e8442814300142bf858308a5026e0e381c50b0a0ac2035c3bd0af20f3a02ac17f07b9005e2e38b2c801f105c250400582be040402a80050752005c1fc83e707ea0fbc3c7872b0672208c0da800f0dfa07dc40b86a30c7a19042fe872502aa046c09180650e9e02c40df80ed0f56304c0ac8cc4801f0404002872b036a0ce400b800f0f821a8c31e85fd02aa01a4145877080ab04045c2805480c706d4451872480ab058c00b8517020206d4246888280431044177400f82020b1413180050042003c06a83a902760154031806b103d018e02a800f000a008413183a902760514031882300d7049400282e505d627c42af806a80c7015400b809b163233ba02ac00500c60ea41fc83ad002e0f9c1fa82e507de0b9c3c8872b01460c5403280c900aa1b5a04dc2e505ce2f340518b9280c7035413180050042003c1758063104e20b41d4882302761cac092834f13e1018e00283a901aa098c00283f900420f9c1fa82e507de003c173813b01460c54032809b0e421c8c393834f00c6157c05040a38aca001202ac727032e015415e870680ab1c84131801709a20fe41f382e505d202c41e1853113721cd428c80548137005c2e28b67170e04943e74017800a005c14580050752057c00780210276001417282eb1046157c03740178136028c0ae80e70202035400b83ef03be0b9c0908a9115fe04fc3eb87ab03a6047209fc1bd155218f42fe8631027e1f4459d8714827f0fe41f383f507de2e343918d310e21047600282e705d6205c47a86230bfa18c45ed88270a7e0e8c395813f036a0552073c7db0146057406a88290e5e20dc29c8147179a17ec2fe862f0c7a039c144409b81c62bbc04d40e783a605043d7409b823a039c06a80a302ba20a441b872f0a72051c4688bcd013617ec3d7862f1125039e00282e505ce2d7c3ed40a3802e0fbc0ef815d0eea1d740518aef01cd028e00282e715222bfc3b3875b019a03543b687090ee2051429c83a9179a06dc3b585fb0bfa19ac2ed868301460564365876f06321dda0aec065023a057c41b4121970a1bf2073c00505ca0b9c5af8774819306ec17382e90b8a2c2434280c90bda1c7c24580e6823b001417282e716bd03561d380048193031c5b0401d959e289a002c01d000a04045c287ec803b00741f382e905d6160406a80c90792)))) (q (q (q (ReplayFast.packedGroup 6 0x4921ffc17512f10c0e480886b11ee23ec46188fc85cb0ef41ba8adc8583009414940a1837a02820e6c1cd09c50a9e02d83d0841f173426f85b311d907361848a91061e2e8c34c84328197120410740498092032c45a82c1118d06ae006802282fb0a9c1a740e7886a1512065c2b5059a22f205ac2a110c1012e18a830307320e946cc404985960b5c15f8970804b085c03d8b47004a11840fa8bab1a56222c492801f1a9900965a38b450da2118c03d8b45168e038c2688217062a0bcc05a8d37051213040658027035606fc2e6847707562cac16884a906d6009401f8401083a07d40e881e3076607340738a2b13be184c30785e10bee175c000804b009204a40be82390256180c1658396816b086403d8463062a07d45798399074a05145d58b45168e1a3c5df82ad14ea2a2c1488255150609ec03780b481cf26944ce899504e60b9202bc0e700ad0b9e16b82e685a713e45bd827e8433086450642d1858a0b4416988c687f3007c6a243f78b9a12640f843f5882e12a2109c21309f610dc28243f1825e008a0eac0a7137607521f7c5cd09c10fa66a480bc86ab00441aa43e797ea0bc21efc5cd0036139a0a2c5ab02890f76612825e87b7102444743d187a20c521eac3cf07960dd42c043d1874e359a060c4c3046603042e781bd0b6d0ed65c18543028d0ec65d88af2875f06dc42243978cda18c45f186a8872b0e9400a8314872707e469643818a0204621b0c39d15e50d7e23f85b680eb01d405e435983522e0c0a643578af60d3a1aac01902990d4e19c8290869f155c2b185b6869704b40cb433d862a0e641d5433b8a8a2c8a19cc315074e005219bc3a507320cd603583c88663172c2cf40b98082130c65b80b8854b06340c381a8846b003406982a5046902e605c8a75017902d605a82cd05962322152c4c3163e2eac5be868e83d30cc445c82a4816b260416b88be80bb023402e80b4821f0e6457940e7898632dc01c81e90d1e2b440b7810f01ce0ab42d584e683272c4c5a7405d811a1aec0c4805d0325096612c81468663010405c405780ae307c32a432d9a9202e210fc21f13810c6e087814c8633104c0198c7c8437270410d8a0c861b2dec12f40a1814216da177c27104e627a2175c41717f50b9e1658950841731ec2634173841605cc5b682468563107c11a424f86e600cc01086490d3e191c07b80fd09e60b9c1588bff049d0ba60f583b285cf105464d42e586e60eca16dc411162d0af6137865285770dcc3228ac500410ae600c813a82f709dc1af417782ee0abc15686991a12160207dc0fb02f604aa14ec4f105390ace0158b768563104c136897e85530fcc1f284a4854b107c25242a3800e314a150c87910b60ae442e429f80121b4a029c03900a506762e6849d033a1392001c4f308161634236851f0d5a186c07b8002853b105401b836d161d0a6663d8260851313045aa4285943a09b451f405b80be016a141c0970906084206ec0dd00450a0605980ab02a909f60468c9c84eb10641c084fd0aba09f4297426781fe0d62125c5790b3d08e622883db089d08de21c843c800b00143534235800a25da117c00511c508ae0028bb4811f001404741ff800a26d20fcc0050af907de002854082eb00140ba41f1800a260a0f4c005112107560028ab882d300140b441cb800a189a0dec0050a7506e600285208363001449841ad800a25820cec0051aa5066e0028ca6833300145d74197800a2f720cac00517c9064e0028aa682e300145654165800a2d420b1c00515f505860028acc82bb0014316415b800a18a20acc005156d055600284aa804700140114147800a0ffa0a2c5b309cd05060db83d2827f00dc0e54127837a211a092c17106c104862e483f0822b001411980c11609037e01b8514819f0dfc152409b898a25ea03ec21904cd005e0f588a0802b2bb4669400d802a071c0e2809b15fa00340aa877e801b0034268801507d20fdc0e284a50865003600a800d0282071c0e2809b15fa005c06f830d019e0f0c03e87e1037a1faa06fc0c107d20fdc0e287ef094a07e450c40cf802e050404d800d038e071457e80c1061a0f0c03e87eb0fca365c3f4407d81820ad43fa8b8b0ff9005e00a800d0282071c0e2809b15fa03043bf8793061a1e141e18b8b01bd005600681270281003600b800d002a01f406782b5056604540b281250372030406287590ef60a2c38587950b860b64320819b02861df208ac00d019e0ad404d801702820f0c06fc1250f15033e03e8015001a005c0608763100204943c082bb0f6e0a2c08a880880fb003406080cf00fa1f22067c00d056a005406080cf155218f4320863b0c6217bc31080df198202646ca877c81bf03140e9823715ae0a642d38284819f003406087d500fb074c0a24015801a026c00b81c50dde0ad40ff86de801b071c0e2809b15fa033c3f886ed002e030400a81c3001a1f84092877f058a1ed4145875f0e2e01f43e3806903a62662067c1c7038a026c57e8717038e071404d8afd019e170c3f040cf838e071404d8afd0f8e071c0e2809b15fa1bb40d987e105b218f466e81010f69005e06f80170242037c00b81c7038a026c57e80c10dda1fbc3da81b9096a0b14067877e824303040e282b505661efc372877b0f8605640b140df802e20140e381c501362bf43f087b70576) (ReplayFast.packedGroup 6 0x61c07041f983f20ef2088c1110596262c16b88c085970b3416588cc879705642cf41ad8b9a06b427243b9942631dc50d43b7873a06aa1dac9a114760ba45134299812e0a6216cc2d918990e6e0c78b4a872f21245c2884a812b2b5463d809486ab0e941cd8d9a862f16c422142d992721a72161c1c11a9202da150c50106c50576096815c816b0a8405a8885056e21f2075c8bb01d50a7e5718b7d15a5072e18b80c7039506ae2db82370a89068e09a83f0833f034c67e41578d460b640ab899281d703ac4b782c313210426591800e81d722ec4624071899a359a029c1a3033d00e632d8af2806f0a340298037007203a407580710356003408481648357014c01b8039052601c42af80e901d600346b9816480730a4c0d58053006e03ac01c83a7017a0d541f441ab806e00e40298071014e0a7c09681aa853f00dc149805301d603a405380710abe35cc01c81aa80a700dc01c829f00a50d9610b82f2800728fc50e8a0d000628f21afc8f1170a23e201ac0351629044e089802286b7007c16484a6865f175461d86c2863b0cbc18e433398420fcc33c406580ca0f3a01bc03705190cbe23d835e865725545c2894886530ee41b2432786d62b6a147ca5b051e29ba179ca27147e05ec4f042e196fe089a0adc00d02b50b561a28343178606840d38d7085a30fac21d42c793ca09dc52242c5858e0a0a02ac9c1146a0ca451e403786220152018c03700610a6656082c4851f0c9c4e941b199321b0a02ac19d00aa0a4c0d8829904f20b4414784a685a3089c4f18699012e1164168898f188d0a661498055075232fc66283cf051f155c1644055851e0a7c14981b1033a278c63789c305a2015413c898f188e129c1df83c315d501561d682630abe0ea41d38299042e09fc158836705ee01544ef429993c606741548283053209fa168c93b17850b3e02583aa8593006c59342c797861a62018c031006626ca0b5c16b01250b1622c898f18390aee42f88cb02be22a215ac01b1b19084e109843a856722e4598801b09410ac613f836700dd0ab61f0896485570fcc1db428f80162ba202ac9bf00aa28a2134c00d056106d60f582b2800709a4001415f836a057a115c22b1135015e168805684570b1415a40fb806a0aea017c02f01f506565f3822a82e700340ca4161801a05820a0c57f0281035e06b817284b300dc5ea425587720df41f1832300320f941b4423b80f201cc0d542358932124c006814680ab00cc02a421388e61da20d6c00d035906c600f829f042600e4029c0b7031a061c0294163893600340d881630885084e149801f0622173c22f84e7053e13046a589e28413281c505894113b505be01180af82de02ba002c48307fe00120edca2f04ee277a0e5c651065d06764e08a27065628f2057c00d015e0aba0a0c255055504760a0811c83271a6411341418a3a0b3c15b88ee823b225439b888c81430a4c1d483ce80cb092c1e4401f80ca007c050849d1689028603280a1168902be10482590559028605080af00ca2eac00f8225163e02c423181f5028a30445488c3500cd040632c8332817321cc58d8944815f03c4050c07b00cb007c032800d042602840ce828e814300340e5855d15e9024e049821480cb0194149406799ea0f2a032c00d07520f3c00f811d0519012e1da85b6803f019402580a1003e07bc1ef8290803f007c0338291014301940f7814503da34ac5d580f10b9e18ac1fc406780ca028414a401f80ca007c0ed823503da07bc5a280f11756051411d84c314ea2c7405c81af0b720c5417981d302220b040338c3515e60e641de83d90d0619fc0808675122e226448883fd1225019e03281d1003e009c0578929072e1a0c03340af82822f440c980ae85832294493423b80ca07bc0f680f1168a30443688314846b019414981db8b9e0a2c31581da83ab24340ea890880cb01942318c4e80cb01940fa804b8096007c23e421387be0a3202bc05705aa24a20e9c86d10e20b3c42c406580f601920a0caa3122d019600f804b10c6235c0a18065003e012c4708bcd0bfa1a0c0a041118222248a04ac095063d033627e827e8097084c22f85cf09ce078c0508aff0982007c256804b03c621b4481890f12460a3448f81b703a6033400d823b12522cbc365421383c60a4a050c5cf0386076c58f84c3120e22e458e8a850142084a025c1e30526173c00f845f0c56139c1d384c1009507561678896839b2e1449a404b970a241449689151256074c0258bda82232cf449b40af913e0b3c497405785920b1c453404b8c4a23d2012c4f305c20d6a00fc025003e117c149401f842e015c695821f039a012c5d5801f0b9a009427384c10da202ba02bc0570431012e0e6804b0222137420b821f08aa08d45df82188223012c02b821f039a03a4075803909ba105c038845f08aa085c64a84a908ea2c8c663804903aa1512025c111043e0734012821700962efc57f80b91111012e0888d2b1756051410f81cd042e0abc02481bf015a32cc6228b43186a012c18a841f00b1012e0a28305009504460888057843e03ac0e68217177e015c57f411180e2087c0a280e901d600e400681cd0816029c011830b02222a4461a82c118ce0ea41e3440b842e331c024440785a222b416688ae82d305a44de42bf857e22b215ac2b5059622aa092c02318de)) (q (ReplayFast.packedGroup 6 0x50a051c21705e6003c01b81ed00f604740518387138904764f18227023a025c085823a823b0a64113411586de289a084c4731aea0bca083c17503f103b609c8cbb020e0ae206dc0790476080c08a405b80b603b2051c079148608ea04dc20704a608ea049c4f304da30140e4403181b6003c10b807b0abe0ea401b8079051600c4049813b05e5024e00c839b05e500c624f809b01b6003c24b800d037a00dc0f680a300e601e401882270126036634c89e28063127c04d80db001e125c00681bd0abe0ea401b81ed0516028c2a384cd093e00340b884eb00e601e4113824104061a6411d83f102ce03640c582ef04120a3c018898681b326dc0c840a38146056a049c5b3012502be06c808f0689024e264822701260d1416a80af01b1039e03c811d014a080c11d40db8136003c10b80cd806e07b40f18a2713fe28c4066813f06d60cbc30640cd83c62b6a03dc07b006d026e185800e811304541238632802728fc513829d1471003e009856500260224066800f08ea105c5fd85d102120d5404d40cd8112004c20b800f1b1a11d42aa80130112174404d83a5079d026e15580e70211024e0068c1d012e05ba044c59b0b2a0224009856502bd022600984570126003411781ef0112089466584650b360c2469580d102ca02941d583bf070e026c16b8290812703c4044c0130112159420b8a9b1a2e10d4593408981260224006801308ca115c11780db0521024e0098c4f00261194049829100260c24044800d08ae08bc20b8465092e05041e1814903ee0e9414083a3031e03320a4c3c50755050629182571591024e00981ef044e024604889e28113024c0098465002602240068457045e05241128c7b02822fd41e44149802600340448457045e089c148814908b2278a09ac273147d02260448093989e004a048cabb1839022600984650522085c009800d08ae08bc04880930382148c20b82f30b36302c628800d045e056413c8b4b06fe022c04484cb06b1024e2918c511a1a0bca048c14b002607040068457045e148c0f78217012209e41794091844e08bc2918497082e3644097813506fe0f4c26581f7032a311c0498011012226f20a5c013044e003422b822f0a46105c0ac846503de125c1e48309075607dc1ae839302ba0e8c13c8bb30406052c022812482bb3074049806a823b05840528115822a090a089c1d70045043e0db816c81bb04c40b4405f844a011406e403980720c5202dc6990d89011e4af8967056e22ca009c315008e004c02d84790872133c19f815c8027016c023823f03ea13341208201021e0c5408983d10026017c2af83a905560a3413082368227016c023823f0225011e087805b062a011c1d483a50ba204740c18c1d055611642c281aa823b043c02383a90ba20e9418a805b044a07141008203023a0bf432d8bf503460b4c1dd81aa823b2bcc0fa891904920a540d281a117960472023c31500b6011c0c18c1d08b21a642c281fc856730440fa404780b6080c02383150d320bec1d583bb069d011e18a810f00b611e46ba82b31606177c124804715790ace32d831503ea08f4579839f042e0f3c15c82f2846f09fc15c83ce821f016c1128315021e278c19f8698821f0c54087805b0306116434c857903fb0bec1a783aa831308fc608418380b6057611289e2822707d4149410f842e0dac5fa826308b503760e2823d03ae080c08940b7887e0e8a050c03f02ba271405b405b844e016c06e80b1021e07d4050414d8abe30e2087c05b044e037458180b1062a30441ca83ce81bb043c06e891903ea016c1a9814d0abe0e1461c414d8cce0fac1af410f81ba046c48c81f500c5037602d8353044e053418a844118220ce457683950ba2043c1b08b231aea3044576823300c2177c0f18c3504c6003410b84a108020f3c0bc80ab0166008c07c80dd07720724306861b03fa294c539817b13dd037654680dc829b089c1a9815d0299016e1a9805b056607d4164405b844e0d4c006821707f202ac059831500b60bcc2c885970a4608da02dc189025a060c02d802287fb157c14943f9844e0acc0fa891906a60534333835f0b3a0fae13f820b00dd0ace24f835307d60acc1f943eb844e00341a983eb07f202ac059815d04fe0c542208061045e095c01143eb8b22165c29183ea87f30d4c113800d042e053418a8441045e148c179414d98a2302c01f8d0d05860e940a6435387f20c541a98c1087f307d414642c98592155c1494353862a11041a943f398220c521f8c575024a0f221e9c22f02b2142a15dc1a503420642143c6b303e9091e1228161048616d42d9811502162f120d7ca3b03d626820abc115048d037656d89ec81b3036406e410386f609e4285409d835e055c5c283d30d061a1431885ed0206027446288b1050e21720abc1af02ae039404e82bb1181055e2f585ed0c6218fc0ab896313120a1c43f43eb95ca08ba15cc18b030a06a2128c0090571050e56d825080c7018c5c2814282bf32e454d40b98172252c49f887502be256205ccb8501710a861cc82a087bf1054209840914bd0aee5c282ba8287219458d88e480c7239c43488ff11e6050c03143d9800e250a196c57b12390b5e68c82d2846f08dc117425194262924529825114b1012e2d885b50095082e1058bfc819b131c06683688597062419640e1831a) (ReplayFast.packedGroup 6 0xe40fa406d92a2252c426893d121216f404f812280bf06ec1d74045808a0e9c03185cf0512118c02f8af303e9017e0318463062901161488063011e1264231800d00da07d40228499092617342ca8ae5046a017c169404588c6130c022406d80c6023c2e6828908c60e94036408f80c6118c04885ab0b5e026c18a8005188a018c1d582fb073207d40478c6881372fd4031826306d6118c1da409787662672048c06308c6139c26180be811f246c23b8c0f0641022e05d803f0595018e14985650526157c0314089909a2e144274063851a0014149803707520c541d385df0ac600dc044891906be0ac408d80628113139c48c82f50546087c23e407385de0ed2033c005094d017e2ca8387059d014e46a88d911ba2e2c46f40078266036418a4005800e1674002403184e2278200acbad044d001e0028007001e0e240a64007800a157c0028015006210746018463092a001a022c1ed1a9a305c05f4007800e0f3a018c3850009001e0a2840d078e319c00384c1069100561fe8004800f29740c94005800e001424e8058800b0054060803700f201cc0188313028a1034185849b000e00340f6816307da011411280530756039c002805f027e0e4c1e3405f87da003413f8509020e0f1a029c313081a0514022803703da0c44081827f01360242022c03703da01e4039830b001a089c04480450756029411d808f0156022c0334045861600341d2810304fe0c6c12b8159015e038200ac031000e014c00a8667008900560228383018202840fa8045074a09fc04b81c1062a02fc099805f0029025e0fa83c1062a02fc0998039002a025c52040458062001c022805388c60a4a022c3cf000e03041d58391014209fc0188217008a0e64051404589361254006804b018a014c02283050745031624d8495001a012c11282811b2630d40a280c4808b089c0298045078e364c1d1869905fe0c0408340a1806202842318007052502861c383cf000e0a4c00680c1026204b464281f50142089c08980be81b3005405f40c1800e0a42018c059000f0ea4018849d000d00c600680070936125422f85cf00622eb41788227001207c40a284e707da03042608d5d02de0f1a018c031000e125424d800d0b9e117c01b8c6b079e04940f8814509ce03644fe80c109820f440c68011188d0496018828c81b3173c22f84e7062a1304153403188ca001c24d85cf01b224940a2803081b3001c24d800d08ca173c14480d903e224940a280bf00e601e41e383cf0156049206cc0070b9e0a2406c822680db07d457983148003178c000806c812b1a6404a4175803e0ad20b8c26f049d04961fd812482df16140bb416d87ee138a0b4c4af09621a32099c457062a11040fa40bf87e607d202cc059190a001c05f82d10522098c2538587055200dc18a8ae10025033e13e8142817f02fc1858059007601cc64280070552129c2ca8387019e04cc64984d5131e2f3c0a140bf800e04cc05d8059017e2ac464289e2817f04cc0038059190a0c5405f82a915c202ec1c38c9312ea05a42c08c8f043502fe00382a900b22b8425384850b3616541c38c93075605a42c0839d0b6e12b41cb80bf0446215a0b4c97507560bec6374133852201640998007094e3214131858705520f0c578801282c321b45c2886e8297243c5c2891480b30a4c003805900f20c44185814304fa0b144f140cd843e03320a1c219019901660038059082e02761878c7302c10166148827f049a001c15684a7055212140b4841f094a31cc23b816d0176086c04e8269034a2b540a58058813b050c04e839682db2e240a583c505e105a600382a9094e05840fa83150312059e2cd8595076e2c9a0b0c21905e505260a48a0482bf08ac4a382bf1211057655d828282b7242c5c28908809716b4025415998160c6c16141138406044a06bc26101ae07820a5c00b0086368a062c3cf078e082c633409d818a027201ec1e7147100c62328311075207d41788ae51a01001e007803d0282003c20f82e1001e00f40a0803d0752003c20f803d001a125c0de803117da2c9c11382f1000e0a34232813a82830ea45d6413b83ea08fc6a64031807a0a2c018800f083e158c2ab814b000e002c020813b1646128209dc5630aca04ec1318547001a003c13f8227160e05041828a3b134228240da414b8cce0bc201ec00f061e00f4149414984ee276201ec03d0292003a01ec03d001e07b40f1836b0062107c148826306ee0e940a584a116060aac2e8833a8297161c4d089e1147e28e401489a282930c440fa4143941a278451f8abf146900f61498291001e107c5d682e1001e00c45d6841f05e200f4006800703ea089c005827f160e166c0a0cd4515ca07fc11f82d2827f09e45d34109861e003a076c99b14f5036e4d58a65133629da05cc1d70331028e4d08a311a4a28ea018cc85001f003c018805b83e600da018c031017211cc6ba82ab0b66003c10b80a302760ea41d38037078e31ac0f6805b1b3a036c1a080ed05e5036e1de82e5021a0bca02dc5b3042e133406d805b077a0434084411d807632ec5f8810b0a1502e605c80a30abe0d9205cc0a3001e00dc03c81ed0abe0ea409d8ba70236121408e8225048a0a1405c413b851600da051c291001e00dc0f1803105562c0c006821704c6028c6ba8c3912d209ec23c836b06f2))) (q (q (ReplayFast.packedGroup 6 0x1ec557401b8b2a0f2419b82e4802b2efc02b401188f207140df8071002a2efc0b5821119fa33140d4800900220e1c128835b0742024200ac09b012a027403882a901a6028434780ad054a341c56f8cc90156006c00a40a1806e327a04ec479094202bc253409b88f20d1a04cc0610425025e333809580f6000a048c0dd113901d61b982da80d711346268c6505f20d446174063881207ac16c4061803e0c3c0314025804a3214012800501620aec1e28bed1ab50096012823108420e24030402584620f1403583c31a160bb403a82170b0e05e40c78061152e10041f18ab3041e0c14188834305de00941d583630a8e036c048899703ce26c2048c02b039e184434f887b01da29aa012c0b105de0264006821702f20e441d382810746131c1b4827f01f2253c04a8091135a26a44cb89a7136226bc223803300490246015809116e50256428895312ae256443b81b30395024607b85d50b7e024453d89f314ce293406482bd0d861582048c02b088e0be45358a6914c60094525408f9a160fba03ac3c500ea023c20d8060811f01c41148cab174501d61188071800a02c402b406b8b5a08b2032c5990b26149c65c846680c302cc178405d8abe13fa022c01f0089015e5a3803701e1012e1bf8bf0809301d401b404780f62d0a020c1ed006d009e11e805c8047007c00e4015852605f413040078b82043a001c0f1004e000c0c7828b075204e2001c0f105220034013803f03c6001c0f78003002a01240df896b061e0c240204015882e05d40c08bbf1a56003400f80a9001e005418380d10345000e0138279001a00fc0118049037e350405e836b011a000a011c007175607bc0138279007e02a405882290532008c6b58334804734ac00681a306120342003c027001a001c0118047037e0122023c027007e001c011801f094e006c00f82ad03ea29846a14023807e007c054800f03ea008c62c4007804e011c006803f009206fc6a080bd011a0e2c1d28006809300fc69580f506960fa2023c02704f2003401f80a9016208a40fa802307b235ac02380bf0266108c069820502e60eac02583930791011e5d5822905e20f840f0823f079e31841e4806b06921a62011c12f00460e2c18a404184c6038c09b836b0081009e013801f08ba011c04e801f0211011e013830f147a0884179404191d6025c49985e08073172c685832d0661009e0788039015a06fc0138a7501360f840324039808e015c01c802700e225ac5d58041017a023456a825b00c100e60fa8047004e007c14885cb0072003c1148331011e15dc0ec857b184500e601c822517ea0052023c0270092011c5e3896b00ae158c12f825b061a15fc5d5813b055d015e01382908093009c0fa804705222d6c2b1804900ae01961f380be80af0f841f283dc809307d400f80d303b20124114800f055609a2024c1f503ae04ec100891c808f007c02384a7003e1b440074047804e015c01380a90452011c21182910ac634ac5d581f516b60c5405f802301a605cc11f8380808f0a442b1803987060192013c27f008e009c02480a7015a071c145818707860f1426383ab02aa32cc0fa8a75182202dc0f0402781e209fc023802700360a2c00f81f500722f1c4b582a9055a350c06b81e902ce0c5201cc263003e038c0078305002d009e00d828b004e25ac583859f0b5a2f1c0fa8039017e07840208383012100e65d58a61196e2cc40208039062a0cf41d5833706920254569402780360a2c10b80a904522eac01c83ab0722009c34c8337014500e61c183a5077e02fc5208038809306fc050404784fe011c02440a181de0642024c2b304c6038c00b40478516007c0fa80f1175629d40e881d90ba2011c25380b5014210cc024869907a902d632d8aed099a32f4211829e808f03c404c81f503ae29d406981c70516007c0b2825304ae05cc057842305da12f407584bf016a04840878cd9008e1a042448100815f107c00740179476268400b8a30815700641298c8e814b073449340a183a60b040888637113233b4487409b97560a1a047c00d08460f2a030c05704ca023a011c1c300c2008a048c3e105e1023e57e815e80af015c04781d480f325345c2895880bf049c02f406d824e01b40d9885480df28b45238a2101f6279a001ca3d141a0874001406d824e017c43f40598b3e0c5c1e54045803a2d14333401d80c60074022800506160e9c04d8063003a0e9c02c4063803a018c1d3829080c7018c02281f300de07b400e84d10722078c131830b00d901be20a8409145501b603683d70c1a183c2ea85d7012228cc3618a0280db288c4fd86c30c9e1a6c6268a2a80cf06c41eb401d80ce018c050804503e6078c002830b0abe0074154806c803b151c51d801d146101b61428a8305dd019e03180a10516019c02281ed03e6078c00684d1028a10342af83df00da05b408e80a504ca076c03c8aa50d3601bc3258258814b0cac51f8a2706e62782036c0a10abe04d40508063000a2494145806d02b62e14166895c8143019c1d5409b883a31cc0a140678752019a048c44b189a1fca03cc14919aa0b1a033c063008a0c2c03c80cf019901160318005008a019c038c465074e0c540fa82b3012201840388356812307bc18a83b1017d023e1738406808b0a44033859d00c60114145805880cf01140334039817e) (ReplayFast.packedGroup 6 0x340078385147d003e0068033001e006c1c589e1004a0c6200dc50d001a0dac019838713c20bbc00f83b48027008c367400f8c26192c286800d001e004c00f838713c1004e1c1800c801f00341b58033134228ec3448383144d003651c80331342003451f84f10056104c00789e105de03fc1b880130c1a184c30886650bee1a7c133812b12e60eb40bc85870799004e00789e1001a28fc0198319006e06ba007c033134200340078a3b002604d40794013801e28ec0068a3f147200cc4d0860d0c26192c0098c8d144d004e07b8a39001a003c0098a3f09e20b8c01a8a1d050a14946488035143a00cc0d78a3b0826321451e8b970b1a0a6c00d854b060a028c03181690d91004e01981af147626840098043027e01342158a3f082600ac27882e3143a0a1460d81050c1a174c30b80f70d1a01fc6578c9108d207ec1198297042a2832009c033147628fc4d08a2706da04d4174400f8066003451f8a39061e289c1b6800f050a004c53883b2802728e40068a3f061e003c2748a2706da0a14023801305ee161c10b80ab0115011e1878033007b03c400e819c801f28e4006803d086e011c0e3830f033a278c20b8477028e140c2838a95001e2ac201eca3f061e289c1b6803d008f00fc09f403d806629c41878a2713c62b6c10b815d043500de187801e801b003451c803313422fe44f0802906de03fc5138421061e29f40468a3b138200f410f8a1d04e206bc54e83db08121834309861f0bce0a5c0a98077146a1a640368c1c801b00cc01b8bf913c206bc187800c806f00dc5fc89e0806f09c401b404588420106135803b80ba287201bca390766289c01b8039861e28ea01bc3b3144e102467b8c01007900ce01b809d0622289c0198031076500ce1888a27006e27841b5837306de28fc51c855f09fa30cc01c809d006e2784019805b14760c445138031154218342ea836f147201044ff839107321b0c518403998622e8a01bc07b006e2fe451f40378622289c01b81e3007200745cb8326807300ec1858a310626026c51d8311144e0b7401b81e301be010409f801d0baa185c4ff8a1d147a014421884f3064a00e201ec17f13810036189801f0ab610645138a3906de046c13883b303c629c457c80610019007e08d8a3f04ee007c20b800c803f28fc51c83131342289c208856504ee13c41b780ff088a0ecc009898515ee078c0f2806914e205c457c80af003e011442940399832176201ac10b04f231fa012c30f035d00563388692800310140f58000801b28e44f08b97022a116a003c015000e337c00388870029001e00a859d001a00d40248025002a14342cc85930b6e14cc01c803d0a4e02040b080a502961afc0038922807b003400a8593007900e600680150b2600e401ec0d5052100e600a8263078616641e2800d006a00944908b25031e30040f18a39144e27841b783b2801b003400a8039007a06e4148403d8a4614a40cd4039807216bc2da83c3063a015201cc5af0b6a00541e18c01063a2e8a012c071004a32ac114402580e200945d1401580ae161c0bc801504fe017c01e40158522155c023801500e2121401a80490516015c59382ef00a612b4044809f007202e44e0403980f222dc441894a802b15942e58c63008e0a2c00a83c5016a00e42018015004a011c145805704ca01f201ccd0b002a00942e58c63069e032c01280470516015c2198052802b011c14585cb00ae01bc2118331007215d42bb80151a160f141e18c63008e003411882290166061c6118173014207640d381190542016203ec15b0d5601e2037c047051600e4023828b00ae05e4132806f02b61234047807880af015c03e818f0622067203ec057031e011c03e85cb05160f14198824b04a215dc191805480fb015c0c7819d00ae06140c58c09008e07d4540818f071e0f840218d0b03c20a4409681571956015202bc035190a0072023c0470519014e177815a808f014c038809900a601c401b8047043e268451d81eb08f9014e01b8047006a08c4040816108fa0e5c03489a0808f063c13f805f0b0e05e401ec9e1007a28fa01ac057017600d403e8097172e03a44d080bd1712034c02380b107860f1453e841b1476000c0f5805280fb00d4056838c806b011c0538035146a0f0c18f4035817602b40068197034a02f45c480e9031e28344d08a2701a6069c0bc8471010e00d408b8a1d00fa278201ac9e1005a0b7407c8a3902320dbc20a8259006a191c13185d3184e01344ff40bd817602c40238011033e1a641f183c514fa2e8a05dc1bf00f603d2023c1bf008d018e51d8a3100c6268205cc1410045024e1bc8092816f10ec1fa84550b9a08d426d8500800b015c0024097812e2eb205ac25b182a0972057c8cf0b7604f2055c01f094e2e5a054c0f3005627aa050c0b9032902760f18036813728ec2148a30800309dc000409589fa2b82049c399189502462848a82811b0e1402e4019873227541ba8329003225b2005c3911861002612a837d05e20024005833280db0c145e1400180660c645f980010c25017e1e283c3098d012602f806c8023007c008401b8826024a00ac00d0795004600a80110136024402b808d0092000c00a809118e6026c02b809d012e00540088091011a07a40248bab07ca105c18a8bc712d602540ae801a812b0f840ef4091844a)) (q (ReplayFast.packedGroup 5 0x1450e4003801a00240868375000200cc1cc8095060a0ca4001801d174500264f0800d06ea002c004800f147e13f42af8c3318020152007c033134200a400081e3001a0d3413b84130632183430785d50bae0c3c51d83051462004400780a88017278400081e3144e004c13883d70c26192c0058075147d002e513800103c607bc4ff8565001a0dd427e8c33147a0c941848a350016006a009c9e10066004c51f8031076a006400b4013944e09dc1b983b4801f33ac17c8c65189a13bc276854b17b212cc00a400589e60042000c001001a0774009800f001a0c3c00289e308ee02da007c00100260c3c00681dd03390006009830f144e00041b5800d13c20dcc51f84fd0ab61064007401b9462019c51340138002004c4f0801b003228fc1b98305144d00661b5800d09fa0c14513855f1866006200dc0130002278401880179476102401981af134228c402782df005200341a680f3002e02a430686130c1e06cc08f814f0baa178c2eb85d300d6030c04280830c0d004e0198013007e010c01e401397f228fc51d8409006606bc006810d00020dac4d0804b027e04dc1318a1d000e03cc27986110d3e00441cc80130a3616342c5858901e6183c2eb81b50472109421386a080270dac2a385130605004601989a1147603cc30785d70c26178c30685d5081200ac0d7800d069a28c404d801705be11346328c4d0d1a01ac2a4854b096e11ac23786a08003004401981af000227840088013008600341bd810d17f228fc09b800711f616345858a3c802700cc1da8bf90269004601989a1000227841878a27005a003413a8a3f04b2193430a8013026a124433d83b305ee27045068a71042e2efc0088026802700cc4d08a27005a1a5c51e4001806600042b2830f144e09c41d98a7100262e5c17b4001806626840008151029e00341a68a3b0036007c2fa8a310136008401180f3002e06d430685d505f231945ec80c70cde19cc2f68605005e0392011c00d06ee046c02282ee804300cc18a401f8236007c50e803304d60c141da401f801a0e64019811706ce024c1bb8072800300cc4d0801f147e00840008a3a804300840068033134200a400d85f50236007c177812901fa287407c802310ce14240e38a71086e051c1308ad9041a082a011c3750019008600f8a3f006626840008a3b082e106c51e8a27044205ea00fc0330236007c210841900620ed200fc00d06f2006c2fa8033134200a4020812901fa00ea00dc6490c22003401989a1003628fc1bc801f084201040798038803f0964513401b8c92184401989a100520c640d7830f0042289a007cbf70a5a30cc0d68064801b) (ReplayFast.packedGroup 1 0x48003061e0004231800d06ea07740ce89e305d611dc610800712e9000e0018009001a2fe40488a3f026a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17815 : (runProg 6 (evenMask 217) (s17815,get4 s17815 0) p17815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h24 h28 h38 h40 h46 h76 h82 h88 h91 h94 h96 h100 h102 h104 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6373 u24 24) u40 40) u88 88) u104 104)
  have u95 := (R (R (R (R Z6374 u24 24) u40 40) u88 88) u104 104)
  have u47 := (R (R (R (R Z6375 u24 24) u40 40) u88 88) u104 104)
  have u111 := (R (R (R (R Z6376 u24 24) u40 40) u88 88) u104 104)
  have u18 := (R (R (R (R (R Z7208 u24 24) u40 40) u82 82) u88 88) u104 104)
  have u92 := (R (R (R (R (R Z7505 u24 24) u28 28) u40 40) u88 88) u104 104)
  have u30 := (R (R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94) u104 104)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s17815 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4538 u96 96) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1051,(R (R Z7314 u24 24) u88 88),Z1051,Z1051⟩,Z2541,Z3452⟩,⟨⟨(R u1 Z200 1),(R (R Z5009 u76 76) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1355,(R u113 Z2744 113),Z3759⟩,⟨⟨(R u1 Z421 1),Z5312,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u100 Z1800 100),(R u113 Z2952 113),Z4040⟩,⟨⟨(R Z693 u46 46),(R Z5737 u96 96),(R Z693 u46 46),(R Z693 u46 46)⟩,Z2172,(R u127 Z3164 127),(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 (R u18 Z1094 18) 30),(R (R Z7499 u24 24) u88 88),(R u30 (R u18 Z1094 18) 30),(R u30 (R u18 Z1094 18) 30)⟩,(R u113 Z2575 113),Z3536⟩,⟨⟨(R u38 Z265 38),(R Z5084 u112 112),(R u38 Z265 38),(R u38 Z265 38)⟩,Z1464,(R Z2800 u102 102),Z3826⟩,⟨⟨Z470,(R Z5368 u96 96),Z470,Z470⟩,(R Z1920 u102 102),Z2992,(R Z4096 u76 76)⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z6799 u24 24) u40 40) u88 88) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u108 Z2225 108),(R u63 Z3234 63),(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1171,(R (R Z7554 u24 24) u88 88),Z1171,Z1171⟩,(R u113 Z2636 113),Z3618⟩,⟨⟨Z300,(R (R Z5144 u96 96) u112 112),Z300,Z300⟩,(R u30 Z1509 30),(R u127 Z2840 127),Z3866⟩,⟨⟨(R u15 Z513 15),(R (R Z5460 u96 96) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,Z2019,(R u127 Z3056 127),Z4142⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R (R Z6952 u24 24) u40 40) u88 88) u104 104),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,(R u110 Z2381 110),(R u63 Z3270 63),(R Z4408 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4920 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1287 u91 91),Z7768,(R Z1287 u91 91),(R Z1287 u91 91)⟩,Z2691,Z3684⟩,⟨⟨Z349,(R Z5204 u112 112),Z349,Z349⟩,(R u49 (R u1 Z1678 1) 49),(R Z2907 u88 88),Z3990⟩,⟨⟨(R u15 Z632 15),(R (R Z5602 u91 91) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,Z2128,(R u108 Z3114 108),Z4208⟩,⟨⟨(R Z969 u91 91),(R (R (R (R Z7088 u24 24) u40 40) u88 88) u104 104),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u113 Z2525 113),Z3352,(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4546 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1058,(R (R Z7363 u40 40) u104 104),Z1058,Z1058⟩,(R u49 (R u18 Z2545 18) 49),Z3465⟩,⟨⟨(R u65 Z221 65),Z5057,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1366 u28 28) u31 31),(R u38 Z2767 38),Z3763⟩,⟨⟨(R u65 Z437 65),(R Z5329 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u108 (R u100 Z1852 100) 108),(R u113 Z2958 113),(R Z4056 u76 76)⟩,⟨⟨Z708,(R (R Z5748 u96 96) u112 112),Z708,Z708⟩,(R u108 Z2176 108),(R u30 Z3184 30),Z4292⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z7525 u24 24) u88 88),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,(R u49 Z2597 49),Z3553⟩,⟨⟨Z276,(R Z5098 u112 112),Z276,Z276⟩,(R (R Z1494 u94 94) u95 95),(R Z2804 u102 102),Z3831⟩,⟨⟨Z483,(R Z5372 u96 96),Z483,Z483⟩,(R u38 Z1934 38),Z3009,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z6856 u40 40) u104 104),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R u108 (R u100 Z2282 100) 108),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4788 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z7590 u40 40) u104 104),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,Z2665,Z3637⟩,⟨⟨(R u15 Z315 15),Z5177,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u30 Z1513 30),(R u127 Z2849 127),Z3880⟩,⟨⟨(R u79 Z551 79),(R Z5535 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z2028 u104 104) u111 111),Z3073,Z4168⟩,⟨⟨(R u18 (R Z886 u17 17) 18),Z7000,(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,(R (R u110 (R Z2396 u102 102) 110) u112 112),(R u63 Z3274 63),(R (R Z4426 u91 91) u96 96)⟩⟩,⟨⟨⟨Z158,(R (R Z4933 u76 76) u112 112),Z158,Z158⟩,⟨(R u30 Z1295 30),(R (R Z7780 u40 40) u104 104),(R u30 Z1295 30),(R u30 Z1295 30)⟩,Z2700,Z3704⟩,⟨⟨Z380,(R Z5247 u96 96),Z380,Z380⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2911 u88 88) u104 104),(R Z3998 u91 91)⟩,⟨⟨(R u79 Z646 79),(R (R Z5647 u91 91) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2134,(R u63 Z3127 63),Z4226⟩,⟨⟨Z980,(R (R Z7094 u24 24) u88 88),Z980,Z980⟩,(R u113 Z2529 113),Z3392,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4628,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1072,(R (R Z7409 u24 24) u88 88),Z1072,Z1072⟩,(R u49 Z2549 49),Z3493⟩,⟨⟨(R u65 Z232 65),(R Z5069 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R u38 Z2773 38),Z3771⟩,⟨⟨(R u65 Z447 65),(R Z5344 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u108 (R u100 Z1859 100) 108),Z2976,(R Z4064 u76 76)⟩,⟨⟨(R Z718 u94 94),(R Z5752 u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,Z2189,Z3208,(R Z4300 u112 112)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4704,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R (R Z7532 u24 24) u40 40) u88 88) u104 104),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,(R u49 Z2610 49),Z3575⟩,⟨⟨Z287,(R (R Z5116 u91 91) u96 96),Z287,Z287⟩,(R Z1499 u95 95),(R u63 Z2811 63),Z3848⟩,⟨⟨Z502,(R Z5408 u112 112),Z502,Z502⟩,(R (R (R u38 Z1948 38) u40 40) u46 46),Z3016,(R Z4114 u76 76)⟩,⟨⟨(R u15 Z762 15),(R (R Z6868 u40 40) u104 104),(R u15 Z762 15),(R u15 Z762 15)⟩,(R (R Z2316 u46 46) u47 47),(R u127 Z3253 127),Z4366⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1260 u17 17),Z7740,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R Z2673 u36 36),Z3644⟩,⟨⟨(R u79 Z331 79),Z5191,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u30 Z1517 30),Z2859,Z3885⟩,⟨⟨Z576,(R Z5541 u96 96),Z576,Z576⟩,Z2087,(R (R Z3096 u28 28) u44 44),Z4178⟩,⟨⟨Z917,(R (R Z7016 u40 40) u104 104),Z917,Z917⟩,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47),(R (R Z3316 u96 96) u112 112),(R Z4448 u91 91)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4951 u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u30 (R u18 Z1305 18) 30),(R (R Z7801 u40 40) u104 104),(R u30 (R u18 Z1305 18) 30),(R u30 (R u18 Z1305 18) 30)⟩,(R u49 Z2719 49),Z3722⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5261 u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R Z1763 u102 102),(R u49 Z2920 49),(R Z4008 u96 96)⟩,⟨⟨(R u79 Z657 79),(R Z5662 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2146,(R u63 Z3138 63),(R Z4240 u112 112)⟩,⟨⟨Z1006,(R (R Z7152 u40 40) u104 104),Z1006,Z1006⟩,(R u113 Z2533 113),Z3399,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4640,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 (R u18 Z1081 18) 30),(R (R Z7472 u40 40) u104 104),(R u30 (R u18 Z1081 18) 30),(R u30 (R u18 Z1081 18) 30)⟩,(R u113 Z2569 113),Z3505⟩,⟨⟨Z247,(R Z5075 u91 91),Z247,Z247⟩,(R u30 Z1452 30),Z2790,Z3794⟩,⟨⟨Z455,(R Z5359 u112 112),Z455,Z455⟩,(R u38 Z1874 38),Z2984,(R Z4076 u76 76)⟩,⟨⟨(R u15 Z735 15),(R (R Z6765 u24 24) u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u108 Z2217 108),(R u110 Z3215 110),Z4316⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4716 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R (R (R Z7546 u24 24) u40 40) u88 88) u104 104),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R u113 Z2632 113),Z3613⟩,⟨⟨(R Z296 u102 102),Z5135,(R Z296 u102 102),(R Z296 u102 102)⟩,(R u30 Z1504 30),(R u63 Z2821 63),Z3860⟩,⟨⟨(R Z508 u76 76),Z5415,(R Z508 u76 76),(R Z508 u76 76)⟩,(R (R Z1999 u40 40) u47 47),(R u63 Z3037 63),Z4126⟩,⟨⟨(R u15 Z766 15),Z6940,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u110 Z2326 110),Z3264,(R Z4380 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4905 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1280,(R (R Z7748 u40 40) u104 104),Z1280,Z1280⟩,Z2684,Z3672⟩,⟨⟨(R u79 Z341 79),Z5196,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R Z2884 u24 24) u40 40),Z3978⟩,⟨⟨Z618,(R Z5581 u112 112),Z618,Z618⟩,Z2108,(R u108 Z3109 108),Z4190⟩,⟨⟨Z950,(R (R Z7054 u24 24) u88 88),Z950,Z950⟩,(R (R (R Z2479 u40 40) u44 44) u47 47),Z3324,(R Z4458 u91 91)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4991 u76 76) u96 96),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u92 Z1317 92),(R (R Z7822 u40 40) u104 104),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u113 Z2733 113),Z3738⟩,⟨⟨Z406,(R Z5294 u112 112),Z406,Z406⟩,(R Z1789 u36 36),(R u113 Z2940 113),Z4032⟩,⟨⟨Z671,Z5707,Z671,Z671⟩,(R u108 Z2165 108),(R u127 Z3153 127),Z4254⟩,⟨⟨Z1025,(R (R Z7307 u24 24) u88 88),Z1025,Z1025⟩,(R u113 Z2537 113),Z3420,(R Z4528 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4540 u96 96) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1052,(R (R Z7317 u24 24) u88 88),Z1052,Z1052⟩,(R u49 Z2542 49),Z3460⟩,⟨⟨(R u1 Z201 1),(R (R Z5010 u76 76) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1356,(R u113 Z2745 113),Z3760⟩,⟨⟨(R u1 Z424 1),(R Z5316 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1817,(R u113 Z2953 113),Z4042⟩,⟨⟨Z702,(R (R Z5743 u96 96) u112 112),Z702,Z702⟩,(R u110 (R u108 Z2173 108) 110),(R u127 Z3165 127),(R Z4272 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4660 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1096 30),(R (R Z7522 u24 24) u88 88),(R u30 Z1096 30),(R u30 Z1096 30)⟩,(R Z2593 u82 82),Z3539⟩,⟨⟨(R u38 Z267 38),Z5085,(R u38 Z267 38),(R u38 Z267 38)⟩,Z1465,Z2801,Z3828⟩,⟨⟨Z472,(R (R Z5369 u96 96) u112 112),Z472,Z472⟩,(R Z1922 u102 102),Z2998,(R Z4098 u76 76)⟩,⟨⟨(R u79 Z747 79),(R (R Z6803 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z2241 u111 111),(R u63 Z3237 63),Z4340⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4732,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z7556 u24 24) u88 88),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2645,Z3619⟩,⟨⟨(R u15 Z302 15),(R Z5145 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,(R u30 Z1510 30),(R u127 Z2841 127),Z3868⟩,⟨⟨(R u15 Z518 15),(R Z5461 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z2024 u104 104) u111 111),(R u127 Z3061 127),Z4144⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6956 u24 24) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u110 Z2384 110),(R u63 Z3271 63),Z4410⟩⟩,⟨⟨⟨Z139,(R Z4921 u76 76),Z139,Z139⟩,⟨Z1288,(R (R Z7769 u40 40) u104 104),Z1288,Z1288⟩,(R u100 Z2692 100),Z3686⟩,⟨⟨Z353,Z5205,Z353,Z353⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2908 u88 88) u104 104),Z3992⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5604 u91 91) u96 96) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,Z2130,(R u108 (R u92 Z3116 92) 108),(R Z4210 u96 96)⟩,⟨⟨Z970,(R (R Z7089 u24 24) u88 88),Z970,Z970⟩,(R u113 Z2526 113),Z3357,(R Z4472 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4548 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1063,(R (R Z7382 u40 40) u104 104),Z1063,Z1063⟩,(R u49 Z2546 49),Z3467⟩,⟨⟨(R u65 Z225 65),Z5061,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u92 Z1435 92),Z2768,Z3764⟩,⟨⟨(R u65 Z440 65),(R Z5336 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u108 (R u100 Z1853 100) 108),Z2961,(R Z4058 u76 76)⟩,⟨⟨(R u110 Z710 110),(R (R Z5749 u96 96) u112 112),(R u110 Z710 110),(R u110 Z710 110)⟩,(R u108 Z2177 108),(R u30 Z3190 30),Z4294⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4688,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z7528 u24 24) u88 88),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u49 Z2598 49),Z3557⟩,⟨⟨Z281,Z5103,Z281,Z281⟩,(R (R Z1495 u94 94) u95 95),(R Z2805 u102 102),Z3832⟩,⟨⟨Z484,(R Z5393 u112 112),Z484,Z484⟩,(R u38 Z1943 38),Z3010,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨Z758,(R (R Z6863 u40 40) u104 104),Z758,Z758⟩,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R u127 Z3248 127),(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4795 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1181 u95 95),(R (R Z7598 u40 40) u104 104),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R Z2670 u36 36),Z3639⟩,⟨⟨(R u15 Z318 15),(R Z5187 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u30 Z1514 30),(R u127 Z2850 127),Z3881⟩,⟨⟨(R u79 Z556 79),(R (R Z5538 u96 96) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z2029 u111 111),Z3082,Z4172⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R (R Z7009 u40 40) u104 104),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,(R (R u110 (R Z2398 u102 102) 110) u112 112),(R u127 Z3291 127),(R (R Z4428 u91 91) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4936 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u18 Z1296 18),(R (R Z7781 u40 40) u104 104),(R u18 Z1296 18),(R u18 Z1296 18)⟩,(R u49 Z2706 49),Z3716⟩,⟨⟨Z390,Z5251,Z390,Z390⟩,(R u113 (R u65 Z1705 65) 113),Z2912,(R Z4000 u91 91)⟩,⟨⟨(R u79 Z647 79),(R (R Z5659 u96 96) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2136,(R u63 Z3128 63),Z4228⟩,⟨⟨(R u18 Z986 18),Z7106,(R u18 Z986 18),(R u18 Z986 18)⟩,(R u113 Z2530 113),Z3394,(R Z4498 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1074,(R (R Z7446 u40 40) u104 104),Z1074,Z1074⟩,(R u49 (R u18 Z2550 18) 49),Z3495⟩,⟨⟨(R u65 Z237 65),Z5070,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),Z2781,Z3773⟩,⟨⟨(R u65 Z449 65),(R Z5347 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u108 (R u100 Z1864 100) 108),Z2977,(R Z4068 u76 76)⟩,⟨⟨(R u15 Z728 15),(R Z5869 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2203,(R u110 Z3209 110),Z4302⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4708,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1129,(R (R Z7536 u24 24) u88 88),Z1129,Z1129⟩,(R u113 Z2621 113),Z3577⟩,⟨⟨Z290,(R Z5126 u91 91),Z290,Z290⟩,(R u30 Z1501 30),(R u63 Z2814 63),Z3854⟩,⟨⟨Z504,(R Z5412 u112 112),Z504,Z504⟩,(R (R (R u38 Z1950 38) u40 40) u46 46),Z3018,(R Z4116 u76 76)⟩,⟨⟨(R u15 Z763 15),Z6891,(R u15 Z763 15),(R u15 Z763 15)⟩,(R (R Z2317 u46 46) u47 47),(R u127 Z3254 127),Z4368⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4831 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1267,(R (R Z7741 u40 40) u104 104),Z1267,Z1267⟩,Z2678,Z3649⟩,⟨⟨(R u79 Z334 79),Z5192,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u30 Z1518 30),(R Z2880 u40 40),Z3886⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5563,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z2095,(R u108 Z3100 108),Z4184⟩,⟨⟨Z922,(R (R Z7019 u40 40) u104 104),Z922,Z922⟩,(R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47),Z3317,(R Z4452 u91 91)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4968 u76 76) u96 96),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u30 (R u18 Z1306 18) 30),(R (R Z7802 u40 40) u104 104),(R u30 (R u18 Z1306 18) 30),(R u30 (R u18 Z1306 18) 30)⟩,(R u113 Z2727 113),Z3724⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5264 u96 96) u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1765,(R u49 Z2921 49),Z4018⟩,⟨⟨(R u79 Z658 79),(R Z5702 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2156,(R u63 Z3140 63),Z4242⟩,⟨⟨(R u92 Z1016 92),(R (R Z7155 u40 40) u104 104),(R u92 Z1016 92),(R u92 Z1016 92)⟩,(R u113 Z2534 113),Z3412,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z1082 18),(R (R Z7473 u40 40) u104 104),(R u18 Z1082 18),(R u18 Z1082 18)⟩,(R u113 Z2570 113),Z3517⟩,⟨⟨(R u38 Z260 38),Z5076,(R u38 Z260 38),(R u38 Z260 38)⟩,(R u30 Z1454 30),Z2792,Z3799⟩,⟨⟨Z459,Z5360,Z459,Z459⟩,(R u38 Z1879 38),Z2987,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z6779 u24 24) u88 88),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,(R u108 Z2218 108),(R u110 Z3217 110),(R Z4320 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4718 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R (R Z7549 u24 24) u40 40) u88 88) u104 104),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,(R u113 Z2633 113),Z3614⟩,⟨⟨(R Z297 u102 102),Z5136,(R Z297 u102 102),(R Z297 u102 102)⟩,(R u30 Z1505 30),(R u63 Z2826 63),Z3861⟩,⟨⟨(R Z509 u76 76),Z5417,(R Z509 u76 76),(R Z509 u76 76)⟩,(R (R Z2001 u40 40) u47 47),(R u127 Z3045 127),Z4130⟩,⟨⟨(R u15 Z767 15),Z6943,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u110 Z2329 110),(R u63 Z3265 63),Z4392⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4909 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1282 u91 91),(R (R Z7751 u40 40) u104 104),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u100 Z2685 100),Z3675⟩,⟨⟨(R u79 Z343 79),(R Z5197 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1659,Z2886,Z3980⟩,⟨⟨(R u15 Z621 15),(R Z5582 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2109,(R u108 Z3111 108),Z4196⟩,⟨⟨(R Z965 u91 91),(R (R Z7061 u40 40) u104 104),(R Z965 u91 91),(R Z965 u91 91)⟩,(R u49 Z2509 49),Z3325,(R Z4460 u91 91)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4998 u76 76) u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u92 Z1318 92),(R (R Z7831 u40 40) u104 104),(R u92 Z1318 92),(R u92 Z1318 92)⟩,(R u113 Z2738 113),Z3739⟩,⟨⟨(R u1 Z411 1),Z5297,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u100 Z1796 100),(R u113 Z2943 113),(R Z4034 u112 112)⟩,⟨⟨Z676,(R (R Z5728 u96 96) u112 112),Z676,Z676⟩,(R u108 Z2166 108),(R u127 Z3154 127),Z4258⟩,⟨⟨Z1039,(R (R Z7310 u24 24) u88 88),Z1039,Z1039⟩,(R u113 Z2538 113),Z3432,(R Z4532 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4542 u96 96),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1053,(R (R Z7319 u24 24) u88 88),Z1053,Z1053⟩,(R u49 Z2543 49),Z3463⟩,⟨⟨(R u1 Z212 1),(R (R Z5011 u76 76) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1363 u28 28) u31 31),Z2753,Z3761⟩,⟨⟨(R u1 Z426 1),(R Z5323 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u108 (R u100 Z1846 100) 108),(R u113 Z2955 113),Z4046⟩,⟨⟨(R u110 Z704 110),(R Z5744 u96 96),(R u110 Z704 110),(R u110 Z704 110)⟩,(R u110 (R u108 Z2174 108) 110),(R u127 Z3166 127),Z4282⟩⟩,⟨⟨⟨Z35,Z4676,Z35,Z35⟩,⟨Z1112,(R (R Z7523 u24 24) u88 88),Z1112,Z1112⟩,(R u49 Z2595 49),Z3540⟩,⟨⟨Z268,Z5086,Z268,Z268⟩,Z1490,(R Z2802 u102 102),Z3829⟩,⟨⟨Z475,(R Z5370 u96 96),Z475,Z475⟩,(R u38 Z1930 38),Z3002,(R Z4100 u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z6805 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 (R u100 Z2270 100) 108),(R u63 Z3238 63),Z4348⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4740 u76 76) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z7565 u24 24) u88 88),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,Z2647,Z3620⟩,⟨⟨(R u15 Z308 15),(R Z5146 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u30 Z1511 30),(R u127 Z2846 127),Z3874⟩,⟨⟨(R u15 Z519 15),(R (R Z5510 u91 91) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z2025 u104 104) u111 111),(R Z3068 u91 91),(R Z4146 u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6957 u24 24) u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u110 Z2393 110),(R u63 Z3272 63),Z4420⟩⟩,⟨⟨⟨Z141,(R (R Z4926 u76 76) u96 96),Z141,Z141⟩,⟨(R u30 (R u18 Z1293 18) 30),(R (R Z7776 u40 40) u104 104),(R u30 (R u18 Z1293 18) 30),(R u30 (R u18 Z1293 18) 30)⟩,(R u100 Z2693 100),Z3697⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5236 u91 91) u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2909 u88 88) u104 104),Z3994⟩,⟨⟨(R u15 Z634 15),(R (R Z5605 u91 91) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2131,(R u108 (R u92 Z3117 92) 108),(R Z4212 u96 96)⟩,⟨⟨(R u18 Z973 18),(R (R Z7092 u24 24) u88 88),(R u18 Z973 18),(R u18 Z973 18)⟩,(R u113 Z2527 113),Z3359,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4550 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R (R (R (R Z7404 u24 24) u40 40) u88 88) u104 104),Z1064,Z1064⟩,(R u49 Z2547 49),Z3488⟩,⟨⟨(R u65 Z226 65),(R Z5062 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R u38 Z2769 38),Z3765⟩,⟨⟨(R u65 Z441 65),Z5339,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u100 Z1854 100),Z2965,(R Z4060 u76 76)⟩,⟨⟨(R u110 Z712 110),(R Z5750 u96 96),(R u110 Z712 110),(R u110 Z712 110)⟩,(R u110 Z2179 110),(R u30 Z3195 30),Z4296⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4696 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z7529 u24 24) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u49 Z2606 49),Z3559⟩,⟨⟨Z284,(R Z5104 u96 96),Z284,Z284⟩,(R (R Z1496 u94 94) u95 95),Z2806,Z3842⟩,⟨⟨Z491,(R Z5404 u112 112),Z491,Z491⟩,(R (R (R u38 Z1945 38) u40 40) u46 46),Z3012,(R Z4110 u76 76)⟩,⟨⟨(R u15 Z759 15),(R (R Z6866 u40 40) u104 104),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2295,(R u127 Z3249 127),Z4358⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4815 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,(R (R Z7615 u40 40) u104 104),Z1235,Z1235⟩,(R Z2671 u36 36),Z3641⟩,⟨⟨(R u15 Z320 15),(R Z5189 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u30 Z1515 30),(R u127 Z2852 127),Z3882⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z5539 u96 96),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z2083,(R Z3092 u44 44),(R Z4174 u112 112)⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z7014,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,(R u110 (R Z2399 u102 102) 110),(R u127 Z3292 127),(R Z4440 u91 91)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4941 u76 76) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u18 Z1297 18),(R (R Z7797 u40 40) u104 104),(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R u49 Z2707 49),Z3719⟩,⟨⟨(R Z400 u88 88),(R Z5254 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1712,(R u49 Z2914 49),Z4002⟩,⟨⟨(R u79 Z648 79),(R Z5660 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2144,(R u63 Z3136 63),Z4232⟩,⟨⟨(R u92 Z1004 92),(R (R Z7130 u40 40) u104 104),(R u92 Z1004 92),(R u92 Z1004 92)⟩,(R u113 Z2531 113),Z3395,(R Z4500 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4634 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,Z7466,Z1075,Z1075⟩,(R u49 (R u18 Z2551 18) 49),Z3496⟩,⟨⟨(R u65 Z238 65),Z5072,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),Z2783,Z3774⟩,⟨⟨(R u65 Z450 65),(R (R Z5348 u91 91) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R u100 Z1867 100) u104 104),Z2981,(R (R Z4072 u76 76) u91 91)⟩,⟨⟨(R u15 Z731 15),(R (R Z6734 u24 24) u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,(R (R Z2212 u44 44) u47 47),(R u110 Z3211 110),Z4306⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4710 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,(R (R (R (R Z7539 u24 24) u40 40) u88 88) u104 104),Z1148,Z1148⟩,(R u113 Z2622 113),Z3578⟩,⟨⟨Z294,(R Z5127 u96 96),Z294,Z294⟩,(R u30 Z1502 30),(R u63 Z2815 63),Z3858⟩,⟨⟨Z505,(R Z5413 u112 112),Z505,Z505⟩,Z1989,(R u63 Z3024 63),(R Z4120 u76 76)⟩,⟨⟨(R u15 Z764 15),Z6917,(R u15 Z764 15),(R u15 Z764 15)⟩,(R (R Z2318 u46 46) u47 47),(R u127 Z3257 127),Z4374⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4855 u96 96) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1268,Z7742,Z1268,Z1268⟩,(R u100 Z2679 100),Z3651⟩,⟨⟨(R u79 Z335 79),Z5193,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u30 Z1519 30),(R Z2881 u24 24),(R Z3974 u76 76)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5568 u112 112),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z2096,(R u108 Z3105 108),Z4186⟩,⟨⟨(R Z940 u17 17),(R (R Z7020 u40 40) u104 104),(R Z940 u17 17),(R Z940 u17 17)⟩,(R (R (R Z2477 u44 44) u46 46) u47 47),Z3318,(R (R Z4454 u91 91) u112 112)⟩⟩,⟨⟨⟨Z179,(R (R Z4975 u76 76) u112 112),Z179,Z179⟩,⟨(R u30 Z1307 30),Z7817,(R u30 Z1307 30),(R u30 Z1307 30)⟩,(R u113 Z2731 113),Z3733⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5265 u96 96),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,Z1782,(R u49 Z2926 49),Z4028⟩,⟨⟨(R u79 Z659 79),(R Z5704 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u110 (R u108 Z2163 108) 110),(R u127 Z3151 127),Z4244⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z7157 u40 40) u104 104),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u113 Z2535 113),Z3417,(R Z4522 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4648,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 Z1085 30),(R (R (R (R Z7494 u24 24) u40 40) u88 88) u104 104),(R u30 Z1085 30),(R u30 Z1085 30)⟩,(R u113 Z2572 113),Z3521⟩,⟨⟨(R u38 Z262 38),(R Z5077 u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,(R u30 Z1455 30),Z2794,Z3800⟩,⟨⟨Z460,Z5361,Z460,Z460⟩,(R Z1918 u102 102),Z2989,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R u79 Z742 79),(R (R Z6796 u24 24) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u108 Z2223 108),(R u110 Z3220 110),Z4322⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4720 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R (R (R Z7550 u24 24) u40 40) u88 88) u104 104),Z1167,Z1167⟩,(R u113 Z2634 113),Z3616⟩,⟨⟨(R Z298 u102 102),Z5137,(R Z298 u102 102),(R Z298 u102 102)⟩,(R u30 Z1506 30),(R u127 Z2834 127),Z3863⟩,⟨⟨(R Z511 u76 76),(R Z5420 u96 96),(R Z511 u76 76),(R Z511 u76 76)⟩,(R (R Z2002 u40 40) u47 47),(R u127 Z3049 127),Z4136⟩,⟨⟨(R u15 Z768 15),Z6945,(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z2347 u111 111),(R u63 Z3267 63),Z4404⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4910 u76 76) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1283 u91 91),(R (R Z7752 u40 40) u104 104),(R Z1283 u91 91),(R Z1283 u91 91)⟩,(R u100 Z2689 100),Z3680⟩,⟨⟨(R u79 Z344 79),Z5200,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u49 (R u1 Z1669 1) 49),Z2896,Z3982⟩,⟨⟨(R u15 Z622 15),(R Z5583 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2121,(R u92 Z3112 92),(R Z4204 u91 91)⟩,⟨⟨Z966,(R (R Z7075 u40 40) u104 104),Z966,Z966⟩,(R u49 Z2511 49),Z3335,(R Z4464 u91 91)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5001 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u92 Z1330 92),(R u113 Z2739 113),Z3756⟩,⟨⟨(R u1 Z414 1),Z5302,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u100 Z1798 100),(R u113 Z2946 113),(R Z4036 u112 112)⟩,⟨⟨(R u30 Z677 30),(R Z5729 u96 96),(R u30 Z677 30),(R u30 Z677 30)⟩,(R u110 Z2167 110),(R u127 Z3162 127),(R Z4262 u91 91)⟩,⟨⟨(R Z1046 u17 17),(R (R Z7311 u24 24) u88 88),(R Z1046 u17 17),(R Z1046 u17 17)⟩,(R u113 Z2539 113),Z3434,(R Z4534 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4544 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1057,(R (R Z7355 u40 40) u104 104),Z1057,Z1057⟩,(R u49 Z2544 49),Z3464⟩,⟨⟨(R u1 Z213 1),(R (R Z5051 u76 76) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1364 u28 28) u31 31),(R u38 Z2761 38),Z3762⟩,⟨⟨(R u65 Z434 65),Z5328,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u100 Z1847 100),(R u113 Z2956 113),(R Z4052 u76 76)⟩,⟨⟨(R u110 Z706 110),(R (R Z5747 u96 96) u112 112),(R u110 Z706 110),(R u110 Z706 110)⟩,(R u110 (R u108 Z2175 108) 110),Z3177,Z4284⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4680 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R (R Z7524 u24 24) u40 40) u88 88) u104 104),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,(R u49 Z2596 49),Z3542⟩,⟨⟨Z275,Z5087,Z275,Z275⟩,Z1491,(R Z2803 u102 102),Z3830⟩,⟨⟨Z480,(R Z5371 u96 96),Z480,Z480⟩,(R u38 Z1931 38),Z3004,(R Z4104 u76 76)⟩,⟨⟨(R u79 Z751 79),(R (R Z6811 u40 40) u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u108 (R u100 Z2276 100) 108),(R u63 Z3241 63),Z4352⟩⟩,⟨⟨⟨Z88,(R (R Z4747 u76 76) u112 112),Z88,Z88⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z7566 u24 24) u88 88),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,Z2652,Z3632⟩,⟨⟨(R u15 Z309 15),(R Z5147 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u30 Z1512 30),(R u127 Z2847 127),Z3875⟩,⟨⟨(R u15 Z531 15),(R Z5521 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z2027 u104 104) u111 111),Z3071,(R Z4148 u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6994 u40 40) u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R u63 Z3273 63),(R Z4422 u91 91)⟩⟩,⟨⟨⟨Z146,(R Z4930 u76 76),Z146,Z146⟩,⟨(R u30 Z1294 30),(R (R Z7779 u40 40) u104 104),(R u30 Z1294 30),(R u30 Z1294 30)⟩,Z2695,Z3703⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5243 u91 91) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2910 u88 88) u104 104),Z3996⟩,⟨⟨(R u79 Z645 79),(R (R Z5607 u91 91) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2133,Z3124,Z4224⟩,⟨⟨(R u18 Z974 18),(R (R Z7093 u24 24) u88 88),(R u18 Z974 18),(R u18 Z974 18)⟩,(R u113 Z2528 113),Z3378,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4552 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1071,(R (R Z7408 u24 24) u88 88),Z1071,Z1071⟩,(R u49 (R u18 Z2548 18) 49),Z3489⟩,⟨⟨(R u65 Z227 65),Z5066,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),(R u38 Z2770 38),Z3767⟩,⟨⟨(R u65 Z446 65),(R (R Z5341 u91 91) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u108 (R u100 Z1858 100) 108),Z2966,(R Z4062 u76 76)⟩,⟨⟨(R u110 Z715 110),(R Z5751 u96 96),(R u110 Z715 110),(R u110 Z715 110)⟩,(R u110 Z2180 110),(R Z3198 u46 46),(R Z4298 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4700,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z7530 u24 24) u88 88),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,(R u49 Z2608 49),Z3572⟩,⟨⟨Z285,Z5114,Z285,Z285⟩,(R (R Z1497 u94 94) u95 95),(R u63 Z2808 63),Z3847⟩,⟨⟨Z495,Z5407,Z495,Z495⟩,(R (R (R u38 Z1946 38) u40 40) u46 46),Z3015,(R Z4112 u76 76)⟩,⟨⟨(R u15 Z761 15),(R (R Z6867 u40 40) u104 104),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2314,(R u127 Z3250 127),Z4360⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4822 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1259 u17 17),Z7733,(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R Z2672 u36 36),Z3642⟩,⟨⟨(R u79 Z328 79),Z5190,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u30 Z1516 30),Z2855,Z3884⟩,⟨⟨Z567,(R Z5540 u96 96),Z567,Z567⟩,Z2084,(R (R Z3094 u28 28) u44 44),(R Z4176 u112 112)⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z7015,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,(R (R u110 (R Z2400 u102 102) 110) u112 112),(R u127 Z3295 127),(R Z4444 u91 91)⟩⟩,⟨⟨⟨Z173,(R (R Z4948 u76 76) u112 112),Z173,Z173⟩,⟨Z1298,(R (R Z7800 u40 40) u104 104),Z1298,Z1298⟩,(R u49 Z2717 49),Z3721⟩,⟨⟨(R Z401 u104 104),Z5257,(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z1736 u36 36),(R u49 Z2917 49),(R Z4006 u96 96)⟩,⟨⟨(R u79 Z656 79),(R Z5661 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2145,(R u63 Z3137 63),Z4236⟩,⟨⟨(R u92 Z1005 92),(R (R Z7145 u40 40) u104 104),(R u92 Z1005 92),(R u92 Z1005 92)⟩,(R u113 Z2532 113),Z3397,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4636 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z7468 u40 40) u104 104),Z1076,Z1076⟩,(R u113 Z2568 113),Z3498⟩,⟨⟨(R u65 Z239 65),Z5074,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1447,Z2788,Z3793⟩,⟨⟨(R u65 Z452 65),(R Z5351 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u38 Z1873 38),Z2982,(R Z4074 u76 76)⟩,⟨⟨(R u15 Z732 15),(R (R Z6741 u40 40) u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R Z2214 u44 44) u47 47),Z3214,Z4310⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4712 u112 112),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R Z7544 u24 24) u88 88),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,(R u113 Z2624 113),Z3579⟩,⟨⟨(R Z295 u102 102),(R Z5134 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u30 Z1503 30),(R u63 Z2820 63),Z3859⟩,⟨⟨(R Z507 u76 76),(R Z5414 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R Z1998 u40 40) u47 47),(R u63 Z3025 63),Z4124⟩,⟨⟨(R u15 Z765 15),Z6936,(R u15 Z765 15),(R u15 Z765 15)⟩,(R (R Z2319 u46 46) u47 47),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4904 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1271,Z7747,Z1271,Z1271⟩,(R u100 Z2683 100),Z3671⟩,⟨⟨(R u79 Z340 79),(R Z5195 u91 91),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u30 Z1520 30),(R (R Z2883 u24 24) u40 40),(R Z3976 u76 76)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5578,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z2107,(R u108 (R u92 Z3107 92) 108),Z4188⟩,⟨⟨Z949,Z7036,Z949,Z949⟩,(R (R (R Z2478 u40 40) u46 46) u47 47),Z3320,(R (R Z4456 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4976 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u18 Z1308 18),(R (R Z7820 u40 40) u104 104),(R u18 Z1308 18),(R u18 Z1308 18)⟩,(R u113 Z2732 113),Z3735⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5267 u96 96),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R Z1788 u36 36),(R u49 Z2932 49),Z4030⟩,⟨⟨(R u79 Z660 79),Z5706,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u108 Z2164 108),(R u127 Z3152 127),Z4252⟩,⟨⟨Z1023,(R (R Z7293 u24 24) u88 88),Z1023,Z1023⟩,(R u113 Z2536 113),Z3418,(R Z4524 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 (R u18 Z1093 18) 30),(R (R Z7498 u24 24) u88 88),(R u30 (R u18 Z1093 18) 30),(R u30 (R u18 Z1093 18) 30)⟩,(R u113 Z2573 113),Z3522⟩,⟨⟨(R u38 Z263 38),Z5082,(R u38 Z263 38),(R u38 Z263 38)⟩,(R u30 Z1456 30),Z2797,Z3823⟩,⟨⟨Z463,(R Z5365 u96 96),Z463,Z463⟩,(R Z1919 u102 102),Z2990,(R Z4092 u76 76)⟩,⟨⟨(R u79 Z743 79),(R (R Z6798 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u108 Z2224 108),(R Z3225 u94 94),(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1168,(R (R (R (R Z7551 u24 24) u40 40) u88 88) u104 104),Z1168,Z1168⟩,(R u113 Z2635 113),Z3617⟩,⟨⟨(R Z299 u102 102),(R Z5141 u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,(R u30 Z1508 30),(R u127 Z2837 127),Z3864⟩,⟨⟨Z512,(R Z5427 u112 112),Z512,Z512⟩,Z2015,(R u127 Z3050 127),(R Z4140 u91 91)⟩,⟨⟨(R u79 Z786 79),(R (R Z6949 u24 24) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u110 Z2380 110),(R u63 Z3269 63),(R Z4406 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4917 u76 76) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1285 u91 91),Z7767,(R Z1285 u91 91),(R Z1285 u91 91)⟩,(R u100 Z2690 100),Z3682⟩,⟨⟨(R u79 Z346 79),Z5203,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u49 (R u1 Z1675 1) 49),(R Z2906 u104 104),Z3986⟩,⟨⟨(R u15 Z631 15),(R Z5597 u91 91),(R u15 Z631 15),(R u15 Z631 15)⟩,Z2125,(R u108 (R u92 Z3113 92) 108),Z4206⟩,⟨⟨(R Z967 u91 91),(R (R Z7085 u24 24) u88 88),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u49 (R Z2524 u17 17) 49),Z3341,(R Z4468 u91 91)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5008 u76 76) u96 96) u112 112),Z194,Z194⟩,(R (R Z1339 u82 82) u94 94),(R u113 Z2743 113),Z3758⟩,⟨⟨(R u1 Z415 1),(R Z5307 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u100 Z1799 100),(R u113 Z2947 113),Z4038⟩,⟨⟨(R u30 Z688 30),(R Z5735 u96 96),(R u30 Z688 30),(R u30 Z688 30)⟩,(R u110 Z2169 110),(R u127 Z3163 127),Z4266⟩,⟨⟨(R Z1048 u17 17),(R (R (R (R Z7313 u24 24) u40 40) u88 88) u104 104),(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R u113 Z2540 113),Z3437,(R Z4536 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17815 ok17815)
