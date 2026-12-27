import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s23695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94565516730412) (lf 57349) (lf 57349)) (node (lf 103365704237196) (lf 102262098051124) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929206034056095482002) (lf 909834881834975268) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905708437688)) (node (node (lf 3020136461) (lf 138551552344176) (lf 3020136461) (lf 3020136461)) (node (lf 1107986675685277862) (lf 1135024762163953750) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510321693) (lf 101167015591986) (lf 6510321693) (lf 6510321693)) (lf 8658034785)) (node (node (lf 3959660571) (lf 1008892084880834588) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198956) (lf 7453313345080875483148) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047258181) (lf 9002893916859104002108) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 417827) (lf 1134999473396514856) (lf 417827) (lf 417827)) (node (lf 6241787979) (lf 828743702276407316) (lf 6241787979) (lf 6241787979)) (node (lf 62129722695761) (lf 114362765934666) (lf 62129722695761) (lf 62129722695761)) (lf 3187075))) (node (node (node (lf 1597575) (lf 136350381572148) (lf 1597575) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 117655261069364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319253) (lf 1062963868517138468) (lf 134704470319253) (lf 134704470319253)) (lf 68727731888189)) (node (node (lf 5570207763) (lf 963864884028997656) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 1004410480452206634) (lf 66524279119897) (lf 66524279119897)) (node (lf 1135030266232520916) (lf 945853785262669874) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3277077)) (node (node (lf 51131384569877) (lf 954848890426392604) (lf 51131384569877) (lf 51131384569877)) (node (lf 5704851525) (lf 882782499758440460) (lf 5704851525) (lf 5704851525)) (node (lf 16040911047) (lf 129754989428796) (lf 16040911047) (lf 16040911047)) (lf 3490127)) (node (node (lf 12282306727) (lf 7822239236948668891180) (lf 12282306727) (lf 12282306727)) (node (lf 7315431437) (lf 9002920916466635718676) (lf 7315431437) (lf 7315431437)) (node (lf 16846315699) (lf 120960238452816) (lf 16846315699) (lf 16846315699)) (lf 13086654488))) (node (node (node (lf 13221601413) (lf 109964249645128) (lf 13221601413) (lf 13221601413)) (node (lf 33538661834789) (lf 1135007169977909302) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951430) (lf 8707691956389057855526) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224653533)) (node (node (lf 46732801155093) (lf 109956397858840) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399648923) (lf 1004423676470984774) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 7674728341350577111096) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178789)) (node (node (lf 6936696433977169445004) (lf 9150359772062875484200) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821735768159698950) (lf 9396092940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 114362363281476) (lf 1925227) (lf 1925227)) (lf 3539291)) (node (node (lf 7046897705) (lf 9150485875051465343020) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192783) (lf 846767993437601828) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104664461525) (lf 14764802140) (lf 139104664461525) (lf 139104664461525)) (lf 954870333855924252))) (node (node (node (lf 13490266245) (lf 116555749425219) (lf 13490266245) (lf 13490266245)) (node (lf 93091568025198314593337380) (lf 1135017065582559304) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029609626) (lf 8707691958588081111082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105595)) (node (node (lf 5838675991) (lf 9297915703657241051164) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 765688905285795852) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 114361557975096) (lf 1990885) (lf 1990885)) (lf 3391797)) (node (node (lf 1269911) (lf 900812289685913640) (lf 1269911) (lf 1269911)) (node (lf 13490512069) (lf 1098959680723779604) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 7674755370644922777670) (lf 8389533805) (lf 8389533805)) (lf 3342697)) (node (node (lf 3020251149) (lf 9150548925446248644652) (lf 3020251149) (lf 3020251149)) (node (lf 102158438002440724053245970) (lf 1098976173398310948) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16712130743) (lf 1116999921246863400)))) (node (node (node (node (lf 90119) (lf 1135014320024813612) (lf 90119) (lf 90119)) (node (lf 129754989961356) (lf 981894675969933364) (lf 129754989961356) (lf 129754989961356)) (node (lf 51132995624981) (lf 107759119400996) (lf 51132995624981) (lf 51132995624981)) (lf 8389615707)) (node (node (lf 11610988677) (lf 85769423388696) (lf 11610988677) (lf 11610988677)) (node (lf 1515577) (lf 1135043453861691504) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 9002857882564526833714) (lf 68725718556701) (lf 68725718556701)) (lf 1056865)) (node (node (lf 10537361547) (lf 819740901605031964) (lf 10537361547) (lf 10537361547)) (node (lf 499769) (lf 828739304229896204) (lf 499769) (lf 499769)) (node (lf 7315693605) (lf 9002902924058358759484) (lf 7315693605) (lf 7315693605)) (lf 3342661)) (node (node (lf 29140078370853) (lf 900814488306352172) (lf 29140078370853) (lf 29140078370853)) (node (lf 7315480645) (lf 9002857866071852417044) (lf 7315480645) (lf 7315480645)) (node (lf 111225898279995991999184976) (lf 9002956974950468698186) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3441021))) (node (node (node (lf 1335443) (lf 900827140072210486) (lf 1335443) (lf 1335443)) (node (lf 133603213631667) (lf 1117015860944044084) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 852004) (lf 134704470204565) (lf 134704470204565)) (lf 68726792364093)) (node (node (lf 12013707411) (lf 1135001672419213336) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297257) (lf 1004413779926663224) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135028616763703452) (lf 1098976173398753330) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 9298140883638609985564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 8707754992490189996044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 1062952873401057340) (lf 15503777959) (lf 15503777959)) (lf 3391829)) (node (node (lf 15503646887) (lf 9150404810258172526636) (lf 15503646887) (lf 15503646887)) (node (lf 12249124504285802430476) (lf 9002947938064399990804) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 68727597867093) (lf 990906274210873424) (lf 68727597867093) (lf 68727597867093)) (lf 116561319460888))) (node (node (node (lf 4765048839) (lf 109964249923656) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412517) (lf 9150539925943575281722) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 107763280150566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664395965)) (node (node (lf 117108525670547) (lf 7516831768) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260044443) (lf 1062972121162809418) (lf 138001260044443) (lf 138001260044443)) (node (lf 1013431976714698912) (lf 8707746009480191049784) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326245)) (node (node (lf 8117414155484147122316) (lf 900812289283096616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035937878814244998) (lf 8707854071681992327180) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 8117513256112264724548) (lf 16040960235) (lf 16040960235)) (lf 3440993)) (node (node (lf 10994736873683535806474) (lf 1008900880974069804) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192777) (lf 846770192460890148) (lf 62128917192777) (lf 62128917192777)) (node (lf 1117027414004498644) (lf 16375513192) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 107212853608476))) (node (node (node (lf 5033271307) (lf 1008923977362178134) (lf 5033271307) (lf 5033271307)) (node (lf 11437512781245968695334) (lf 136347495825486) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6510321755) (lf 107763548586026) (lf 6510321755) (lf 6510321755)) (lf 2056439)) (node (node (lf 12282159239) (lf 7379472334386467536924) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 909804095509135372) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 115461069619256) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 2214830105) (lf 9298059825442386935848) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 6789203541226405904404) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 114362497499206) (lf 139104127590573) (lf 139104127590573)) (lf 3482023)) (node (node (lf 4094009381) (lf 9298140892434703007788) (lf 4094009381) (lf 4094009381)) (node (lf 133605092925651) (lf 936849882931986468) (lf 133605092925651) (lf 133605092925651)) (lf 16577650871) (lf 900814494413422636)))) (node (node (node (node (lf 1106053) (lf 13086867508) (lf 1106053) (lf 1106053)) (node (lf 1949866) (lf 119852807864372) (lf 1949866) (lf 1949866)) (node (lf 51132995510293) (lf 936859778536783908) (lf 51132995510293) (lf 51132995510293)) (lf 8255266875)) (node (node (lf 5301723143) (lf 900812289282998296) (lf 5301723143) (lf 5301723143)) (node (lf 3825655849) (lf 122608700391460) (lf 3825655849) (lf 3825655849)) (node (lf 123709890977949) (lf 8707746006181656166450) (lf 123709890977949) (lf 123709890977949)) (lf 3162371)) (node (node (lf 14698111123) (lf 9150422815860589019164) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 7453331359479384997900) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9002920938456868274236) (lf 16443613413) (lf 16443613413)) (lf 3539273)) (node (node (lf 88255274414894044227608610) (lf 981879282806980652) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7315480589) (lf 107762072190996) (lf 7315480589) (lf 7315480589)) (node (lf 8255332403) (lf 134153975529546) (lf 8255332403) (lf 8255332403)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 107214598438966) (lf 2483134469) (lf 2483134469)) (node (lf 1089973376620322978) (lf 837769593765707830) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098995421161226388) (lf 129749620686884) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 114852675792889672121417788)) (node (node (lf 12013756563) (lf 7516618776) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475176) (lf 14966816828) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 7674692312553558081592) (lf 778327) (lf 778327)) (lf 3375389)) (node (node (lf 103914386186381) (lf 6862963506918730334248) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 8707773006888699510796) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 7674755369545411149892) (lf 62129454227529) (lf 62129454227529)) (lf 3473751)) (node (node (lf 31338833174565) (lf 9150422824656682041388) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465358) (lf 9932963860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434528969722038816768052) (lf 1098992666073170000) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 136352529055768))) (node (node (node (lf 11208417415) (lf 123158389325902) (lf 11208417415) (lf 11208417415)) (node (lf 64325524332597) (lf 1008916274136858696) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357961242) (lf 7674755353052736733222) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345000124)) (node (node (lf 116558702747794) (lf 117655261069336) (lf 116558702747794) (lf 116558702747794)) (node (lf 1126003273486385306) (lf 14967079004) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 876645) (lf 8707755016679445807160) (lf 876645) (lf 876645)) (lf 3162411)) (node (node (lf 270351) (lf 92366493351976) (lf 270351) (lf 270351)) (node (lf 44535120453701) (lf 828743699055018004) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 13154189380) (lf 16040943819) (lf 16040943819)) (lf 3539297)) (node (node (lf 15772000427) (lf 7896161321232462676012) (lf 15772000427) (lf 15772000427)) (node (lf 50033618231379) (lf 93465468026916) (lf 50033618231379) (lf 50033618231379)) (lf 8121147507) (lf 774711499381112872))) (node (node (node (lf 11476770955) (lf 1008926176385433690) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957911) (lf 1008922872280514644) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 8707800044979138199594) (lf 51133398294557) (lf 51133398294557)) (lf 1958111)) (node (node (lf 10330428900450345598996) (lf 8264916049926136627228) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107741) (lf 1098955282677268492) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 134152767569976) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 6509830169) (lf 1116985074618318888) (lf 6509830169) (lf 6509830169)) (node (lf 6107521035) (lf 7674647256766074994708) (lf 6107521035) (lf 6107521035)) (node (lf 138554371817644) (lf 8707809067571555745862) (lf 138554371817644) (lf 138554371817644)) (lf 3342709)) (node (node (lf 7315365933) (lf 1116987273641852972) (lf 7315365933) (lf 7315365933)) (node (lf 133605361377491) (lf 1098979471933243428) (lf 133605361377491) (lf 133605361377491)) (lf 13872496543863466164280) (lf 954857689941966892)))) (node (node (node (node (lf 1597573) (lf 123158389325876) (lf 1597573) (lf 1597573)) (node (lf 925737) (lf 138546787237940) (lf 925737) (lf 925737)) (node (lf 121510330785989) (lf 1098989367538040868) (lf 121510330785989) (lf 121510330785989)) (lf 16846315739)) (node (node (lf 1712289) (lf 819749693805658136) (lf 1712289) (lf 1712289)) (node (lf 3825639465) (lf 1004410480183771174) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 111062620389426) (lf 139103322218709) (lf 139103322218709)) (lf 3293443)) (node (node (lf 8043618171440365453450) (lf 900805694897848348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 7453367388276404027404) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8707800054874742849596) (lf 1892455) (lf 1892455)) (lf 3391821)) (node (node (lf 1368103) (lf 1135001672419278892) (lf 1368103) (lf 1368103)) (node (lf 7315628113) (lf 108861583835156) (lf 7315628113) (lf 7315628113)) (node (lf 16443662547) (lf 9003074068540780544074) (lf 16443662547) (lf 16443662547)) (lf 3539327))) (node (node (node (lf 1155205) (lf 954870335869190202) (lf 1155205) (lf 1155205)) (node (lf 33538930286643) (lf 954863184077553718) (lf 33538930286643) (lf 33538930286643)) (node (lf 12617996332616565440534) (lf 8707664934791293583398) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 139105067180253)) (node (node (lf 1220629) (lf 1116992771199516696) (lf 1220629) (lf 1220629)) (node (lf 11584825526706189451290) (lf 14966882372) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1827031) (lf 8707709980683172020280) (lf 1827031) (lf 1827031)) (lf 3490077)) (node (node (lf 103914386137229) (lf 7895981175048344272936) (lf 103914386137229) (lf 103914386137229)) (node (lf 47833655336967) (lf 936825695286984716) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500509225) (lf 909834883848290372) (lf 66527500509225) (lf 66527500509225)) (lf 3391835)) (node (node (lf 57728185999399) (lf 7896107278036934131756) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510223439) (lf 1062930883168501780) (lf 6510223439) (lf 6510223439)) (node (lf 139104664576213) (lf 129756465823826) (lf 139104664576213) (lf 139104664576213)) (lf 107212853116956))) (node (node (node (lf 1646727) (lf 963886881576763476) (lf 1646727) (lf 1646727)) (node (lf 33538661720085) (lf 954873079682203720) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439131) (lf 11140923430) (lf 121510733439131) (lf 121510733439131)) (lf 1056887)) (node (node (lf 1237015) (lf 138546787516440) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 7231790286609372577804) (lf 4094124077) (lf 4094124077)) (node (lf 942187) (lf 8117477220718175928376) (lf 942187) (lf 942187)) (lf 3162419)) (node (node (lf 10551960966120767406094) (lf 9150404808059149271080) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1477224663142154308) (lf 936830091722522644) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15772246187) (lf 8707854102468317904964) (lf 15772246187) (lf 15772246187)) (lf 3309923)) (node (node (lf 8633913990596238000266) (lf 9298113870836938735660) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033483997203) (lf 882803388063301668) (lf 50033483997203) (lf 50033483997203)) (lf 7986667575) (lf 981891932425502760))) (node (node (node (lf 13624500363) (lf 123158389456992) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 1135023662652325972) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 1062942977796407338) (lf 6510321749) (lf 6510321749)) (lf 8658067569)) (node (node (lf 1261038684137005076) (lf 837755296490618908) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 139100906021037) (lf 8707628891700623392780) (lf 139100906021037) (lf 139100906021037)) (node (lf 8929278100447367282850) (lf 7674728343549600366652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)) (node (node (lf 1843361) (lf 9150548923247225389096) (lf 1843361) (lf 1843361)) (node (lf 119860392116362) (lf 6936804515414115024916) (lf 119860392116362) (lf 119860392116362)) (node (lf 7584211023) (lf 134153707094086) (lf 7584211023) (lf 7584211023)) (lf 3449251)) (node (node (lf 103915460059277) (lf 954863182198259764) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929206034056162730178) (lf 12616957988) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 141303956283577) (lf 1008900885470511148))))) (node (node (node (node (node (lf 90117) (lf 107213927350316) (lf 90117) (lf 90117)) (node (lf 129754989961386) (lf 1116994970222805044) (lf 129754989961386) (lf 129754989961386)) (node (lf 1744981) (lf 936856480001851428) (lf 1744981) (lf 1744981)) (lf 140754200477880)) (node (node (lf 10537246859) (lf 1135043458626453624) (lf 10537246859) (lf 10537246859)) (node (lf 1107986675685277846) (lf 1008926170815397978) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057693) (lf 828760194950823986) (lf 68725987057693) (lf 68725987057693)) (lf 1056889)) (node (node (lf 6107144219) (lf 85769423585308) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198940) (lf 7674674273965792755724) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258149) (lf 108864268189756) (lf 7047258149) (lf 7047258149)) (lf 3195205)) (node (node (lf 1368227) (lf 9298275998224501112872) (lf 1368227) (lf 1368227)) (node (lf 7315529803) (lf 8707691946493453205524) (lf 7315529803) (lf 7315529803)) (node (lf 7584194665) (lf 936859780147445834) (lf 7584194665) (lf 7584194665)) (lf 3219847))) (node (node (node (lf 1204363) (lf 136347495456820) (lf 1204363) (lf 1204363)) (node (lf 92487031319405306755432466) (lf 1008926169741606964) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206597) (lf 1098992666072973348) (lf 134705007206597) (lf 134705007206597)) (lf 68727329366109)) (node (node (lf 5570453523) (lf 1008900880973791256) (lf 5570453523) (lf 5570453523)) (node (lf 3825541145) (lf 1004413778987139114) (lf 3825541145) (lf 3825541145)) (node (lf 1008927827197329564) (lf 120958225186866) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326229)) (node (node (lf 51131384569869) (lf 9150539909450900865052) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115941660810297348) (lf 8707745985290935238668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 134153036005436) (lf 16040911015) (lf 16040911015)) (lf 3162451)) (node (node (lf 11342766215) (lf 7896026213243641315372) (lf 11342766215) (lf 11342766215)) (node (lf 7315628045) (lf 114359142055956) (lf 7315628045) (lf 7315628045)) (node (lf 16309182643) (lf 13959495760) (lf 16309182643) (lf 16309182643)) (lf 107214597963800))) (node (node (node (lf 13221666949) (lf 954873085252239432) (lf 13221666949) (lf 13221666949)) (node (lf 33538661834773) (lf 900822185290563642) (lf 33538661834773) (lf 33538661834773)) (node (lf 999917328870719638) (lf 846767996390572070) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304224653501)) (node (node (lf 46732801187861) (lf 109958679560216) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399583387) (lf 1004418179181199434) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095471648) (lf 107764488110136) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3195173)) (node (node (lf 8117288054694580748428) (lf 9297933724652820332584) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023060679) (lf 129751768203276) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 936856481612562500) (lf 7315742795) (lf 7315742795)) (lf 3318163)) (node (node (lf 12416524455) (lf 9298059827641410191404) (lf 12416524455) (lf 12416524455)) (node (lf 6510223433) (lf 11140382756) (lf 6510223433) (lf 6510223433)) (node (lf 9298276040563618513108) (lf 129757136912476) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 963877533110681628))) (node (node (node (lf 1646761) (lf 116561319690324) (lf 1646761) (lf 1646761)) (node (lf 93091568025198314593337364) (lf 116555749425230) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956382669815962) (lf 103365502009386) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105591)) (node (node (lf 5838921751) (lf 774704901304713244) (lf 5838921751) (lf 5838921751)) (node (lf 33539064438813) (lf 828739301008506892) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 936849884542795832) (lf 1876163) (lf 1876163)) (lf 3424565)) (node (node (lf 1826971) (lf 8265042157312772997160) (lf 1826971) (lf 1826971)) (node (lf 14027399367) (lf 7231871355800711905300) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 7748542346939895201862) (lf 7584194605) (lf 7584194605)) (lf 3285391)) (node (node (lf 7315234859) (lf 9298122878036193493036) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020455122562727954) (lf 846777889042399268) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880279) (lf 107213926858796)))) (node (node (node (node (lf 155655) (lf 107214597963828) (lf 155655) (lf 155655)) (node (lf 16040419495) (lf 109958679560244) (lf 16040419495) (lf 16040419495)) (node (lf 64327135158341) (lf 1062957271447273508) (lf 64327135158341) (lf 64327135158341)) (lf 8389615675)) (node (node (lf 11611119757) (lf 774711497837576216) (lf 11611119757) (lf 11611119757)) (node (lf 3825655861) (lf 122604942032908) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 7305793456577180106802) (lf 8389369885) (lf 8389369885)) (lf 17249050873)) (node (node (lf 12550643867) (lf 7379535384781250838556) (lf 12550643867) (lf 12550643867)) (node (lf 1441222253529727008) (lf 8707691942095406694412) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7852564549) (lf 111063291478076) (lf 7852564549) (lf 7852564549)) (lf 3162439)) (node (node (lf 29140078338053) (lf 94563234906156) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033730061) (lf 7305793440084505690132) (lf 5033730061) (lf 5033730061)) (node (lf 1990771) (lf 120959835799626) (lf 1990771) (lf 1990771)) (lf 3506557))) (node (node (node (lf 1597587) (lf 107214598160438) (lf 1597587) (lf 1597587)) (node (lf 133602945163411) (lf 136347495825460) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098999269653364932) (lf 15838576676) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852675792889672658419804)) (node (node (lf 14161191059) (lf 100059182432280) (lf 14161191059) (lf 14161191059)) (node (lf 12416630952) (lf 14966784056) (lf 12416630952) (lf 12416630952)) (node (lf 1135030266232471708) (lf 9003074055346641010738) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3473689)) (node (node (lf 85837127663780156267462668) (lf 1008892085954936860) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670170696942895236) (lf 7674755338759085572108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 9003074060844199149628) (lf 66528037642343) (lf 66528037642343)) (lf 3359063)) (node (node (lf 8486322021408760414342) (lf 9297978762848117375020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 115458653700116) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867061) (lf 8707854109065387671632) (lf 68727597867061) (lf 68727597867061)) (lf 119859854393368))) (node (node (node (lf 1237127) (lf 116561319460942) (lf 1237127) (lf 1237127)) (node (lf 64324987412501) (lf 9298113878533520130106) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 8707745999584586399782) (lf 1794139) (lf 1794139)) (lf 139104127525053)) (node (node (lf 117108525670533) (lf 1008922871206674456) (lf 117108525670533) (lf 117108525670533)) (node (lf 846779546229620890) (lf 14966980688) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1153045214564941984) (lf 7674737348549831868472) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162407)) (node (node (lf 8117414157133615890572) (lf 954855485616848936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466154191170060422) (lf 9003001976861882023948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 8707809066472044118084) (lf 16846266603) (lf 16846266603)) (lf 3473761)) (node (node (lf 90068884532266470469812234) (lf 94565516820524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206729) (lf 882798990016725028) (lf 15101206729) (lf 15101206729)) (node (lf 1135041812513980628) (lf 134156257230956) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1116999920441557020))) (node (node (node (lf 2885804043) (lf 117660831318102) (lf 2885804043) (lf 2885804043)) (node (lf 11437512781245968695318) (lf 138546787516494) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057755) (lf 108863060230186) (lf 68725987057755) (lf 68725987057755)) (lf 2056431)) (node (node (lf 14429642887) (lf 774704903049543708) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 9395535884) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 120958627840056) (lf 1892547) (lf 1892547)) (lf 3522871)) (node (node (lf 270365) (lf 954855485617061928) (lf 270365) (lf 270365)) (node (lf 6107553867) (lf 6936777493816350752788) (lf 6107553867) (lf 6107553867)) (node (lf 138554371817700) (lf 936857581124190278) (lf 138554371817700) (lf 138554371817700)) (lf 3178869)) (node (node (lf 3020201997) (lf 1008900882047959084) (lf 3020201997) (lf 3020201997)) (node (lf 118211795902611) (lf 12348489764) (lf 118211795902611) (lf 118211795902611)) (lf 2039929) (lf 900827139401121836)))) (node (node (node (node (lf 1138821) (lf 116561319460916) (lf 1138821) (lf 1138821)) (node (lf 1949862) (lf 123151745400884) (lf 1949862) (lf 1949862)) (node (lf 64327672045589) (lf 13556596772) (lf 64327672045589) (lf 64327672045589)) (lf 8255135803)) (node (node (lf 1319053) (lf 92366493253656) (lf 1319053) (lf 1319053)) (node (lf 3825655833) (lf 122609103093796) (lf 3825655833) (lf 3825655833)) (node (lf 139103053766869) (lf 9002893911361545863218) (lf 139103053766869) (lf 139103053766869)) (lf 3187075)) (node (node (lf 12550627467) (lf 9297996768450533867548) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 7674692288364302270476) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 114361826410556) (lf 15906676933) (lf 15906676933)) (lf 3162443)) (node (node (lf 88255274378863047984037892) (lf 1008900880973856812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241787973) (lf 882786897804951572) (lf 6241787973) (lf 6241787973)) (node (lf 7718199347) (lf 8707854105766852788298) (lf 7718199347) (lf 7718199347)) (lf 3408255))) (node (node (node (lf 2483200005) (lf 1116999922186387510) (lf 2483200005) (lf 2483200005)) (node (lf 1089971177395601554) (lf 900819988549009462) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002017000365523092) (lf 134148204068900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 114852675792886373586534460)) (node (node (lf 14161240211) (lf 136347495333912) (lf 14161240211) (lf 14161240211)) (node (lf 16644513960) (lf 1004411581708681284) (lf 16644513960) (lf 16644513960)) (node (lf 778319) (lf 103366441533496) (lf 778319) (lf 778319)) (lf 3391773)) (node (node (lf 121506572230797) (lf 7379472340983537303592) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630151028807) (lf 9002920912068589207564) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738633) (lf 7748542345840383574084) (lf 66527500738633) (lf 66527500738633)) (lf 3490135)) (node (node (lf 57727112241189) (lf 9297996777246626889772) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 129752305074196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676543674628493180980) (lf 9003074071839315427408) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 138551552344088))) (node (node (node (lf 13355901063) (lf 13087146062) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 109958679609416) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357895706) (lf 8707773021182350671910) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872513899808129212)) (node (node (lf 116558232961156) (lf 123152819290136) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126002723126591642) (lf 1826920) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942181) (lf 9002902921859335503928) (lf 942181) (lf 942181)) (lf 3195179)) (node (node (lf 221207) (lf 1116985074618105896) (lf 221207) (lf 221207)) (node (lf 57729259987013) (lf 846758097832935444) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 129755526299716) (lf 16040943787) (lf 16040943787)) (lf 3162467)) (node (node (lf 102815948431499) (lf 8265096202707324796972) (lf 102815948431499) (lf 102815948431499)) (node (lf 63227757764691) (lf 1062942977795899428) (lf 63227757764691) (lf 63227757764691)) (lf 8121147495) (lf 878296496611885096))) (node (node (node (lf 13624254603) (lf 119859854573658) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669491) (lf 9150593983432754987092) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369947) (lf 11409358890) (lf 8389369947) (lf 8389369947)) (lf 1153058960071049438)) (node (node (lf 10330428900450345598996) (lf 774704905331245084) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661785629) (lf 6567788564747913576460) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925283) (lf 8707854095871248138296) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 794657) (lf 8265096200508301541416) (lf 794657) (lf 794657)) (node (lf 58829979607051) (lf 97866467393556) (lf 58829979607051) (lf 58829979607051)) (node (lf 1135037413930598572) (lf 120959567364166) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3252619)) (node (node (lf 7315234829) (lf 1135001672419770412) (lf 7315234829) (lf 7315234829)) (node (lf 120410953375891) (lf 882808885621522468) (lf 120410953375891) (lf 120410953375891)) (lf 13872528070710259417144) (lf 954870334929666092)))) (node (node (node (node (lf 1138823) (lf 10939662388) (lf 1138823) (lf 1138823)) (node (lf 167133283975208) (lf 1008922871206674484) (lf 167133283975208) (lf 167133283975208)) (node (lf 134705007206611) (lf 13959299108) (lf 134705007206611) (lf 134705007206611)) (lf 16846250203)) (node (node (lf 13959954572) (lf 900814488306286616) (lf 13959954572) (lf 13959954572)) (node (lf 3825639449) (lf 1004413778718703654) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 114361155321906) (lf 123709890928797) (lf 123709890928797)) (lf 3318163)) (node (node (lf 1286173) (lf 1008892084881047580) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 7674728317161321299980) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 9002947960054632546364) (lf 7047274567) (lf 7047274567)) (lf 3457357)) (node (node (lf 10846928731713944436742) (lf 6863008545114027376684) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7315529741) (lf 8707754996888236507156) (lf 7315529741) (lf 7315529741)) (node (lf 16443662515) (lf 115462680232016) (lf 16443662515) (lf 16443662515)) (lf 107212852920344))) (node (node (node (lf 1220741) (lf 1008913531397734458) (lf 1220741) (lf 1220741)) (node (lf 31339638579237) (lf 963870383332311094) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248672278) (lf 6936804525309719674918) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139105067180221)) (node (node (lf 15944596496389) (lf 1135007169977434136) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104750433446281242) (lf 1062972120760156228) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1843297) (lf 9002857885863061717048) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 121506572181645) (lf 8043555127638289121320) (lf 121506572181645) (lf 121506572181645)) (node (lf 56629748359175) (lf 8707800028486463782924) (lf 56629748359175) (lf 56629748359175)) (node (lf 108807751488355205487820840) (lf 8707773037675025088580) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3440987)) (node (node (lf 3825541157) (lf 8043681230626878980140) (lf 3825541157) (lf 3825541157)) (node (lf 7583965263) (lf 1098959680724336660) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028069) (lf 134154512400466) (lf 139104933028069) (lf 139104933028069)) (lf 878301993364799516))) (node (node (node (lf 13490266247) (lf 981901280086278228) (lf 13490266247) (lf 13490266247)) (node (lf 64325524299813) (lf 963880278936961096) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675210) (lf 129753513033766) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007735)) (node (node (lf 1677910035) (lf 6346436651858344083484) (lf 1677910035) (lf 1677910035)) (node (lf 4094124061) (lf 7453151215494289850380) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 909828286778523704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195187)) (node (node (lf 1319067) (lf 7379535391378320605224) (lf 1319067) (lf 1319067)) (node (lf 1477237857751474246) (lf 9932406804) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1941613) (lf 9003002007648207601732) (lf 1941613) (lf 1941613)) (lf 3342691)) (node (node (lf 1417261) (lf 8043744281021662281772) (lf 1417261) (lf 1417261)) (node (lf 63227623530515) (lf 936846584397053988) (lf 63227623530515) (lf 63227623530515)) (lf 16712130803) (lf 1008913530189774888))) (node (node (node (lf 909820593553113227) (lf 1117015865977405536) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 135801968418983) (lf 8265123247394833252438) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 9003074050948594499626) (lf 68725987057749) (lf 68725987057749)) (lf 8658067553)) (node (node (lf 1269787) (lf 900805692213329948) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 7305712370893166362636) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 107764756545596) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 303139) (lf 981877085260431400) (lf 303139) (lf 303139)) (node (lf 128656485138570) (lf 7674674278363839266836) (lf 128656485138570) (lf 128656485138570)) (node (lf 1958123) (lf 1062958370959196230) (lf 1958123) (lf 1958123)) (lf 3473785)) (node (node (lf 130304812884139) (lf 100063074762804) (lf 130304812884139) (lf 130304812884139)) (node (lf 8043744303020015894674) (lf 103361072824356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140754200477940) (lf 1008913530458210348))))) (node (node (node (node (node (lf 155653) (lf 1116987276527599660) (lf 155653) (lf 155653)) (node (lf 129753983303820) (lf 1135009369000722484) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995625029) (lf 13153894436) (lf 51132995625029) (lf 51132995625029)) (lf 140754200461496)) (node (node (lf 11610988683) (lf 774704900767711256) (lf 11610988683) (lf 11610988683)) (node (lf 1107986675685179542) (lf 1117015860944175200) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8389369941) (lf 8707691962986127622194) (lf 8389369941) (lf 8389369941)) (lf 8657969249)) (node (node (lf 6107389979) (lf 1116978477548339228) (lf 6107389979) (lf 6107389979)) (node (lf 1135011022429847708) (lf 101164465455116) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852630117) (lf 8117459208518689669180) (lf 7852630117) (lf 7852630117)) (lf 3260741)) (node (node (lf 1400995) (lf 819749693805723692) (lf 1400995) (lf 1400995)) (node (lf 5436432397) (lf 103364025614356) (lf 5436432397) (lf 5436432397)) (node (lf 7584194641) (lf 8707800062571324244042) (lf 7584194641) (lf 7584194641)) (lf 3391869))) (node (node (node (lf 1335435) (lf 136352529055796) (lf 1335435) (lf 1335435)) (node (lf 92487031319406406267060242) (lf 1117012562409111604) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510330671253) (lf 14093533220) (lf 121510330671253) (lf 121510330671253)) (lf 68727329366077)) (node (node (lf 10134659219) (lf 94565516541976) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 1004413779524010034) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 11946229810) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3375385)) (node (node (lf 85837127537679366701088780) (lf 9298113862040845713436) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026937276696404162) (lf 9002893890470824935436) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781959) (lf 990895279094595644) (lf 16577781959) (lf 16577781959)) (lf 3277139)) (node (node (lf 15503532199) (lf 8264961094718503436332) (lf 15503532199) (lf 15503532199)) (node (lf 12249052440094292082700) (lf 936830093333495828) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 9224480056519836713138) (lf 129756331606096) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 109964249595928))) (node (node (node (lf 1105927) (lf 1008916280780783688) (lf 1105927) (lf 1105927)) (node (lf 64325524299827) (lf 900822187572265018) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 7453367402570055188518) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139104664527069)) (node (node (lf 83418980840614172431630340) (lf 1117002666804314136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001394393259) (lf 14966931530) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450596896) (lf 8117450199120411656248) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3260709)) (node (node (lf 8117414157133615939732) (lf 819747494782468136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575462789314) (lf 134149814779916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315742763) (lf 8707800059272789360708) (lf 7315742763) (lf 7315742763)) (lf 3375457)) (node (node (lf 12349415590) (lf 954857684640317484) (lf 12349415590) (lf 12349415590)) (node (lf 7583965257) (lf 91266444738596) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982863588) (lf 134155183489116) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 981891931620196380))) (node (node (node (lf 109962438164612) (lf 1117009268907638868) (lf 109962438164612) (lf 109962438164612)) (node (lf 93091568025198314593222676) (lf 117655261069390) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810525) (lf 8707709972986590625834) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 12282159251) (lf 6715389547731715719196) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 846753699786424332) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 8707800052675719594040) (lf 1876131) (lf 1876131)) (lf 3359031)) (node (node (lf 122056529363094) (lf 900812291967615016) (lf 122056529363094) (lf 122056529363094)) (node (lf 14027399365) (lf 91269397528596) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 111063962566726) (lf 8389500973) (lf 8389500973)) (lf 3441009)) (node (node (lf 24741897609229) (lf 981879284283686956) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020456222074355730) (lf 882806686598234148) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577880247) (lf 878301994438541356)))) (node (node (node (node (lf 155659) (lf 107214866432052) (lf 155659) (lf 155659)) (node (lf 1392806) (lf 1117002666804314164) (lf 1392806) (lf 1392806)) (node (lf 46734814781461) (lf 1098986069003108388) (lf 46734814781461) (lf 46734814781461)) (lf 8255332411)) (node (node (lf 774704907278172292) (lf 92362466721816) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772813337) (lf 14966423564) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890978005) (lf 7674728338052042227762) (lf 123709890978005) (lf 123709890978005)) (lf 17249050849)) (node (node (lf 14698127515) (lf 7822257242551085383708) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 9002839847275296391180) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 8117477222917199183932) (lf 7852564517) (lf 7852564517)) (lf 3424585)) (node (node (lf 55528894341157) (lf 954857684640104492) (lf 55528894341157) (lf 55528894341157)) (node (lf 7315628107) (lf 7453367392674450538516) (lf 7315628107) (lf 7315628107)) (node (lf 7852679251) (lf 13556842570) (lf 7852679251) (lf 7852679251)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 954870335600754742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133603213598867) (lf 138546787516468) (lf 133603213598867) (lf 133603213598867)) (node (lf 990909030104334484) (lf 16375513124) (lf 990909030104334484) (lf 990909030104334484)) (lf 114852675792889672658419772)) (node (node (lf 12013723795) (lf 109955995041816) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 1004410481660166204) (lf 16644513974) (lf 16644513974)) (node (lf 794719) (lf 7231970454783723536440) (lf 794719) (lf 794719)) (lf 3490073)) (node (node (lf 85837127663781805736230924) (lf 774711498374479912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026937276495052932) (lf 111060070252556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243913) (lf 108864805060676) (lf 62129454243913) (lf 62129454243913)) (lf 3408215)) (node (node (lf 1384489) (lf 7379535393577343860780) (lf 1384489) (lf 1384489)) (node (lf 61028331806791) (lf 8117513229723985657876) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528305913909) (lf 9003002014245277368400) (lf 66528305913909) (lf 66528305913909)) (lf 123158389325848))) (node (node (node (lf 1368199) (lf 117660831105102) (lf 1368199) (lf 1368199)) (node (lf 33538930286629) (lf 954873077803106376) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278219) (lf 7453376409769309945894) (lf 51133398278219) (lf 51133398278219)) (lf 9445872513900345131228)) (node (node (lf 85771907383428) (lf 116555749425176) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126003273486450858) (lf 14966997074) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9445746397716005126304) (lf 108863999754296) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211559)) (node (node (lf 270363) (lf 963862685005807656) (lf 270363) (lf 270363)) (node (lf 1035945575395639430) (lf 1062926485121990668) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 9002956971651933814852) (lf 15906726091) (lf 15906726091)) (lf 3490145)) (node (node (lf 12550774955) (lf 1116987273641574444) (lf 12550774955) (lf 12550774955)) (node (lf 15034097864) (lf 891806189405683748) (lf 15034097864) (lf 15034097864)) (node (lf 1135043461982748884) (lf 9003074078436385194076) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 1135014318951071772))) (node (node (node (lf 5033517067) (lf 1117010368419266646) (lf 5033517067) (lf 5033517067)) (node (lf 11437512781245968597014) (lf 8265105231896812109908) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332555816989) (lf 8707755008982864412714) (lf 53332555816989) (lf 53332555816989)) (lf 2056415)) (node (node (lf 14429905047) (lf 7822194192156302082076) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 990868890009763852) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 12348883000) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 6509830173) (lf 1008898681950814248) (lf 6509830173) (lf 6509830173)) (node (lf 7181295691) (lf 7231925398996240449556) (lf 7181295691) (lf 7181295691)) (node (lf 1135037413930598572) (lf 8707800060372300988486) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3277173)) (node (node (lf 7315234853) (lf 9150593961442522431532) (lf 7315234853) (lf 7315234853)) (node (lf 133605361361107) (lf 101162049536036) (lf 133605361361107) (lf 133605361361107)) (lf 66528306077753) (lf 94568939372588)))) (node (node (node (node (lf 1204357) (lf 117660831105076) (lf 1204357) (lf 1204357)) (node (lf 368681) (lf 7516831796) (lf 368681) (lf 368681)) (node (lf 64327135043605) (lf 990902974870536228) (lf 64327135043605) (lf 64327135043605)) (lf 16980599003)) (node (node (lf 1712269) (lf 1116985074618007576) (lf 1712269) (lf 1712269)) (node (lf 8120639543) (lf 1826852) (lf 8120639543) (lf 8120639543)) (node (lf 121510733455517) (lf 108863597101106) (lf 121510733455517) (lf 121510733455517)) (lf 3219847)) (node (node (lf 14698111115) (lf 900805692616146972) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 103363488743436) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 8117504244514963456060) (lf 16443547845) (lf 16443547845)) (lf 3260747)) (node (node (lf 88255274414891845003001860) (lf 94565516607532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315529797) (lf 8707745989688981749780) (lf 7315529797) (lf 7315529797)) (node (lf 16577896691) (lf 9003002010946742485066) (lf 16577896691) (lf 16577896691)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 1135014320695902262) (lf 4630683653) (lf 4630683653)) (node (lf 1089973376418857106) (lf 9150485880549023481910) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653250196) (lf 1099008059235991588) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139105067245805)) (node (node (lf 14161436819) (lf 900819985864507416) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 1004413780731969604) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 8117414170323392626744) (lf 1843423) (lf 1843423)) (lf 3440925)) (node (node (lf 121508719730843) (lf 774711500119310376) (lf 121508719730843) (lf 121508719730843)) (node (lf 43435608825863) (lf 114358605185036) (lf 43435608825863) (lf 43435608825863)) (node (lf 66528037642313) (lf 111063828348996) (lf 66528037642313) (lf 66528037642313)) (lf 3539287)) (node (node (lf 3825541159) (lf 900814488709169196) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 134150351650836) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 120960372670546) (lf 139104933028083) (lf 139104933028083)) (lf 878294296783290396))) (node (node (node (lf 13356032135) (lf 136352529055822) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 1117002666804363336) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439179) (lf 114360350015526) (lf 121510733439179) (lf 121510733439179)) (lf 9335178535360133824700)) (node (node (lf 954848892909928580) (lf 1117015860944044056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 15839518828) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 7674755362948341383224) (lf 876647) (lf 876647)) (lf 3211569)) (node (node (lf 221199) (lf 1134999473396023336) (lf 221199) (lf 221199)) (node (lf 57729796874311) (lf 882786895388770324) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250187) (lf 134153572876356) (lf 16846250187) (lf 16846250187)) (lf 3195235)) (node (node (lf 12550758539) (lf 954857686519414828) (lf 12550758539) (lf 12550758539)) (node (lf 47834460741651) (lf 828760191729549348) (lf 47834460741651) (lf 47834460741651)) (lf 8121147479) (lf 107213658423336))) (node (node (node (lf 11476885643) (lf 1117012567442522202) (lf 11476885643) (lf 11476885643)) (node (lf 101717107859607) (lf 9298167936022699835476) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 129753781469226) (lf 6241869853) (lf 6241869853)) (lf 2105473)) (node (node (lf 1261038683667218452) (lf 9150359765465805717532) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570745373) (lf 7231871351402665394188) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 1062950674377801784) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 1319069) (lf 954855487496159272) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 801722104512135188) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371768492) (lf 13288407110) (lf 138554371768492) (lf 138554371768492)) (lf 3375481)) (node (node (lf 59927477723173) (lf 9298276000423524368428) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605092909203) (lf 909830483788398628) (lf 133605092909203) (lf 133605092909203)) (lf 13872528070710125199416) (lf 963877534184423468)))) (node (node (node (node (lf 1204359) (lf 13087146036) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 116555749425204) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 990906273405468708) (lf 121510330785941) (lf 121510330785941)) (lf 16846119099)) (node (node (lf 1204243) (lf 94563234840600) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 14966636582) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 9002947954557074407474) (lf 139103322218653) (lf 139103322218653)) (lf 3326211)) (node (node (lf 33537050976269) (lf 85769423798300) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 107761535320076) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 120958896275516) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 10847144912192706764834) (lf 7379517379178834346028) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7315628101) (lf 111060607123476) (lf 7315628101) (lf 7315628101)) (node (lf 16577880275) (lf 945870277937086544) (lf 16577880275) (lf 16577880275)) (lf 94568939094040))) (node (node (node (lf 1613957) (lf 107214866874426) (lf 1613957) (lf 1613957)) (node (lf 31339638579221) (lf 1008906379606097974) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248573974) (lf 101166210285606) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 141304224719085)) (node (node (lf 29139004497941) (lf 900822184887795736) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104750433446215706) (lf 1004413780866187334) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12987084341976450695248) (lf 7305793459875714990136) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3490079)) (node (node (lf 121508719730837) (lf 8264916056523206393896) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834057990151) (lf 115458116829196) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807456308923179341512744) (lf 9002920942854914785348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473755)) (node (node (lf 7046766629) (lf 8265042159511796252716) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412361) (lf 9003074038853966594068) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104933028053) (lf 8707854110164899299410) (lf 139104933028053) (lf 139104933028053)) (lf 900827138327379996))) (node (node (node (lf 1384581) (lf 1008922877850550356) (lf 1384581) (lf 1384581)) (node (lf 64325524299797) (lf 1008916275210747976) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191345281055680184474) (lf 134151559610406) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1007727)) (node (node (lf 1677910023) (lf 7379454319987958022172) (lf 1677910023) (lf 1677910023)) (node (lf 8389107771) (lf 81373255860236) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 8707773031077955321912) (lf 1892581) (lf 1892581)) (lf 3277107)) (node (node (lf 1319063) (lf 837761897184313384) (lf 1319063) (lf 1319063)) (node (lf 1477237857751474244) (lf 81370840072212) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 8389501035) (lf 1062957271447568452) (lf 8389501035) (lf 8389501035)) (lf 3178857)) (node (node (lf 3020251173) (lf 8265105209906579554348) (lf 3020251173) (lf 3020251173)) (node (lf 63228026216531) (lf 11945787428) (lf 63228026216531) (lf 63228026216531)) (lf 16712130791) (lf 92369916395560))) (node (node (node (lf 1155085) (lf 1135030264486920288) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 1008923971792142422) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767837) (lf 6936804531906789441586) (lf 53332555767837) (lf 53332555767837)) (lf 1056893)) (node (node (lf 1946378259) (lf 85767141883932) (lf 1946378259) (lf 1946378259)) (node (lf 139100905906333) (lf 8117369110137863028748) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315726437) (lf 8117450201319434911804) (lf 7315726437) (lf 7315726437)) (lf 3522881)) (node (node (lf 319523) (lf 1008898683024703528) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 101165002326036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1958119) (lf 9003074066341757288518) (lf 1958119) (lf 1958119)) (lf 3506553)) (node (node (lf 130303739125901) (lf 1116992771199516724) (lf 130303739125901) (lf 130303739125901)) (node (lf 8929188018558074372242) (lf 1062952873400696868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1153058410315284664) (lf 94565516541987))))) (node (node (node (node (node (lf 286725) (lf 1116999921515298860) (lf 286725) (lf 286725)) (node (lf 1062952877763674252) (lf 954873077803057204) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327672045651) (lf 990899676335603748) (lf 64327672045651) (lf 64327672045651)) (lf 8389615723)) (node (node (lf 10537246853) (lf 900805692213133336) (lf 10537246853) (lf 10537246853)) (node (lf 1107986125593821334) (lf 1135030259722092640) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820701) (lf 9002839868166017318962) (lf 6241820701) (lf 6241820701)) (lf 1056881)) (node (node (lf 10537361555) (lf 1134992876326256668) (lf 10537361555) (lf 10537361555)) (node (lf 138551150084252) (lf 8117396131735627300876) (lf 138551150084252) (lf 138551150084252)) (node (lf 7315693637) (lf 8707755018878469062716) (lf 7315693637) (lf 7315693637)) (lf 3293509)) (node (node (lf 1466531) (lf 837764092583641132) (lf 1466531) (lf 1466531)) (node (lf 6241738821) (lf 8707709960891962720276) (lf 6241738821) (lf 6241738821)) (node (lf 7584161873) (lf 115462277578826) (lf 7584161873) (lf 7584161873)) (lf 3416479))) (node (node (node (lf 1597579) (lf 138551552344116) (lf 1597579) (lf 1597579)) (node (lf 102816619585683) (lf 123152819290164) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206549) (lf 14764703780) (lf 134705007206549) (lf 134705007206549)) (lf 68727329235005)) (node (node (lf 10403094675) (lf 1116987273641295896) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 14966734898) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 134152364916786) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3408153)) (node (node (lf 85837127663781805736280084) (lf 981870488190664732) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 954873085387358340) (lf 108861046964236) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 8707854098070271393852) (lf 16577781927) (lf 16577781927)) (lf 3342675)) (node (node (lf 12282290311) (lf 819749697698054188) (lf 12282290311) (lf 12282290311)) (node (lf 12249124504285802479628) (lf 8707800032884510294036) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 2007157) (lf 134154378182736) (lf 2007157) (lf 2007157)) (lf 13086867480))) (node (node (node (lf 2617368583) (lf 109962102440008) (lf 2617368583) (lf 2617368583)) (node (lf 29140480991253) (lf 9298059835337991585850) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 7674728331454972461094) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664527037)) (node (node (lf 83418980840616371454885892) (lf 123151745400856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816351084699) (lf 1004423676739420234) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564942032) (lf 882806689014251576) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309861)) (node (node (lf 8117414157133615939724) (lf 837761893560385576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 963880284776317062) (lf 990868890815528972) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7181262891) (lf 115461874925636) (lf 7181262891) (lf 7181262891)) (lf 3408225)) (node (node (lf 1400875) (lf 963864884029276204) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 828755793682972708) (lf 7584096337) (lf 7584096337)) (node (lf 1135043461982863572) (lf 15838576744) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1008913529384468508))) (node (node (node (lf 1138699) (lf 1135023667417153620) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 123152819290190) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 7674728333653995716650) (lf 53332555817045) (lf 53332555817045)) (lf 2105567)) (node (node (lf 14429642899) (lf 6862963500321660567580) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 882782497342259212) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 9002947957855609290808) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 1318945) (lf 9150485872852442087464) (lf 1318945) (lf 1318945)) (node (lf 114362699792580) (lf 8707628896098669903892) (lf 114362699792580) (lf 114362699792580)) (node (lf 139104127639725) (lf 8707773038774536716358) (lf 139104127639725) (lf 139104127639725)) (lf 3457393)) (node (node (lf 59926403964965) (lf 9150566939844758159404) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410953392339) (lf 891813885987192868) (lf 120410953392339) (lf 120410953392339)) (lf 16577781943) (lf 900814488306286627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964249595956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15973302438) (lf 1135017065582231604) (lf 15973302438) (lf 15973302438)) (node (lf 64327135158293) (lf 13288128548) (lf 64327135158293) (lf 64327135158293)) (lf 8255266907)) (node (node (lf 5301723147) (lf 819747494782369816) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136309) (lf 14966489108) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 107764085456946) (lf 139103322218715) (lf 139103322218715)) (lf 17249018081)) (node (node (lf 12550627475) (lf 837755300114546716) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 7231970430594467725324) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 8707773033276978577468) (lf 6778560549) (lf 6778560549)) (lf 3457353)) (node (node (lf 88253503491431971867082756) (lf 963864884029063212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6241738765) (lf 7674728321559367811092) (lf 6241738765) (lf 6241738765)) (node (lf 7852679219) (lf 129755928952906) (lf 7852679219) (lf 7852679219)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 1008913531129298998) (lf 1409392645) (lf 1409392645)) (node (lf 837769598262853778) (lf 1135043453861691444) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364884) (lf 1062970465587003428) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 114852675792889672658288700)) (node (node (lf 14161207443) (lf 116553870114840) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475176) (lf 1004413780195098684) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 7453331383668640809016) (lf 778331) (lf 778331)) (lf 3522841)) (node (node (lf 103914386186389) (lf 6715389554328785485864) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 8117477196528920117260) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 8707755023276515573828) (lf 66527500755017) (lf 66527500755017)) (lf 3424599)) (node (node (lf 2751782949) (lf 837764096207568940) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465414) (lf 120956211920916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329169461) (lf 1062963868517335120) (lf 68727329169461) (lf 68727329169461)) (lf 13087146008))) (node (node (node (lf 1630343) (lf 119859854393422) (lf 1630343) (lf 1630343)) (node (lf 33538930286613) (lf 963880277192065096) (lf 33538930286613) (lf 33538930286613)) (node (lf 104575551798932480008470554) (lf 108862791794726) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 9445872513900345131196)) (node (node (lf 954848892909928580) (lf 1117009263874179096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126003273486450842) (lf 1004423677276291154) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214564843680) (lf 891813888269008952) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227943)) (node (node (lf 270359) (lf 1008898681950601256) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 9003074034455920082956) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 120959433146436) (lf 15906726059) (lf 15906726059)) (lf 3514795)) (node (node (lf 11611234443) (lf 1135001672419491884) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 11408850980) (lf 1728595) (lf 1728595)) (lf 2023543) (lf 774711505823563816))) (node (node (node (lf 10403029131) (lf 1135024766928781398) (lf 10403029131) (lf 10403029131)) (node (lf 101717107957927) (lf 963886876006727764) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869909) (lf 111062083518506) (lf 6241869909) (lf 6241869909)) (lf 2023663)) (node (node (lf 963870385950048390) (lf 7895981168451274506268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 1062926485121433612) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 129754720993336) (lf 1990891) (lf 1990891)) (lf 3522875)) (node (node (lf 270361) (lf 92366493564968) (lf 270361) (lf 270361)) (node (lf 7181393995) (lf 7305712375291212873748) (lf 7181393995) (lf 7181393995)) (node (lf 130307833233580) (lf 115462009143366) (lf 130307833233580) (lf 130307833233580)) (lf 3309941)) (node (node (lf 4094009357) (lf 9298167914032467279916) (lf 4094009357) (lf 4094009357)) (node (lf 120410819158163) (lf 1062950674377408548) (lf 120410819158163) (lf 120410819158163)) (lf 13872528070710259515448) (lf 107213927071788)))) (node (node (node (node (lf 1335429) (lf 119859854393396) (lf 1335429) (lf 1335429)) (node (lf 925741) (lf 136347495546932) (lf 925741) (lf 925741)) (node (lf 12544308438262509764628) (lf 1062960569982205988) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16980598971)) (node (node (lf 14027071629) (lf 94561490010136) (lf 14027071629) (lf 14027071629)) (node (lf 66524279136281) (lf 122610311200804) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 8707755013380910923826) (lf 139103053766813) (lf 139103053766813)) (lf 3285391)) (node (node (lf 14698373275) (lf 8265042150715703230492) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 8707709956493916209164) (lf 1614019) (lf 1614019)) (node (lf 134156258156740) (lf 936852083566051388) (lf 134156258156740) (lf 134156258156740)) (lf 3342667)) (node (node (lf 88255274414894044026257412) (lf 1116987273641361452) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436383245) (lf 9002893894868871446548) (lf 5436383245) (lf 5436383245)) (node (lf 16846332147) (lf 1062960569982451786) (lf 16846332147) (lf 16846332147)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 900827140340645946) (lf 4630814725) (lf 4630814725)) (node (lf 8929061901273685835922) (lf 8265096208204882935862) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 97867675353126) (lf 1761367) (lf 1761367)) (lf 139105067245757)) (node (node (lf 7748434236364146507923) (lf 100063074762776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67624059232307) (lf 1004418178778546244) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827035) (lf 846777891995222072) (lf 1827035) (lf 1827035)) (lf 3473693)) (node (node (lf 103914654638229) (lf 7822194198753371848744) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630687899719) (lf 8117504218126684389388) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642281) (lf 8117477227315245695044) (lf 66528037642281) (lf 66528037642281)) (lf 3359067)) (node (node (lf 7046766631) (lf 7822320301741961707564) (lf 7046766631) (lf 7046766631)) (node (lf 5436465225) (lf 8707854076080038838292) (lf 5436465225) (lf 5436465225)) (node (lf 136905641320661) (lf 14093713490) (lf 136905641320661) (lf 136905641320661)) (lf 878296495806578716))) (node (node (node (lf 1384583) (lf 138551552344142) (lf 1384583) (lf 1384583)) (node (lf 64325255864341) (lf 1135017065582280776) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 936839988938145830) (lf 138003542139091) (lf 138003542139091)) (lf 9445872510601273245884)) (node (node (lf 116558702747780) (lf 136347495825432) (lf 116558702747780) (lf 116558702747780)) (node (lf 4094124085) (lf 16376389748) (lf 4094124085) (lf 4094124085)) (node (lf 942183) (lf 111063023042616) (lf 942183) (lf 942183)) (lf 3244337)) (node (node (lf 188431) (lf 819747498674798632) (lf 188431) (lf 188431)) (node (lf 57729796874309) (lf 909808493555646484) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 990899677141106756) (lf 16846250155) (lf 16846250155)) (lf 3260771)) (node (node (lf 15771984011) (lf 9150539918246993887276) (lf 15771984011) (lf 15771984011)) (node (lf 63228026200147) (lf 846774590507466788) (lf 63228026200147) (lf 63228026200147)) (lf 8121147447) (lf 954870334661230632))) (node (node (node (lf 13624369291) (lf 1135026965952036954) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669479) (lf 1117009263874408532) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 134151828045866) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 1261038684137005078) (lf 9297933718055750565916) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 103916399599773) (lf 8707610877302113878028) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990819) (lf 7453367414664683094076) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 15100813469) (lf 963862686750916648) (lf 15100813469) (lf 15100813469)) (node (lf 128657491845314) (lf 8707664924895688933396) (lf 128657491845314) (lf 128657491845314)) (node (lf 1957999) (lf 129755660517446) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 59926403915789) (lf 900819985864507444) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605361344659) (lf 936852081955274788) (lf 133605361344659) (lf 133605361344659)) (lf 136905775554745) (lf 981891932693938220)))) (node (node (node (node (lf 1335431) (lf 136347495333923) (lf 1335431) (lf 1335431)) (node (lf 32439284441139) (lf 1117009263874179124) (lf 32439284441139) (lf 32439284441139)) (node (lf 117112149942421) (lf 114356189265956) (lf 117112149942421) (lf 117112149942421)) (lf 2072701)) (node (node (lf 3422724115) (lf 954857684640038936) (lf 3422724115) (lf 3422724115)) (node (lf 31339638497305) (lf 1004423674323501094) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053717661) (lf 115460666966066) (lf 139103053717661) (lf 139103053717661)) (lf 3416479)) (node (node (lf 51129237020685) (lf 8265096193911231774748) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 8117450174931155845132) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 12617318460) (lf 6912794663) (lf 6912794663)) (lf 3457359)) (node (node (lf 10847144904496058220550) (lf 819749695416352812) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6241689613) (lf 8707773011286746021908) (lf 6241689613) (lf 6241689613)) (node (lf 16846315731) (lf 9002956978249003581520) (lf 16846315731) (lf 16846315731)) (lf 107213926793240))) (node (node (node (lf 10000375941) (lf 1116999922454822970) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864371) (lf 1116992771199991862) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 828753597881057318) (lf 135804116066455) (lf 135804116066455)) (lf 141304224719037)) (node (node (lf 46731190542357) (lf 102262098051096) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648939) (lf 14966898758) (lf 103916399648939) (lf 103916399648939)) (node (lf 12986944728738600452128) (lf 7453367412465659838520) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522847)) (node (node (lf 121508719730829) (lf 774711502401011752) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687883271) (lf 120955675049996) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751456828358694338600) (lf 7748569367438147846212) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490139)) (node (node (lf 57728185999397) (lf 900814490990870572) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434569) (lf 828753594659684388) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905641205973) (lf 9003002015344788996178) (lf 136905641205973) (lf 136905641205973)) (lf 107212853329948))) (node (node (node (lf 1646725) (lf 116555749425187) (lf 1646725) (lf 1646725)) (node (lf 64324987297813) (lf 1117002666804641864) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 101166478721066) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093889000144529899614)) (node (node (lf 3691192343) (lf 756690506821730332) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504349) (lf 8707529812508821061644) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 7748569360841078079544) (lf 1925349) (lf 1925349)) (lf 3326259)) (node (node (lf 1826977) (lf 9297996775047603634216) (lf 1826977) (lf 1826977)) (node (lf 114912455614661) (lf 1062930883167944724) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478765) (lf 9003074065242245660740) (lf 68726792478765) (lf 68726792478765)) (lf 3211625)) (node (node (lf 4094009387) (lf 963864885774172204) (lf 4094009387) (lf 4094009387)) (node (lf 50033618214931) (lf 97863514603556) (lf 50033618214931) (lf 50033618214931)) (lf 16712130775) (lf 107213658914856))) (node (node (node (lf 1946263563) (lf 136352529055856) (lf 1946263563) (lf 1946263563)) (node (lf 828762948696850582) (lf 1117010363386036310) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8389402717) (lf 7674674294856513683506) (lf 8389402717) (lf 8389402717)) (lf 8658034801)) (node (node (lf 1946378251) (lf 981870486713958428) (lf 1946378251) (lf 1946378251)) (node (lf 103916332482716) (lf 7231952416195958210572) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852597349) (lf 8707746011679214305340) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 352291) (lf 1116985074618597416) (lf 352291) (lf 352291)) (node (lf 5436432453) (lf 8117396136133673811988) (lf 5436432453) (lf 5436432453)) (node (lf 7584211049) (lf 7748569370736682729546) (lf 7584211049) (lf 7584211049)) (lf 3539321)) (node (node (lf 130304812884109) (lf 900822184887795764) (lf 130304812884109) (lf 130304812884109)) (node (lf 8929206032956583854226) (lf 1098981670956531748) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1153058410315284664) (lf 94568939651116))))))
set_option maxRecDepth 524288 in
private def p23695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6270ec5630ac227ba70dce1b0a1a14246af4e1b981614146064e1789f216d42b54e13816a1002115c02d01d208ac1414e119a820e8459a4e0980e60de2703c4b90aea00b40838164824b12b426181251bcb1d1c359c7870d65317e039837a9677060c6f24b2b9656351462f8d3096572cac1c5838916752cae6c283a116553806081845298bf0e441c48b1a8e9b01cc1be46198632084c02a834c87db18641f6845e8da71bec368c74f0e991b2e01f8def00591a86309810505751a7e25a849b09951a6e2d180b50465052e2ca84f90bba17220a4c14902b6052a063c24b082a027c06346978a060652033c06719d91a5601f80cc8d2700fc302c1390199180630286630c0109e60ed808c83eb1cac3c886a483270e5c67040678326019c6778513198609e467581f518be01c403c8e2884f30e7c1c38e1a83eb13ec0338cef0d962fac0e586c70d361c1c2898cc3061e064c011801b04f233c427184dd0d26335c0fa8e128d27019c677851319860e2c1bf8b05012a33820fac4e309c2100c2058e16839706f40ee8be080cf019c5f5413789c613741b1834880cf156c0c982790a2e019c34f836507063382033c55b04f2145c0c98e0719e213ec66b8073160a00c403386d10d261b0409b8e2504923202033c19319ae01cc582803100f2317c2a2855b04f2145c703817b00ce004c67884fb09c6072c15a8e110d8a1a5c350839b074633846758365064e100c20c842519d22df4050825f1c02031a0c9cbeb037a2fac0fa8b7d006609e467881931c3a05ec27d81950d861a5436a8e091986144c67781ed0a2638b467741f583261394271827919e22fac70e8e09198600f4016809d0a2633bc0bd84fb015232042c78e2b03ea1b0436186930d2a1b6436a8223056a1b4c716c58304351b4e27284df03b6079c36941f5955638940fa8b049c5706f45f54e2582f600c40fb81969c3b1394271825f04922df4640803b015200b2704c27919e2138c26f8e250d821a4c3918e1d007200ec5828b7d07160e7c20a8cd719d638241be4e1d9c4a1b1c34d870717d600dc187819304f233c427d84e509c613740168e1d16fa1054709c323069e0d4c7094e29960a389e1c58cd69c3b0274363869b0e0e1b043498723061e09e467884fb015202ac6408ce90b1e102c1f08323086e3872712cbeb006e05ec27d81bd0329387627184dd069e0d4c1a58ccc8da7076462f41f5812637ba0c9c19303ea32cc27284df15562fac0188b050da6317c0fc8e2303b11b4e0c98beb009a30f40d986cb19de05f40278ccd0a36011436980028d97144c5f58037198507d60c9804d187a05f413c8cf109f62fac0d9803704b6330c2898cef0d9607d40c841939c3a064c5f54e238096024c710c2c302c9064e0268c3d02fa007413c8cf109f6139427081b30326065412d82491966320411a82bf03ba317a70ecbeb0d97013c666851b009a30f436086930d9601140be81b3033d09e62888cef04f2145466185111c3a33ba70fc1bd17c138761c483a11c37335c0398b0484f3145466184e309be0e241bd8cd6826f33b40bd84fb09ca13845558e0d17c2065c5be81b304b6010c0548c3d046a08cc65982790582059409b80cc9c3317a407682829c2f33a422a83fe9c2b33841ab8cec9c270d246664e1189c20094011851519e22fac0188197049208d46404e0783ce07dc62f807116091a7e5f5869f16fa144c677802700260c9c212838d19d51a7e2898cef0a860c4c28a8cf109f6019c009817b062e00cc12f8e11160a01c462f832703ce100c70686c10d8a1a4c34b86910da21a843b681cb071a33ac20c8e0719d204042c680a10b66189434f4e118a260e44677469f818e0314007816901ba04a4359869f0d4e03da707c40f0142031a706c50d04be065a705c5e901da1112704c44b08aa33a418a858d01420f8a703c17b0806108c20c8cf119d2097c05081971c0b031c701c6c50ec61a82700c03102f6047c675842319e2097c0cb86c10d261b440e44dff80820ca26fec0e10baa37ee07b85f31bf31ab43a7877c9bef0574109866f050937d606f85d704da17cc37287910ee9035e30a845e81a3035c00a80d0899f12d42674df1863637c26f9cdef019937c62ac807906f537be05380a502c9000e0f180028caf37bc36546558caa198432b4ddb830e376a389c0e902c91c2e3c08712800f1a4c3854001800e000428e819e9bdf1e043ae471b8ed21c6a6f5c3171bd537b63c086d08007001c001854503911c9634b87248ebf1a543af46dd8d2e1b72369c6d3033d1b363c186cc9bd71454214832c8da71b343c186d29bd31e04365457581ce03ac01645718aea137c2b840e981d203940164de78c2a043422f4de580aa06aa6f1c05700ba00b22e6c1cf0421171e2e684e10b8d378614e828b053622e257cc1ed03d6077457c4ddf985607cc5754ddd8b0e161467a4ddb8152166c1194dd79bae33741d08cbe9baf0e441c58cc8990f0e8467b4be182f6064a5ebcbe11bae2f5c5ff823b19112f866438251047209345f04dd982160b3a5ebc23f04aa2f5a6ebcdd7190f321c122825b17a9321e5f88241190d375e5f18c7d049232ea694c5850b0e34a26eac29b053a1ec2528c3c5078e0eec5284dd380820cb26e8c03f01a9370e6e88b43073e370a6e8c3a1073a2cfa6e7c1730615) (ReplayFast.packedGroup 6 0x132a74cc05d1d313a6e1858e0101ed3a6614489fd0342083410981cf0cde3a5e07482848f1b040424c848f143e289405f836b0c26397c3c684529d2b28ac1e38a2b1d0e0be4501890509021a1c080816b1cee0b5426187450ea21bb437e8dcf051227f40d0820d0426071c33782b9043a0a02743ce87060d3a4e30e84629d0f3a1c5154e91811202140164e8f88c61184746c3e709553a2e19885d901c610f2743c905145e3a1c51484830cf605b473b82d5078e158426187470ea21db437e86310c16280c71681cd041a06844fe4e879d0e199418383031d1307341084e8794560c1c7068a2f120a0c0c25a8e7705aa05e41e58a171cf2289408b861d039a08440b2820d05a619bc2be805103421a6c0568349088203ba73cc5610cf2122c081860906d618c473c84528d6b1ad435480f28f1b1cdc35846bb8d761e32742c3bb142d3a0e30982bc9d0303640b247978f2e130a73fc513064939f60bb849d099939ee08684609cf31bc43c54e77945608644a94e6f8df61b442624e65893a37d272ec5c10c99396e6f281289ca31b4c26148b98d1222e2725c57906620eca719c1790995385e1e58e0d82f2133a700c6ad0df537d60bb84ca86b70cc41ad48b98546373a3ccc21914551e5e31887958eda1d1a3c9c46509951af602581648d331a6435e476f8a161dba3c8c0b50b4608d23c3c76d0c6508de0c382368f0b144470b4783830639ba396c5d50e591e060c18e4a824b05b409244c18d0213023bcc2971be91dce25a8e648ed312dc72e474f895e396a3a1c3911c651cfe72888b88dff12bc7004697806638320e5c17b0d2d031e01a80c68393140c0e5418f82f6063a0bfc17f03910dd61898374898712b4261419d82fa06720cfc17d033d066e0be819a832b05ec0ca419182f606420cbc17b032d08960c082248447060411143e1862a0f821a0c31106810f9618a83e4889f12bc2274453895e114a1d8c4b307611a7637f869c8dfb1bfc37e46ef8dfe1bba375c6ff0dd51abe37f86ae82b31d3c0ac46b98e9e1ae2390c74f0e411bc63a7873e8d5b1d3c356400f8de2003a364c6f10d911b7e37886de8d331d0c34c47678ed21d9a38fc7690e3d1c3e3b4870e8dc71de4371472f8ef21cba386c7790e191db63c387848e731e1c39c47298f0e1ca238cc7870e311b863c386e08eaf1e443ab47378f221cda395c7910e551c763c8871c8ddb1e4437646e58f221b923b1c7630ed91b5e3b986d68dab1e0c36a47538f021d4a348c7810d211c8e3c087228cbf1e6432f478f8f26197a3adc7970cbd1d663ca865e8eaf1e3c32f44db8eae136a3aac75509b51d4e3a984da8d7f1d6c26d46bd8eb2136a0acc6bd02b11a7635f8158801f1a7400746998d32003a348c691001d12c60218425065911462578450887712c421d4439896210e221ec4b108790ebe25983ae876712cc1d943e3862a0f8a73ac4ad098112f625684bc897f12b425f4e6b862e39aa733c1731ccd035e25b80d69c8f060c7234dd3862e374a704c31b1c11384e2d18e128e9b0c6c3a64e258a12389234fc1770d3d04de027813698bf0c6c62f4dff862e37fa1f6c4b707d9379e24b8de686570c5c1954329862e0ca222dc4b708b50c9e18b8326865b0c5c1964325862e0c921bcc31b06f10dde18d83768357060c0d541d9830a0762117c187045d08ce0c3823288030c7420043fb863a0fea1a5c3190695112625c8448888f12e4223444589721112118c187046108d60c38234869b0c641a6434986320d221a2c31906890d1e18c834686f70c6c1bd437d86360df21ffc31d07fd110625c8440888712e422144cb896a132a231c4b708c5117e25b845e88bb12dc22e4461896e1182264c4b50991131e25a84c6899b12d42664e69863239a21fcc31d07f138f60c28e3c9c1712e4705469b830e1a6a6f5c0431bd539ce0798e718e921aa63bc86a89cdf06ac29182109cdb00d419147338e9e1cca373c7790dcd1dbe2d883230e0e1dba4acc09f12b139ae289832c9cd30154294834c86470c3c1914e67895a1a242604e658932132a731c68908fa02fc7298de51cbd3986730840f08162e42730cbab082a351a1fec31d07f9397e0b582db0202049a72ec11502c91cb634084b11cb60f4439b87390f221e1c3a2872d0982053c21d46bb8dfe1aea72dc1050c260f442284e598c2e0b32262c4ad0989395e6a88bb10822370272ac7490eef1de43bb4e53895a05b423e84c09ca30a941538295111d38be1c483a1166525661878035018a38bc19143fd8b460ff245cc9591171393618e831708612446726891105b223d21fec0b507f9393e16d883e9c9b0bb416d89b092b30a8c1498958917322e414888949c9739147234e49984a10146024237846e00b40ea811305a1391e02681aa87f312dc25c83f89c8b149c291867294930734166422183020882491c92305b62922721c617059d390618e83fc9c7f185c1684e3d8ab201e40ec4e3b82ea022c04d4e398a0214fa71bc20f165f15f42bd84f8963f2cbc71b8b1f07122d2271bcb2f1c6e0e1c5914e37871a2cbe5988b2f073a2c624fecde11c6e0a4c15389fc9c6f37844598295115538d633486610c0538ce1c7838b1ab11c1e3a187069c63144432385c49c5f1c24351c6f10d452cee2948b3a9c5b19f41854e29863212e41a646d98f02)) (q (ReplayFast.packedGroup 6 0xd5429e4f3f8b0e14f279ec51b0a793cee2cc8e409e7304e4046407f80fe1a4279bc4e70ae53cd6273856a9e6704f40674f1781c23b646fccdf901e5251678b894492b310544ac4f31806e3cac0ca4f2f8a2215aa796c4ef0b893cae3618f298ebe38e22aec55d0ea53c9e23a819485fb035417e85ca818b027c12380c49e4b15343a64dd38a2a108c6e94f238a9a15aa790c03d0651380e14989a88463166c1184a0585b628126e8c13b1ba1072e47c82dd120d03160628e0303953c7e28a83249c730d4c28d8e389e3b27dc14988ac9e371d8c3624f19807a0cb278bc2910526223278ac60b0ead3c4e17582dd13fd3c4647d8a0f05ca27fa74ace9517c12f365e5835317993c3627483491e193c3e0c28183041d3c361fa84488c63182c3184f0b96f6339c12f8be88b9b1734016418f8066063a784c5151bfd3c1e2dc85c1165d3c16108821303a2069427c4f038cc6111a780c665099d3bfe72a85f49dfb0e845c84efb8baa038421e461d822e187422f4ef98d1616f42ff4ef78d1e17fa6fac49b0d1e37d277ac5d901c609b2779c483025110ee07085d508753bc636486be9ddf07040dd8c309ddb15d422346cb80e206143654edf80e2023270ecedf1c3a27aa775c3c9077a2472774c3c112313b9e0b6810308da396e72d8e749daf0a5c76b4ee5852e037c2eb826c9dc707cc0f68ae29dc32c2c0f58bee9dbf38742b28a869c7b38f40c2846300ea04440ec84f10059377e6ef8edd83da07ac5a14edb81da11223cbc6090f2d3b662ea85ee9347037c07089a29daf037c75c4d93963e1d0c69b83a11b253b5605980af02c93b4e6c78b430716354a768c5630ac227d2494c47f090211a44944ecd86ca00f40324ecb9152158445248d98aca158c46c4dc39b86353a764c36510413afe23f848108f2249275cc6811d4f05c47534eaf82de0bac33e829b06153a8e08581649d43042c1684a1f81c6287a74cc2fb1d7d3a1673e8a51150939f61e383b914d139c60858e429ca7069c10943e787ce11122d0c5a1022208ba692c5110b89168634d85a1046130762ab81d8966f182431846b58d6a04b22d0c5a108bd09fe072827e945f08340ea80e894571c7c3a540c9820e03240a142bb843e0aea3cac47b02e21e52514c0ed088d1e5673a87950c5d1e5e33d879688bb0c7418d845c944b166c7184a1f8bb209aa50bc01d0199283608881649407030c09646bb8d7604a24cbcb3703d630724a9c1a1041924160d0821291671d7c381408994563a140444825808239aa411c03b0d7a00b2410c03d064d0bd6292834a811f05b405f8e711ca50226044808f01160bd2047c08f01121e360ba809a8c23043424881468113022417ac997042e28aa044ca2b0c22022417a8905011e08644a9878d145205e434684cd0932018c50f832701a228344598321017e2e3a3c6c21912a61a1c308890502d612042618de51d951846482816b011e28ac343809b02f228a424084c30f1a184416d8eb90401207e0bc868d099d1e6626f84ef0b910bd6482808f0f1a28bc3cc899705ea15942b88d188f33241451782f1120a28bc515867d02d6023c3c688251042158410c8d1912a618447588a2902f2026c0fe8e99041a070c658461182d61d4437e830b104a208410c8e9912a5183639c87468a5b1ae437d44759d2a0c8a113c68d1cf905663358e8881771cac3a284c48123069c113802c811f3b34515878d104a20843cc821712a6265c048890502d6023a048c179096a022c10081cf1bc6041c6f78140811f28ac10b89971d9a1e644a98a17079628340bc84b50f1a20944108905011e3b2403e89051456085c4cb868702f20b6c04880bb145e1a3475140bb85b6182c24586310d763b2a048ca2b0f1a156c2c18561145e1a3475084751a49023e10b89970d0e15e43c688251042208c40f8e9911663abc10081c7039a073c5018de302020b6c0ac809d0616055c04780910dee1bcc37c86a90dda1d9c07882bd0b1202ec30686110a59056625988251042040416d830b0df61c840ac83b101b20dac0b28a25022a04446f14eaf842e265c3c6855b041139963468e6488eb1e3423284751d5d3b3e08381091bc53b3651582191d8e254a765c78d104a208403e8eb31d93280c74481cd0cd6083416881a3021e3a42763c06307993b160418ec3810e381a760c107021200b234cc10f02c914c606f80f68a5b14b429886989d7f042c71f4ebd898a39c673880f89d771d7c3614ead82163ab275cc1cd14053ade30a848f0ca53ad634886c1032d3ace08082db02513ac6241867b09853abe329861514493ab60e68e890cd60b42755c1010c160af2754c51506553a7e0b98689098939de3b686f48f1b1e3474f8177096a28ac73b82d5104a20843438217132e0bf417b808b145e280c2b0860b11663a640b78e2d0dee1bd4354876d0c6211942398a25021a05940a180d9017203c274fca2b0f1a28a41e38ea905fa3a7a754ca2f145228ac23f81730d0a39dc16a88251042130c10b8751132e1bf474c8e2c9d4f131473880f69d4b01041934ea389963a860808465091e04a451286b10e6e1e4a3c6ca2b0f1a3a7e10b89969d3b0834109857b03b13a5636487089d0f123c26547938c260dac229478d9d2a28a4743868d02f21e4c74a8a29142e2414743868d02f20be450188b30f1a) (q (ReplayFast.packedGroup 6 0x3e7e17589949f1f27cc16e89ae9e8719ac10582cc8cdb0c543364e25806238922e6cf0f0b993c165978f049d7b05c475e4091830e0242115c4f504553d0627f8f429dd719dc775479788d61e5a062c03301893cc62808f309de705b477947958cf61e52550c46d15411a76280869c83ef05ec0fb4ead89fa3d0217bc2f71d591e4e08287929c970efc72544c1895a1302308c1770c213ac60b68eb09f171a343b9469782f61a5a6e7c6891b9d379e25b8de69eff056c04d4f7986aa303a7b7c3011ed30c1c08582d29c4701c40fc804d1c463a72793cdef01a93c962338e66945317a45144f0d8bae09aa759c071042128ae2618a2b0765117e086845e9cdb35cc6b7844d1ac938160bb84c8995305840ae8142993b00740738f0c977715441be4bad8a420d225d4c4b901d60592567cacf16e609045ad4acf84b2090c5ee4ac78a3a067a561cac3048e097c64e4ac3975209245b84ab7956e32a412f8b74956f09241238bba956b05bc07948d582e605bc46a4aaf88fa2eba556c3d108e22eb2554c07103b12a96332866b0c992a8e34585fa941b12dc5064aa1820605b40944a9f82d63aca54ec6811db12a6e2c7822081771a040b880bb08751a761a98e6c833b067454d8a8d0d3a2b441c78ac51eee0e8c56a4a9b833a374c5688163158a14547c48a9987022b2a381ce09158906763818a9d1f0a06740af8ab9151a2b540b1838915892a2e2cc84008e072ae45458a9d1f0a140401a83230e061d7c54c86670a7a06f454a4a9995722a64568858315aa0e1c7bb8ac4953319c42c18ad50a2219142b58a978a9e0842549c3cd15952a462cd85c492e700cc702819492d725ac4b983c112e925b61dd896c95172a2c5488ab9082a2b5a548ca9108063e3a548ca8b081a2ae2545ca910806144c01e8f7f064e0d945454a9188060c9401e83651cd63dfc545cac515960e0c56a4a258db206043a982230a823dba508c97d077a25ba383c503037a3cfc75d81948d8f3c6c0ca430f8386391a0e4c0371e4d0676547815f096e06745458f251bd63e2c5498a91070e2a5a0ceca8f033a3e2c568419d861e2b4c2818a8f02be12dc7d18a8d1e4a1b1c3838a9b156a00dc20283230e021c243818de90d921d7c50881c915522abc0d98241154a376c133819c839312dc79285110c8e07247b48aa294232a6c28181bf0476093429f8aa5155e17ac51246c7896e3c942328f790d8e2ada383cfa30e0d1d0625c8f728e0f0e1c55c430f951e2b4c18787070bd6140c2888deb153206f429f87610d9206440f481dd155a1d045504707861e17ac547815f15a612dc5468f25037a00dc28181950d861d7c29f8a9b1f160e1c54f46c7959e0e1c561430f9f3e2b4c2818a8f1ef214440af84b71f462a347928ab9061e00dc0ca86c10d8e1c1c19184031f1617242c58a11070e10145614a118a0605ec54f8ac714221d4a7bcc4211ef13e8e6f58a8e9f3f06f45694f878a2637fa508c4b706de0db45084f3f8a0606f479f4f8586a62ae27a9c15f15192b2614d8abd81e62aee700830a8cdb028c2c9806a87f3106c1fc46678a3a146c54e415f82be3e14338821082bf3d4c5478fa3157a3e945648f9f0cda199c7c3864f02be2aea7cfc4b5096e3e7a7d2c39115892af62128abc9f4712c455e4fa18152033270fc0310a0607ac70f48b391660c8a7cfc13d09453e7608d861f09492aee1c58aba9f37140c5f04f83827a12d425b84271f053e662a781d8883b10747bc4f978a8e1d4a7cac59b084e3d3255ecab907162b1234ec4b5096e108c34e815e953712e428e851b153639a455e4ab38e5610f254cc4b90a3a146c54c8e6915653e4e0f58a94953b12e454e8e69157d3e4601d81c3158301340324a9f8972147428d8a9f1cd22b027c7c3f915993e362a7856c9ef711347a74f5395a20e3c5624eab815208d2554caaf04822a6c5548aa504de376a3a0c6471ed11bbe2878f5282c712dc704415f9ba612d40af8163096e37ac7bd469d8c9212822c8ce550be5011e2c786a30a160c3c12580c7013e16cc2d8816902061644111822108ee114417280df0e761d0437386ef0d3a3b940238eaa9ceb03840b8867b1ce639d279bc4dd1e6d3e2e32284b5096e109c25044b18a2612c27c4c3651e413e1e25a84b709413e1625b855980f215627c1c64909493e062cd82349eff12dc1bc83770026137c1964f7d878e2322709c4b9096e384a73bce770c5d3de625c84b71ef10fe62cc83f89ef705042514f7981560fea709c31d1c253dde25b8f758a9a0dda7b9c04f068d16462c8860b04453dc60c181c49dd712b423d85a9098239542f74ee99dd63ba448a4f6f856a07627b6c049033d07de0fb86969c4b38147124f6b8c2a116a7b4c54f03f615ca7b3c54f0add3d962a6837a8ab315641be4f639d762f827b0c4a1021a12aa7afc6e50de60c2a7aec26f03553d6e0bd87270e461b243b586970aca16ca7acc07700f20b4276dc5e91db53d5e26f84dd0692006c1bd4f55809e0d327a9c037032d1b5e0e981130595134e26981968d9f067c10d86d70d9d00fe01f80d51ea3008c04646cd8d9a1b0a0bec17d0bdd3d3e051859307c53d363228f4b8a22172a0bec6fd0efd01ae11186df0d7d011e0be806b008e003a7a4cde9033d3d1e32585729e8b102c2d84f438bda16c27a0c51b0b02) (ReplayFast.packedGroup 6 0xaaa5e3cfd5127d2ef61e084c31d6211945528942834f19c40748ea302ca3a7408381a70059053e2d38fd281f317d43be86ad01eb03e40a780f496ef054c0934b6796ce097c1238c7b1ffa32aa5b3cbbd16ce092455482bf16ed2ea62418eb11bca04b2572c21714bd09861308ba915ca40940e24bc5821e378a5dfc9fd00cd2b961308ddf15ca09845d4803909c6137c04a80931fee2efc5e3820d1fde2aa45178b11036b07040da8bc4978f3fdc1058bd1038240a25dfc03909c613ec26e867117de2fb40f18bc7041601c47118fef177e05940db851d0aea0194710834f17ce14f4818c0490eba37a4563502f8d063a6a816c2a712fd0a3e147808913f60a5c458428fa05a0a8414788b6a05b28fc14688d69bbb3774672858319c540ae02a8baca053224c14d8950a04f25bc1dc897c9fff08546af405180a206aa588c8930526255a570c2151621078657081e09f97234419888c89d3705bc74d4fb183aa0c025d4c2611bbe2b9404a8ff701263ffc02e806303860a2426f84dd0ce23fbc1068ba902ca2aa403880d9182e3de660d8f791851305e16a88c302de03dc35486f71c5a3f2c5304bcb9796302a577cc0b15de0e2c60b4797912626047d8897d12f605c43cb4fff84c23ffc802c0951bbd3ffe5728261200a3ffc04d81750566199433790270bf53ffe02f84e30ce2024c81482b11ffe059413a8fdf01d140a6049805900be138c26e86650cde17ec28a85bb06ce0c1c7aa80831c0d401614482d52052024c01c9025200940a67fb809b02ce05e410a902a9797078c5e54e5d842e40a2617c66b0cca25f46e7868902e61bec36884c308ca11e423f89751cba2602603cc07182e302c1c38c2e97a32f44618502b94223fe2814c21512c928465088964a007014480150278b760c1a812c20b17a730ac0f18bce83c32f4c0f08aee97a3078c5e84ae183e6078c5704ee58d0605bc7724fc98cd619947e4502386d62cb251dc0e101be28ea7f7cfef041940862f7877d0d5a03da80fc2c1046928be517867102c940765058a271162404c50a4fcd82e2175c06f86811f993fe6737897c9f9b13143a486a90dce1ddc7e64e218ce20d3400d8e209f9b3c34079824b0bdd2e9e2c18d44974b2e9c5d24bb99b46160c6d24ba78b0e16145dc4ba5974e160c5d242619ff2098480589f11f9a2faa806c53917d9402e332866f0c0509867fc8ae5201a0b5480589f10386229434182890cd61994337816f06161bdc35486e301ee03e406c80df134e0a1c4ca821d018202f413089d511e6169c2d589f3093e1932806cff9201a2b9280dca29055d4066009801b00c9405e61481b71785405651489dea02705bc1de8e6ea01b40341595011809a012c143500f82e21312806c2d52017265414486650cde22942fd85a70b7616fc4f989d51d5e030437b86e304c940261dc8feaa00f24b414d8fe89ffb0afc5544e2180a63a74710820c97532eb41a2801b1ffa2ea2802c0650ce2006c35e8ffd9ffa0832801c27503553fde80185851fed400e61885871841400672e89369fff01bc098808c9ffb0b0c74e4ffb843224ca7fccc2b0b0630a27fbc583183d3d7e15389c09dcb3d7c7724ff5852606844d44ff3852a22627f8c2191fdb24d47f689328ef717cc387877a9fdf0b0c03a8e9c9fdb0cc449c4fd38cd619947e94feb82de39ba7f4c21911153f9e10c892e9fcb02b40b24fe38ac226627f0c13d01a13f7e038820c9fbb05d40bc88f09fb739cc2624fd9866210f27ebc4c5018239ca7eac21912593f4e2d685ab13aa3f244f94fd19be208327e7c1731cdd3f364ca82a111493f2e17d808c8da7399c3698dce9cdf1a247378dce9f9312643264fc7843225027e2c0890a6a262235ac1690d69100676a84009f87199433785fa9f8317ec1594ae595ca30a22c8c59109893eee06088ec982b175c2f94c07982a301c1c68c00982b0e241ce8c149f7308644a14fb79caa13127d3c5fb13e12fce33f85d7179316242f987770ec91d2e3a587670b112b965728c2b0b062fcc0f881e317c62f240e0820b038a3eda7cfcf9f053a0a6c46b4f9f81120a9c4584ea192fe357e153889297e7160c5f98be31d42357c0e24f598b763e7a750cbf317c624fc0db8bbf1abf082c6af8ea113292fce4ca829b11492c4610b897e93673ee417582d713652c3e044829b114d2bc64a182dd12612b966158ae503e2078c7d38bc91be22fd404a838317ed2ba65888389161d2b962c184df17e62bc428a8ae51f3e16ec7dd8f5915cf2ba4600839115cd2ba61d0838915d13efe1ca839b15cd3a863358ea105d223ca7ddc66b0ce200e47dd8071011a024c0858ea3055a09c41674af197e6137c33586650c9e27cc5fc86251f7e3d6460c8391012a2bc27dfcc2307060e6c60c8c5f15e12fce26f8fbf0a2a357c572cbf307420e245728c5f17e93efe33586650c9e3e3c5fc4d9987162c5a6afc99505ae26ba5a7cd5f1b320e2c5a74fbd815a08ca7ddc2d11d42044c0464fb993320b744c34fb789be19ac3328fb3127e193c7d381f103c614545f98bc907122aa45fa8f598cd63d641bd4fb582ea05027d9c93f1f6315944c04faf81c23a9a7d6c04f06913eae2dd864e9f530bbc4c04f9f9f3e27ca7d3cfa703e207bc5774fa795ca07cc5fe4fa5842e237a54dc09f15353e8e4a182f111b5)))) (q (q (ReplayFast.packedGroup 6 0x1e5c15684dd1f5a070c10682890cde066c07c85830a6a27344f084cd866235da07cc16f0d0e164407c89cd13c203841ad86bb01ed03e634384cd04b6096407c44cd8d0e05bc6fe89c70aee13322c8c0891bfa263a06ec28901ba0aa437f85911146225c7e7866b0cca0b541758fab1151164634385911326269406f8e9b0cd6199416a82eb1f5627ba2c8c6871f9e3af4501825901be261206ec4dd0cde3eb437f81c3041a1a1c14480dd114e228c29a81730b22175c2ea88990336228206ec68703860a240b780dd13da14d46fe89dd03362694550c5d701be37ea0cdc1c309ca138c76d80ed050e02d43c881d51bc503763438289035a13ec7e78ebd140600cc12c80df01ba2f843608de903363f1462c4a2b8ce202543658ba494071a141e48ea68f2f199433786030f2d1f4614d829313091e5e03384e5007e1c660e28719114e06847f947679bae2c2c57f838916011c862b089e28e371a2474d4719854e3fd2388c6f90dff0efc1e489c88df326f4366c3c113691aee35787108d6f1a0481046118eba37a41d2428581da0a12304c6cd0749130633f8778832b00dc0ca43a99aa60d4c6bb43a58a3e3db21b4c15d099d04b616a82ce815f02c480f403f807e377c01f8261015e24fc0dd81bd035e272c1b483a90136059c0ba8179114a23cc4f584810d120ee426187510dfa22e416a82f1025a27ca1b4c9cb137e0da44f58179013622940b781370cca132c23284c10936123424c88f313ca27cc1b582f10c120e9471644c18cd619c433289d51d920c846968c49066240543c040af843202ba1d4c36501ff371c5a083a11aa102be803803f01fe24f40bc809b07963fa47fd893509be15dc1d484c1015e13360b783bb0d0e1332260c16f1ff624d41dd86870aee130416a84cd86163a6c37b86fb0df2055c38687210ece0d741d883890b11130649a866b0cca18441bb893b06d6363c2b08fb9093a194a1d4c6650cde160c29a8fc7075216fc2fd43a9926e3b241d3c3211aa503fe8038fe9126a0eec343866f01fe026c09b8ea701b20384223893881ff05cc49a83bb0d0e05d446d848109861d4437e80fe874b1bfc39c86f486d3272c4df88a5077a1a24809833d9d7a09644ca40af815e236a07fc8db02e61a1407f80af061503fe14d8fd4815f0ba47ea403f815e00fa07ec1030d762cda01fc03f042a098401f80fd042e07a403e896f12fa237c0b9868909020ee42618c2f0e8e1acc095825312a103f601f826103ba07b40f484e309be1374335867102ea020c04381a718be03f45e880ff026204fc0b2846100a2085c19e81bb035e310219ec96f12fa0ee43cb40fd810e05d427184e109be19ac3388c6515523a8c08582cf015a012c11b403f807e02be0bc8665012a133a01fc261007e06f40dd821913d605cc34489cb015e04b416a80ff01f902be0d781bb015d03fe27184dd0ce205d4041808702620bec0b281a701fd05560bc8665099505360bc8f0081fb0c2c47986fb0da203f4335866508ca11f432685c113a904b633586650c9e194c2d385bb08ca27c477f84c0815f272c344817313e6138c05788f305e2120c18586fb0da203f61dc84c2815f272c344817313e619c40ba8083010e069c4d383b908fe130c3a487510dce1bf477a8dcf13be3e3c2ba8ea2807f01f413084df127e2f1c49a80af01fa317c1dd8e6511b605ac096814d05aa3f540aa8649091e1264501893b126e00fc35886b702060dac06187370e360e945d0840b089d05567ea88db025a19ac332864d0b82401c49b803f01862dfa0a6c8db0cd619943278fd50b8216ec1748937007e3f1c061829d16f103f6130893f178e02bc0bc893509c6138426f84dd0cd619c44a180fd11b63e8c0a6830518be158473c893b022e118c23081651daa123449b8e4101d603b47f481ab1fce02fc10682930d962e0a0a6c93f0ac2348207ec94302f2199449a84e309ba19c40418087034e3f9c2b083bb01fa0534098813f02ca1334028857507963fa47108ff1052633420a6c0870106069c7f38cb905163f5207ec17909c613741848af119ca3a8c1e58575068a3fc466840af926a1a1c03e893d02e60f0405780fd11b632ac5de87470ea21acc37e814d05aa04ac6e782531fa9053633586650c9e3f542e082e9126e030c09540fd89c6137433881750106021c0d380fd02620bec0b280ff80a23a7207ecfe70cd619943278fd50b760a2c7e38fcd1fd102be49a893d078205cc34387d100fa05ec27d866b0aee250c05788db1f46120c7588ba90e8a1d1c019871d0d662f845508ef30d8224ec0aa80fb01fa03fc51583b10d220da419e846308c23a3449c40af926a0f040b9868700fa138c27084df0cd619c40ba8083010e317c2b0847f09861d1c38c83a9074e0c7c1b5893b0a2e0434231816508c202bc20d85751c8104b6335866508ca121c800412b825605340964cab8cd61994232847d200131ee0198be0978f0a2449f807d0cca1a1c49a8bc718f60b545e8830711b605ac18586fb0da21ae45de893d02f2280c32484ca94072a947e48a02977b0f042618bbd08fa170449b4bd189c62f4263dcbc7127e1a1c144807d04c2138c335866517a2236c0b582e906161bec37a86b90eda31ec7dc864f0ca61704501c465140624da63dc561091618cc12f812c97a305d40418087034e) (q (ReplayFast.packedGroup 6 0x196452f8a69147e29dc35286ab076e0c84372870f16ce0d641368333066a067c32b853a8ecb0a9c1498a3e846f138c270866b0cca0b5416c82ed0ca208dc24e82cf121d112627284e309c219c433784491daa378c3b483fe8e970adc07f866f0e961d945428e7d14fe1a240708f9f1d4d1d9633780ff056e1d2c26e8fad0d060a9c03381c3041a1d9452d877b01c23a6c0f7c1e903de2baa3b2c2a702de1c6c533860f14f91c6e1538765076a0ef47bc8a6503d2038438d4765854e3fac19e82e701c228823a5c4dd1f5a017427284e30336111c06c85750e322a1473e8a3f05260cf238cc683054e3a6c03381e903de070c7ef8aea8d9b0a9c7f5833d1dae0b6406c8909146205d4751466d866228bc307873102a21c7c1d942b780c603fc15b803e8c1f0384517858983ea03da15bc5110cca19bc7d388a5137e144c26f8665056e27ac0bc89cb0ae2132c24c848f13aa27941bb8ba8856f0a9c341851107863af415b89d5018226521aec48305e21b4a15bc2a70d0605bc3358665098a3fac3a882d50dfa2654757814f13e623cc24f865081ff00fc28886650cde03fc10b82b7042e03fc7f4816f043224d41ae858912790d761ae86651c2d16267f482a70aee0f0475c899f1dae055c07087451fce1b3449c435d807e1444332866f0bf6085c07f8219126a3fec1df8687007e144c288855b0aee3f1c5948535127a16243b285710d521c347f4835d054e0c8407a89370172126421a452b86d635fa227c1750e96026a15bc5fb1f8d03fe07f803f0a22199433785710bf6085c26e80631f5a1c645cd889b136a018c33283bb096605bc4e087e70d0e14442ad84fb0cd615dc5de899d01be175c81780f70f0e0b5435286ad0a56194437287370eae1df4232848f093a3c342f789bb11d20adc122836b0206183c336844e977b05bc03189c10d0e05e4288866b0cca19bc0d0819b0e6a26e43288dfd1f8a12740a788e8973719940bc851309be133c26580950932123c1bb8b9b139a275c4f38ba986420dac69a4b9b8a6a35445bfcd8d07162d0239ac67105aa3fbc7408e9a8d5f02e4219443d81be0cc42ec843d0e621cd438f86af1c96054407b4b679a86302404a81eb164123565c88b9906a62ec207fc21701fd066e0d0819b03891b3638e83b3065e28a207fc0630e220f3407f41a787921b3207fc03f0a22199433785fb007e156c03186870a2613742bb866f1f5a069c45388d5138227b44e680ff133e1d1438e87191d4e055c06f80e1076626a44f08353034233040cdc19b04191c661448718834f1374031803f1f5a13ec0d3855b16cd069e2ad8063034e26f429a8da2834f017403184e509c615dc594889b11d23b5c0ba899d013606847ef81a696cf15dc5b38687035a2dfc4de88a30a6a0a9c0a78c1f1ad6338c0c88333066a070c3608f4918ad2dfe34385771652226c7af814f13112d9e4da8b29139128be0708a2e96bb199433782891abe17f45704b3781be3c32594c53502e603fa57bc2e71f9d2bc63448e511b9d2aee7008ab4945f0cc42ea843c921322dc51e890905da3faa4cfc6850989266e34284bc8f2f2adc5ae47878cfe2f223a5c4e509c63b1237fc98505ae266a319c98505d22392260c2e91f9d09864d2899f07823f3a06ec5350981031610b88c2807f00fc27282611dba037201fc4dd09ca00fc0318fad00ba015c319826101ba07740f681ad09c6137c338809501261bfc105807115521b2c0e28de3021e0a2476a8165015a15d406282170ef503160f68217119223441988d7b1ada325c5cd8d71018a0d5c2078d2f0a2a35f237fcc7918da31c42c38355118518ce272803f00c6139437f82890c66098406e81eb03da00fc0d684fb09ba070c7d6820d0e961dec57b8b4d1652184479e477b80ba139427184df0cd619c404980711552378c087816501b202b460b82ce8e971394130803f01ba07a40f681dd03d618cc37f8b430386083426e8fad00ba015c14484e509c6137c3358671012a024c0388aa90d96378c76a810f02ca28bc06c8575015a0b3c156814d203a2d9c2dd8307027e117c62f871b14ce29f454183311cd91bfe31984e504c203740ee81ed007e13747d681c50416068457c8c6118f231b404a8c7106aa0a4c5194633842e037207fc6850e96131206ec4e5007e018c06e40f9890a18ca06ec4e5007e199433780dd114a03e414480ff0552269c06f85fb0b763d644f986bb8cfa3a6a19ec6891d4d03fe06e89bf0cca03fc1da83c31c1a27aa0a7c16f017a0ba455d80f481ff037427288a501f227c413080ff13d60ab406e84e5007e229407c868302de070c14481ad04c213ec26e866f132a053c7d6820d0436066c36a89df0d8631ec78b40ff8d060a2419e8fea81f3037480589f101ba2294153806681e302c40b240dd89ca00fc130879701ba1a1c0e1820d113605bc14486650cde03e41548989133a037c2fd85bf0b7626dc4e180c11d5e380407840f989ba3eb433789c1055a226c0b78289033626244dc80e11d36096c12c8f1681bb139401f879704c203741e280f9029a025409b80fe8b23158476943a98f0e1bd207fc66f0cca17ec28a80ff0b060ea207fc6650cde17ec28a80fe81f3139401f87970d0e070c26e80f9114e22741068fad0a6a0a2433782ad033622842ea877b06b503e62728261007e) (ReplayFast.packedGroup 6 0x166c2da85b71366376422747ed863a0c64220479d80c626723acc12d03420aa40e241a78f3a1d644ce81a71dae27023f4c2a71c051f3e04480b905aa0bac16b8909018227d44d881750216051424f89d68f3b04b42bd857d007e19bc0d087590fd61fa47af81a71382222427c879d16ce26e23cec0ed050e08a44c482d713591d66031812c8e3b03b41438e0b0e33061c18e85a309f11c3e0d08df68d571e743cf84f88ca3201440384f88a731fb43f784f888fb1fe43fd84f888931fc43f984f886b3166c2fe4157852a3052096c03f025a2e6c332866f0892200c45289cb127e2cbc0b782a302ae11f44ef80e101ee1aac3878359177a27521acc331076e0c841ac4157914a24fc151816f139627c429c86830c1e277c0ab8aa1134d055e1a78b9b1006055c597462180720192224c219007e15f4096834f0f9e112423e83451fda15ec01f8d750b0615bc6bb447d8cca19bc2fd86030b32382c15544498d0e00fc3e78fe9025a3f1c29c82a7089224441f48ced1c160ac2224cfe91f8e0a9c0968539007e15f41a7893708fa0ac42248345179911f61a783250642331a224c12d007e1f3c1a781578cde03b4223857b0afa19bc8158349041a0a1c00d822903b104b6332812d02ae385c4df4157825a199470b8ffa825b04b40ab88a513d611f44d3866f007e2e6c4018b2f127e272c259844913e219945de44498d120a8c0b8866b0cca15dc2eb84490dee1d243ac88b91cce0b54232862113e616e4328447d914a24fc01f8b9b10062cbc4e58ab713be03841dc868905463a9a0abc12d007e055c10c86650cde24f449a87cf078211f42db82ab0bfd11f65e8894082af08640ab445184962f720abcfe9025a00fc49e89350f9e0f0455b893902ae25042db871882af0a9c5b3412d973600fc0ab847d100622944e589d513d62cbc151812d134e0ee406f868902e22f7c4ca412d93d62754335812d08a2077a23ec21902ad1146338866f01da059407d8e0b079e168c1f8828713ca3c9423387450da61cdc16a84511e86184c4d7412d82b605d44798e6308fa26bc369822902590ece7158cec82af15dc49f888b127a24d449b868702de0f044cf87450e3a30bc7f38c17065e0ecc0ab8bf2985f24fc49a83c102de1a1c06f8bf2982f05bc514893901c22fce4968bdf85363f5a5e9c0e101763b642078fda97a3222c153892f1f9a24b25e6c34f179325047f685391ae9244649c89110e57175439587750be514e629a8539127d2f1e4e18e7913752ef62db85fa973706140c1820c95f32be480b4b6781c23ae25aec44f112e227c061888495f306f40d78c588cb316642e445f597663bf456e45f18bea19642f847d38c92171a3e7c7cf0fa62cba561c57b157700fc2b74ab787d2382a559c321066234b251fc67b08fe12f251dc0811dcd28c614d808893c30e8c58e44bf82e211e420a84be9277368c6a083531ad1244649a8941145e24e2484c0bd11ea3f3447247e78fce2f4a1d4c67705de05bc1d488d08b5f16bc04448d185de0a9c71648bf8eee1db40b04889854e3faa0b0c5ab02c1105e2428321018216bc20b80f28fcf07740f68c748f2f26dc4c480c115763aba3c3c2eb0da51dee070867b1d4d1da633b8eaf05d616ac1d4474b8bda368a39acce319960d4c6604729854e0a7444b47198cca19bc2fd894081f319dc2d480f883c32be40f04417882e1ca435346a582de11fc7288eae892f125c73d46579bf217ba316c681098912fe73984be89f703b4143446d89f611b448144fb817a02fc50e446d81822482227c44f1f76238a227c0bd017e2632224c0df0d5203da15bc46d127509b60d081c481ff2adc3cb80ff186508de5618c2316b2092c5ed419b93da27843428fae82c318b432d85ee826f14d45f940ff8496097c5ef403f82c200fc07f8137042a224a09bc03f01fe229201fc6650336385c01f85110cca19bc2fd813683bf272c4f589df0d1203841dc8ea6826f05840cd805901fe00fc288866f03be0854570896f16ba25f411b80d901c225dc2238137089e237c1769008846f0ee475c41df927e0a8c15980668337058407f803f0a26144426e86650cde3eb40cd82151cba25bc2fd821516ba05bc570860f12ee406c033419b8cca19bc49f89cb137e066c2fd89f10a72067c6a8832113a9066e15189bf13d60ef419e80df01c240544d3416180c600fc28886650cde17ec01f80ff056e05840cd816101fe199401f82b70ae2230c0bc8513033e132c73288cd0c96222419082ed19f5066e26e8fad0aee230c46488d711a61a0c0b983bd098a1d243a2872f0e3a066c7e588d1076617540ab8fd8833705cc34188c9077a13143a4877700ba015c28984e509c619bc0cd88b7052a30547e782d905da07a40ef88bf11122f340ea81751c0d058601f85110cca19bc2fd8160833f05e426584990ae1058615b80ff007e144426e866b0cca3eb43a581790ae205847cf819f0ca2127403381c3041a09b40ea82371222297c5348a7f0662340a136c4e509c619ac3388de31d3a043c7f282ce846f19c438c80751d01067e0b782d5033e297c5348a7f01c20cc407b8e9b0d4a1964559419f85aa1a0c8178735034228ea0b0c66502f213747d685130a2219bc0cd87730eca05e426e8fad00ba015c0b781ad09f6112406c816101ce08dc74d902f01ee))) (q (ReplayFast.packedGroup 6 0x4de39c878e825b193c084c5490add03ae01f812d035a04243ff8803165e086c36a80eb082e1ffc4018b2f0b16272c2bd857d0aee19bc4f8813713d6018c4df856f0c6627cc33b83e913be229419883b710021ff41538a2f06b61cc4299852f0e3e1d541b683ae826f22944f8813713be05c44e5844f060904de4f886810ffe200c59789cb156e269c06f829700c626fc1de8ea681d704b4084803f0ffe200c59789cb0cde04dc07589df03be229403189bf01c205bc1ac89a7052617642c4843c86b3068415482810b363bda0efc8a501d61ffc4018b2f0cca19bc1ac89a70526077a227c3bd00c626fa09bc109025a113c45289f113aa277c4e586650aee04dc4f582a702f2018c4df84cf076a19b209bc0e10baa05c43948136889f0424452810913e204b401f857b0afa19bc03180ed134e12740b7844e893b1a0c4f8444f8bae037c08482a713aa066c4ca44178b6e3f0a182c0e10c5a1d243bb86a9132a1ca444480f304ba2a720cfc6770b5217ba09bc9950d06066a084c03f021204dc1828df50cca05e42658499091a19bc2bd8b9b06ee067c20b8bbd165d105e00c8317004e2024046859087db343c6cc8cfe860b04dc084812d0af615f401f866502f2018c18284cb0ade0c94075834507da105c2478377093a2274559889e88930064013808c882f112444e844f11510fb609686ff060b04b4084806302f22e6c09b857b0afa00fc332866f09960c941828e65091e0ddc0758345082e12741f685b50bf512764e889c71752276a20bc57b06ee26d44db88e9137602fc1b580d117390c1603183250af615bc2be80eb068a0c1422480e1093a14e419889cf082e262a29cc3211a5912764e289d9089f0cc42b08d768893274439083a6860b0c144dc40eb8cca018c5cd857d0cde1fb459780eb0b3217ea1f6c57b0afa14e422484f9066200643db83ed017e0c845c54417853605bc20b43ed8ce23c9a182c0e11386262414d8796826f00fc096810900c605e45cd857b0cca04dc2b7830507da14d422743ed8af615bc33287eb0ee60fb459743058af615bc2be8665139a201c32886331da21a7c4fa88f505e239e4245830513cd113e2658dc7093212342b0837713d2273c1b58d8c87db1a7c4e1856111d20bc424586ab060b12341f68d27022e0c1209bc12d00c604dc4e089d7007e15ec2b7832506421b942c18d52826f00fc0968063026e0c9444d85350dca227a09bc57d007e04b408480630af619ac33285770cde15bc192844f0bea14d437283c50a6a19fc03189c502de0a9c1ad89d101da268409b85f10ac21dfc4ec86fd093a0c2c16a86528beb018c4db85f51cca270a2fac4850ac21da44c4444f807e04b403183250af615f4337844f0a6a17d4372c3211aa117d629a867f138a23b4153835b13a203b44d080df034e2632227c03f025a042403183250af615bc0bc8f5f0fd626dc47480bf089e068410680d100ae28ac2fa444f889e26da355c9b5178e23a2319cf071f91113e33f80d1089e1aac31989888d5714d41908b928c67267447480df0bae05a40cd443d81c63f621adc72b145d09866778cc307422c120d3c16f0fe1066e06085ad0cad0426096803f034e066c45182610d0e15f42bd847d13920d3c337810913ba0d14070833106b62694149843c86b7068415482811326166c14d8be71d36096c66941098d0e1fec3fc857d0cde20141f48c9d134a037c149805d1bc63a6c16a899301a6053c4788fdd0211098645189ed0a6a15f41a786870af619bc0b782a704c203b46fe89dc84c30a9c0b78687134a037c2f8877d0eea1dfc35686e50dfa2ad4786830b0486264a0cdcb9b034e0d3c388812d0af615f401f866f033609840b9899f0e921cbc1ad805d0f3e22743558e8b11420fa464e8de3112e034c14584c11f9e221416a81750213020c084814089830a2c260435b8af615f4332866f0d560d6444c426183361a140d3834f0e2204b401f826101be0a4c753426182e2267c3a886fd17361a141308b2f06b61f447e786331d790d6e332866f06b3068415483590501098618e83190fca3b6c3fa80e10fc60a6c501419b8d0a069c1a78711025a15ec2be803f0cde05cc4cf87490e1a1ddc0cd82610be2229a130c899069e03b444e88a7114214d41ad419b834e0d3c3888173133e1d243bb868503361fa41308fcf01be3f6c3e785f18a6a055a0cdc03f0afa15ec0d3834f0e2204b433780ed0be228c40cd45f182e6267c3a487770d0a19ac33285770a6a2ca415388891bfa17c42ad82d50b4e189432789e284c305cc4cf87490eee19ac33285770fd226a4130853516520b542f8855b0b4e18943ac4719863a0c643fa8edb0fc903b60d080ed1f5a0a1c38c8eda900b06841548284834f04b40d3806313791fc605e82e915791fbe677858319d91e760d0871c8eb3193c4d541a7834e04b437fc0631135069e0d387590f3a04b401f86ff00c61c4237fc1710d0a267c3a486e70d522e6c3f88b2f0fa2268c0b8866b1fb63f3c16a87ef1f8518ce16a80b9130a18cc37f80c11d5e05d408581451342127c4d547f193461fd43f282931f9e2ad450f82430fc50fa61f480eb888a110407583488f3b04b40d387590fe200fc1e3879c8fe30a24805479d973605c4342857b0afa1e7406f8fdb0cd6199433785fb1f9e0b543f684f90fdf) (q (ReplayFast.packedGroup 6 0x67456949878d1e133a4b6cf611f6a12aa4adc95b05b623723e8ca83150e11dc49547358e6a1f446638351199d1cb6233872c8a0f143c28347e98ab61fa24b0c297166d25063478e16892f185424b42858bd20a1249cc2fb1ce1249e01c8095044e0232481cb2b12060e541cd8383163124761c18cbe922b353c59f838b1b15244e00a801d00c9244604a8208921f0854430490990d621cc1e888629207240c1c283971a75240e591837f166123f64b283c712c5239e6a0839f1669007e00b801f00c9235e68f835719f5229e59a8d810716350244dc89b10c122861e283c3076e299a44ec5131e4120de2908fac8fcb1f9441b489b8432214c1dc887890c3409c1e3896c90bf290c1dd8a44906f24541dd8918906733b40db8c3c83bf02fc0ef480991160a9c4a046ef87360e0c59641e5962a2fe40f28c6288eb1bbc287803708e9141e28385011861201628185090a1e3572400cc21071230422d9c58f0b651ff600a8f508ff716342d947f992ba0b6c46f47f592ca0eec4b047bd906e1e9442288431cc61ef23f8cd531b96102c6dc472b830e1caa3f5c035082a1dba3f4c5071c351f961e283b712391f7e52f829514651f4639a835706aa32f21fdced507f51c365288a5c8dcb1b94153870c8f9f02fc55747b79a4617b468f47a38f460e4c1c08cf68f4734341bf8cfc8f3b073c04282048ce319ac087867105a51e5e04a8e0c8f1f3b1c71d4787863a006418b802b0eff033421643ef82220fba372c6e50f611dd61c58cd48ee71a047db8a9c8e872c7c6c9874307460e7c69d46318ac218c23b2ccad19720e24657475988de04da3aacce10e971d2c6d347398ad213e2398c76d0c551cae338802c8e43123c326412b8d7204aa07ec2f101f91c6e75d81908e230d4c79e470d852a1e8a37fcccd19da0d4c66146e5852620ca366c6451c651aae1da8ea68ce319c405680f08cdb044c5e24657806e00cc5c846338d060c2a307cb151a160e2c67d40f985b603e22c5c521069915de68c85831a2d15461c58b9487df0fbc23144618b3608ca1f7c46107de12aa299cbb90b0e16146e3452f890211a449344cd9c660f3225dccbb16f2092c63e44b38fda3bb221ecdd501120a9c3d043e985ae0ba41758912877b147462741a781c2069a1d3c2a7053a22b2182c185040909ae6c08d41070e36820cfc19f12060b6c500419f85d20b5c487419b8aa20dea0b0c7bd05d2203a096c67100df01bc0b2412989ee0ffa084c8fd076e23ea07cc2a709021b4a076c15d0135027e153843c80d703ac01f809f00d619b407688d280d700fc03580eb01db04240bc8665200a133a035c06b0cda027c075803f042a25f454282a70d0605bc5cd8879165e03b4783812d05aa0c2c37d86b902120c14552892b08ca124c040812902062a0a076c68302de15ec2be866f14e203b451e879d14fa0ef451340ed854e1a0c0b785d701be066c513406b8cda15f4075803f0cde0a045cd806b0cae2b845348a89165e018c52f80ed07d229fc1a28565099903b60318a5f074e29da035c03f01d619b4076816f173615f4332866f054e385c03580f90c6629ac5308b2f07d2183c54040f9854e05bc2be866f05de38b437b872f01f22cbc1f482a705de1a0c0b080e11d35058615382ef02de38b437a876d0dee1ddc341856502c2288207cc84910a628bc3f6886a80d700fc33280eb0cda03b414082151c2e1a0c0b7857b0afa19bc07c832500d629e45308321033e29043ce8a2d077a2a020cfc2a70d06037c6a981f11d3501ae153868302de0bbc71686f70dea1ddc3b6806b0b52067c32d84850c5d01ae15382ef02de38b437a876d0dee1ddc373872f0d521bcc3418b9b0af615f42bb866f14b2218c4308a6310be28bc59784b30aca29bc2c581610f3a28e42eb80df02ae09ac3ab8f15156a14bc299806a81f30a9c0b7898112ea3ea471686f50eda3ecc07c43a7864a15941d343bd81c21754150819a81db19b404f80eb150a2a1c33b82ef054e05bc18586f70dea1db470e87770cee0584513409f81d603b404f821711ad027e076809f01d619b446188c9077a1aaa076c0eb01da39f43368ae10d9a1d9425d46cd84da0a2425dcaf7011103b604f80eb0cda03b425d83c30d3f0ee452944bb8ce21b32076c4bb0cda00fc04f857b0afa03ac337869f01da3eb438d469f84da0a242bd857d0cde282c17380ed14b6038481744bb8cda027c075869f09760854508469f8cda05c434f46cd89761b3234fc09f01d639747ff84bb05661a7c7fc901d0312403204fc0eb0cda027c10a86d580c6224a355c8b1053a2bda04fc0eb013e018c570409f8cda03ac0318fff0566027c10a83b912dd181e7718ee0813f1a7c444406b813e181c035469f81d600fc0f881e902122fba336c21701d5195e10b887e8ca7085c10a87de8c9f11942194633842e2202316c2a90bfd127614d849c8beb007c1a445f1815237422c8c16b05d20c2a29cc6450ae5127623d8786889f02f417481de887b038434182f11d3504de25987930c2604da0efc16903be0c2a20bc98b06d626420efc6f70df61aa435c81de875f037c2eb865686b707d421d435986b2238c16d898686b30ba416b88e682fb0a9c75785ab02f90c163358665093e16e432642818a9215b210dc183030e0a02096c66b0cca04b20efcb7701e5) (ReplayFast.packedGroup 6 0xd3c1b0836315f204cc53f803903da160c27e8001188e2e3c28e86050a7a00b43ae80711bda000c633400180660c64027834f06c20d8c57c813314fe07b42c1800116c618144ec83831889181601c81850ffe18141014001869e000253fc1ed09fa29fc70f8be115ea2c6c000c51d1e7e1d746f4800094ff160c27e86c30ebe14f428e8c4707362bd2099c36306c204cc1b08363009e0c6401c8a7f005a06141064a7f80e62a046a18a7f1ab92a065408a7f06fe365a540cdaf0712360a099c133169a04cc5408b3894ff0e5453f4a8182660e545904a7794ee0aca53fc3831a7129f61b08c4894ef0aac2f0828687e303b47bf83f094cf0fbc2534a63884e3f8203fc4ef00fd178e1ca8cee87e30c641a184f90bc60fd4222802d07e23dd403d43f586320d0c07383f494bf338c1bf8cda87eb11141fa84f894bb338c1cb8b08945f2b8c1cb8be8835f06f40d74a2186fe0e246d249cf9a260dfc68549cb939e272a4f3c59913cd28466d18a5d18a9276e10480710405273e1bf838b1669272e6c083971659257e759899c8393143c0e448e19676386473448d38c8a3cba463cce10b0e33b20e0c1c1037630a22c4c7911c31157607085891df513ee2ef84448643153c0fe8aa8862317a427d41f78642303203fc1d11c6d00be52f8e6880270e8464783a3002600bc5b9898d084a328a017c39b06ca326a009c02f002601fc4af40138722234c009802f065232647ab8c94805f2f744e588c711c21064188840302f6097c0fb86c10d8a1c8c3b189cf194202842c6802f0aba0cfc1f049cf8622146c64f855d8a0a16342ae87fa9397231c4708423194d234e1cd8c9b11a6137c7c4407f86be3252017c0a1062a00bc0bd825f03ee389403f86c092bf0e6c64d48e18746328a469c39106f63262463c39b1d92326a401c4df145d1f7e031888c8eeb0a4c29841cb87d2072a39ec2d701111c7e10f8c7c88a706742ca43b189c215aa0a8c36b0c2604143c984530e7a054438f83b08573040415c467988461454196414582ea051233ac03b139d183630688d30776231a306c3b91ef9104e61384131859130e234836b08a7130c30684528c6319e431844e791c20b6c0e6895e899f1784301422181460882223c503032104ce0998397074236ba099cd5d0736350a094c12915fe2c0c1bf8b00825304a46608385197d04a61cb87748167276c702849b02ee133c3318a6302661fb433284b50166039c0768083133902ce3f68445088e013c0b280b302523b02190c9c11926091c5cb413394c6381424d8227064201640998e6b06ce139c26e834c89cf15ac2738f5482670c845318177099e19943318e0513b6261c25a81330ce91c4e6618ce9081a2df2099c36106320164031813305121cfc10d8ec10fbe235c04187128fbf36946a9837f1006363a099c3610632018c3ef806311ae022c041813f026605944e58ce1056209d410949cb872a35446618cfb0b020ac40f887ff01d1235e708839b072a2c72401cf5509ce0dda33ac177099e199470289db09360c8425a8a630ce91f7e1598cee8ceb0d9c515831709ba137c27283770cea1bbe3ef86ef1b020e4459a47df9b4a2d0c1c28d8e8ceb01647608063010605940748e4704250ea66818d130756342a190ca6302ee133c33a8e05093611944ed8987044e12d44108a670116020c09f81330ae20fec35e8165068e03644018a7701d215c429983210752230c3ef8a6105de3a6a1d4c93b11ae0edc0f88a11144229ac53483a911910c864ea89bf13960edc1904a77830a14cc3f387fe900715c429988811212200c2b28db889e713cc272856a94df13c4271856a94cf05dc04d4a6382ee021c04d4a5f9c162cea078c0e501e217841414a5d8a3a14f252dcdef0076034a529cbb31aa610346dc46c78a1a1b1c3fd48bf8cfa0a7471686f7117e1bd2528c0a1081e16341f14a4d8a263c8a523c89311be02f44a84a438bbe1102079c0c102e203ca520c5bf0b6e13e251ec57d0ce505b60b68e5a94071a3424784c6822b04545014a3980be00b24ecc03913b128be27785ca828705d40a14a2d82f21322515cf1906cd005e28a832b002e13e24f3c31b0a22279a510ca6b0b5229a2508ca4d078a298a501c111005914b6296830a935b1a344d64a018c2a118a08bc1171d2527d628684070c4e096c3fd49ed80860caa4f4c68f098d279e2a684f88f1b020c3c649e389ce15ba4eec04f06c201924edc4911c092766039802c93af01c401649d1835a01924e7c0ab005908862c98220939b05cc57849c58bc219ca02ac055138927064e0825f04922db24e4cb1d164e0d4c5a049c795da092457e49c58a520d22162c2c5183927065aa824b17b116be2d78867110616b441345af8b5e21942d58812936b2edc5ca8387173d16be2d485ae8b3f37c4108459d8b3e1674339459796662d2c1c38b248b2b165c2ca86729367185c16949b1955605922eec5dd0bb613e239cc5670e7126b624c84c69357177c2fd49a98b7a2a8a326c68b0c99269e2da8aa2934b177c223414f8536053a4d1c54d06f9267e29286728beb3c4c2fa499d9e1e00b44c8c04d042506be0d781bb187d206e40d881d165d10d621a8a8b085917d616b8a4689db13b42fa432188060c844108d40931b010c193498b85d619f473b8eae8cd3198433485fa833b))))) (q (q (q (ReplayFast.packedGroup 6 0x4a615983e7004a2be4197897f06c6224c0b782a70aba25dc09489810002156c1b0828512a21adc3b4817908ca1322094c363004a2be41f3889302de25fc3ee805f094a00041b0804f065e0a9c2ae897707e615a42b3834307e20ac46f88128894b0004012820d042607f4035441389ba3cd21f3c02507ce0d8c39f82b1118d0fd6287895687e701ac10943e7809e0acc1f34343868617a438e43e7850a162c10942b7976a2d6c1248b7281db1a647cc408f86060802014cb2f152e13e2012c04f0a5238a40c1800106c60d8418c805f00c62cec3028091005200947bf80ed013605e4047802d0b9a073c337807b005e39a44f383e70f1a0fd415b83f3094a0704209892114e20d7453c44a592fa25d444987cf11bd0fd62b483f087e700bc15b83f31b42161c5a383971aad0fce01782b711ce161c72b821912d50f9e1f38f74811f018c047802e816b08644a5408f809e008c0c183190cea00040148063016a08440fd805f1d120d8c01285291c522cec048860506c239a42f483eb07e60fd44d18569013605e44b68063011e067c10c84e6816b018c0c180010c0a19bc332802f1cd202d41fa88e10a223f02012c183009e0c640128e9081233b040ba81650136020c074408f8f46345467c839f162500a6014800100c62cec02f804f011e02442f084558d16180a048c00100be018c0148605167614a40c1831900d6084422a80e91f32024414185e509f2019c252858983822022252c1c1042e3a8222acb3b0a52075430c8589005d023e59d81830632023c300806b042239a470c8e0b0b4602d401681d50469023e30285110ad900a600080630c0a2cec2948183063209dc04780290c31104e72b81bd08262d6a15bc455094900a6031802900020adc302c549152d0ade59d827703060fd4288857115460aca014c063167609dc02f804f0a52060c0008319005a075c04780290c31023e332806b007e0a044eb85fa8053018c59d8e0b0632013c02f8183005a09dc2949003051238a41b18211038e0754302817902ea00a40fa8215042e1fe46e786891126257446f86f3011e04043768975057a0f9c309897a83eb085410b897c82cf2fe40f58b14825b347c0de8bf880530a2401486870432222c49e89351262236c04783c105b624dc4e683e7056d00a649f88a5135e23cc4f582db0202398c45c89d50de60f9c3768e8313c900061b18361009e0c64014812d00be0004016879d01d608447598438804b013c2948e2900c6024c76a802e8003018c000802f00020094294830f04ee013c71488b100c604b41448029065e0c641e78ed502ce05e4049817505661ffc1088805114a27ac479868903ea023c4ef83eb13a92016744820903a227ec18147ff841608140754001800222c4031836106c62be44028e3b148e1ffa000c063004a000405580a9014a29dc031802e8003018c02f80250052013c18c8001019a14a48018ec102ea38a40b249fb93ae2a8a3c6c02d0f1a033a2a2c3950a89083e0cd820e82ff137c796412d83b62014294802500c6400c02f802906c60d84027831913f600b4096817f00f2240a096c21103c2024c09641d783ae15ec10849fb80c6076c402802f009e14a47148ed50126377a402c029009e0004109866f0b1615ec01f83f48fff2ecc5d1839517210c4618880b51c15009601287ff03890d361c48cd4804b0d34402802f1676386405a80250f2200a4027831900be00b43ce81d500d60842402c34d06c60d8457c82851009083e6f8820e869b27ec0008023002a071457c802906c60d840278319069a149474b880493f700941b183610ffe14cc2f1876183823a82012c0250ec21ffe1b08363034214cc2f181e383c60a4c3ff4577980a30942068b5a804b1d8459d8601033206748058363042200940ba80f10aed00963b0900b0c0206640ce8e351676271434780248ec30c640148001004600543b081c515f20d8c1b08804804b0094014c18300520002402c5331622178a2ccc303041100963008e352016018c01288050b31276634585ca900b14a41094599a016084c027834d06322cec0178e19016a28e2012c3190046009400081990a522cec0ce8211138a01e403a81d70d1618647478a41005e16641ff4507900a141c60584fd1811275e2da85bb09f1255e01b89568b0b16142c38ba692af3a5419145859a8616146ae46d597d207b467245e399c2178c66146b780c60d3c36a897f12fa26044ab81710bae037c14b8eeb0d6e2fac66185ab039122de0bc809a91630d8c29947ff851622c23b0c5e11d2d10e66f8890283eb038407b81f50871181676a857782fe026a273c4e70a7b0bc40e541f39a5215da0f1c9fb053622da099cb3d08162d12000c1330002140457c8363069e14cc0f18da5183628440f680371ec5078e1b18533026600042808af9069e0e546158c5b006e147429e80030ec22d0c364817f0fce2f82004c1e30011000e79f8ebb1c3d000600083611aa500061b08001000607cc5e58361163a05fe0c2804f063200e44eb400380020d8c1b0817f030a300c0018545870630020bfcaf90266160c53e84fd069e147429e875d1bda37a4004836118d100262a28ac7001205fa001c36106c6300c027831913b23efa000c1330b0613f457c8361069e07b40008be10d861d7c29e851d189100060198319009e) (q (ReplayFast.packedGroup 6 0xc5c1f18d5507ba301423d816105fa14246a9818f084e204a0c7c31702f60d3c01080190cae2e441b986c113a2063a1b9c31d062e351c0518593063634d418c8d2d004e13c418686d90e46088c1f082b506721a44036806918d22c740fe81d885fb0c7418b8d4707ba028c2c98c0502f60c6c69a83191a5a058418682fd0cae065c36087231e9e0f8419b833906e61d4a17ec31707c6355418e8d4707ba028c602847b02c213d401584e30032109c23e87f319860bf449a43e3863a0c5c6a383dd0146301418d8d35063234b40b0830d0a1a09241f18b9108fa330c35f8191037e354235fc31d062e351c2c986c50ec63d046a8447d862e0c6c69a83191a5a0d3c1868f91189201246a883df06aa2c7404a8d4087bf05ec35f43dd862e301418e8d47063634d418c8d2d08f605841868c8f07ba35541f18b9107be096c67d813d12d50f7e18b830d02c20c64696831b1a6a0c746a38c05191e0f746aa83e30a1a05ec23d84f5005608cc11a8edb022e205440b833907be11f458e86bf806201a475a447d862e00ac5c88019027603321f1c58d0a1a05ec019869701421b04364872307c20f8c19b83390d7e0dce1b9869087bb0c5c23d847d1722301432b8161069e13d4015802109c6006418c831b063a08cc11a8edb022e0f74548880d04a6330c1548064901b0c5c18c8d2d102a0cc4408453d82f614242a18ef1032d0f7618b8c0502f60c746a3831b1a6a0c64696847b02c20c34324864519f6354c12c85090a86205c40a819707ba0cdc778447d80560c5c18d84271f2a374446f447b88fa00ac18b801906360c7429e8d351a8e1134406845d085a033431c87f70116238222ec31b063a216c244845d0c72116c433815b0cc2132c23d480d863a0c5c6a3802b0032100c20480d3172114f618b831b11c20e1c1c980951b0111f60b0831706320c6c6a78d7306a2368404a88e082c30c5c18d81610a7a203423e8d4f1b160dfc04a8da088fb18e427a84e309e213ac04580950fee02cc234847c9087399440c480d8a7a0584406808b0fc5203629e81610276252c27a83170636210c12c880d17222e74287838917663d34201896d12ad210e29e8161027e02544d745e989ea138c20185cb106514f627184f1062e0c6c47088df0bd214f43dec64b0ad517a618b831b11be05844a584e309e215ac18b831b11be238432286b504b617a235ac3170636231c6aa45e98c8a127c0158019053f25ec409416180560c5c00c831d02c225f414f4385862e0c6c4e588a71a6a0e1458e429f82c2252c015801901aa20cc40988430f8220343de807d012a018c4d787a90fae25d42f480bd053e219c24586b4901b096c12c8bb48f7b0c5c18d88df11c20c74174853d0c960c0c08b84a882c313d418b831b12fe05844708f4d11bd058627184f50b92172c013831700320c6c0468095004a05844d7891505f21ef4135806311350586012831b003200ac06a8317063a0584031880d022e128c44d826a901b13d40158235159e1ee416d880c92ff0c5c18e897f085a261c4d18095135e27042de8645087a058403182b30bc5270627a84e306360c742e28025094e045c0e549af862e0c6c4e78cfa9347138c27883170636237c322856a8a7b0c5c18d860e839714f40e54987863a0c5c4bf842d0636192448a898194de237e76988df1a6a0e4458e491589ea138c32485c506360c7404a8025094e045c18148e1922a238469a838f163925fe0158019019925f6066843092f7034c4194977862e0c7424d842a92eb006401580d509ea20cc3f987c10f520be405e8235056d25b60d68259049a00842758acf16fa3d745b281b3176125ae18b8019191e3e845c8457780560c5c00c831d080639242bb80d5027a309a4aec02b00323cca4a5c31b18260c5c602838b06fe2bac04a8c1a91bf0e2446f4935861233ea498c1cd14921f763ee820c9243138c27881db1e8e377a473c31b063a304c2268c2491c30e1c1cf8b2c91bf0e8459648dd88d639d2463cb450716364245cc02b1ba122c62bc885490b30c5c18d831d1a6a102c6c34833862e0c74416ce611aaa2ed42068dba901320d476d886e900b0ee440847ff86360c7450047f9819a39323f6c48f09111f760d0823284ef09dc0d547cf905e3b6c43447c38f8621ec342887e8f8719fc34088788f7713d42718317063a171421547a38f763b6c3e14791938e2d2a244c31b063a3daa23dc47b0912120c42e447b8f8211ec3e345cf8b9e1fb23c6c40d1b791da60e682008923124431c46b7862e0c7435b471d8bbe1fb235bcdb51a9e102c6e24699862e0c746da8d4f081a2eba31cc10d08b91576242846f10ed042e3e0810b10ba18e47328a6f062e0c6c3a1410b8aba043442d810b1072184c07d81730d12218c1e384c3109518e604588630c33085c3f945e986320c7406f80e10b3320b476d88588abb00ac00c80d30289152e7c087910162035a1f4cae715dd090e12188e28397072c1f48a0489cf339c611824d1a350006000804f09ce1292294cb8717fa097c69544e780020152252cbad04250fc60e6859887cf190431c8672868707ec183432f8a2200a20fbc59d07fd06d61ae88dc835f06bc0da8832825327040fb402582f2261a000c0010252013c01282130cde19942a4900b0b1617ec288834305550a162a4854b0ce5) (ReplayFast.packedGroup 6 0x34036c3331825003600385eb09ea138c006800f88061722006c005062e0c74409842d001e07a4006400f800a076c013831700320c6c79c88e0801b0c6c1228d0a800f001c0b0800d001e01a418b831d0112204c38e842d0b7a205405c88270f0e1e8431c8df5102e237440c40698056006420180d3062e0c741a08699081210446a3400f801a0584015831700320c74215829e801b05840c0800503b6009c186831709d60c6418d831d0312062c0c6800d180a304c6128c0f185a028c285818f081616c4133876b061e2f0c28f8753144a151c5e7400d800a07ac18e8189031a062c0b08181000a076c01384f1061a0c5c27583190636003c0068d2d1a6a351c6aa80a30a1a16c43b586d90442088c13382b5061e07646248c690a3e3e5a006c18b02c20c6418e850f006e00340d6819500d21b0c6b78f291b6d003e015831700320c742018833019e04ec0998b1c801b0c740c6818b02c2060400281db004e13c4186831709d60c6418d800d1a5a34d46a38d55014616c43b587710db208841118267056a0c3c0ec8c49001e31a2006c31d031a003419187010e121b64036418d8b26163c6dd406d831605840c0800503b6009c278830d09d60c6418d831d0ede36446dd8d79014608841118267056a0c3c0ec8c5d18ee003e024806d001d062e0b08007062e0c745f58cc319d233c428780370b26102c2d8876f0ee21b240cb81ad0019062600381890316063417e8cb2831b2fac0f480048317062418e8317000e1c4c18b800719862fac0b083190dfe33b40de81c883130584015801904720cdc0c5818d031108e618b82390a06143c6a8423984720cd20c6c317006a00cc602418982c20c5c18c831d031a19242f48239067635bc6a381891b6d0cee0b0800503b6138c278831703da07ac03485731aa501a619d806906450cee27587010e121b643648221032e099c1878af88473060418e8c250b2608e20c6c18d066b2fe400281db09c613c40f885391855063600281e9000a076c27184f103da14e4690418b86322e6418b8b9116b62ec40c4c1bd1e6105860028317063205840c5824103120634123824906720cec19a82fd0c922e445cc85e917620d4c4598e38866b00ac00c833517690cee0b0824706760d021a8c3170636330c66b838719d50d0618b831b063a2e442168b9d17562ebc226840508b90cee18b831b02c2090412382490672006401580cd0272238219cc02b062e006418d8cfb1a46342c5c280d3084e09161c38d1c82c30874015831700320c6c6028c1302c22fe41228acf070e30b46138337884e034a0b0c31d184a164c0c0802b0032058411c8c2d04962d6c19ac13d019908e62bb8319181e0c6c6098317180a00140ed84e309e20c3417e864916b630a4280851b0d3a1c043a985430ada30aa0b0c577063a0c6c6098317180a00140ed84e309e2309c473845d071210ac61586470ad9001e18b831b02c2001c11c823d04762fe45ad8c05182630b417e8333870e309a17ec42712b9001e00382150009065e2878194800f065c002821705fa065c0038319063a309460782210db61d7c71c8c28800f065c0028293042e0c6417e80070fbe203a17ec00503b6009c278831d0a1e07740ca86c10d861b643af83331b6e31cc051859305f90cce00281db004e13c418c831d1c7214ec6b78c6b09ae028c17ec1d9056a088a0cbc00503b6009c186831706320c746968d47180a028c2c981971aa2077410b851b0a0631a429d8a250eb906ee3298004832f0c5c0dd8c04831f142c2c782210dbe1dc47a24161847e169c1448601011101a618b831913920254005400d80320d3c0108064800b0584002831706320c6c006835106a624ec04a8b7e801b001418c8161062e0c6c6b28d7506ae24ec04a838b1391002e49d835106ae35d2003cc0f06a630a2002c47b02c20c3418b831906360c746968d351a8e30140c7840305fa00141eb83d9000e2c74006836f0015003627a83170a1214346a98f4d1aa9002e018817b07be065c19d8ef0800f063c19b847b080622e2002c33708f60c5c602818f080600ac1f1831702c230140038d53066e11ec0c782fd061a0c64696831b1a6a0c746a380050a86100c015833500d20f72002c5430a12003400283db032e14f436083330e160dd2003c33708f60c5c602818f05fa100c18e8d47063634d418c8d2d067222e458e803106e6134426a84d9032e1b04003872307ca002c1b6834086e70c5c602847b031e100c19b88b9163a00c41b982fd02f60c746a3831b1a6a0c646968161061a0cd405183db191e3e546aa850d032e1b04385875306660dd219cc47b066e0dcc18b8c05031e0bf4201831d1a8e0c6c69a83191a5a0584015830d06720f541e9833507c700c41eecdd116390dce18b831b1a6a009c00c806d00d20dca1e9c317063634d4013830d003213442a383df06e731a458e813b03fa023219ac17b06e60cd4198800f0d221c9c36083d286e705ec1ba83730e2e1c5419c86c90e4a0f4e26983e486e7003c38b8374866f058423d8317063234b418d8d35063a351c602818f05fa195c419840309ea138c1868317063a17247a6871d14a6205419b83d30a790bf6201831705fa2e4441985e904b2192467d42fd80560064069418f862e301423d83dd07c635540c78241048e33ec5318b90831f))) (q (ReplayFast.packedGroup 6 0xa7440c4127819e01a430a8489024b0ad40108019063a001449081db05c638f40f240cf80d2122423287ff063a379c3f6800f0f8e049406787b51d8e056c0138019032e026a092c3b90f7d033e34084bd0e921ddc3e481330a6e0a942f9406982fa01a434680cf098d041634182a703bd033e09b812508ca01a411380cf0c2612bc007800d06320c6c18e86830f92214c082836b0f2621ac48486f10baa358c6bf83ad0eb5041616d816b001e1a0c0828319063a3b6c372830b0df61ae437881270f2602fc3d34137824a0034431412588ca033c007800d0cfe049406181370af2212a061c00f001a0c6418e80c2826f04dc4254125801e19fc2328069044e033c092813302a204dc3df41518af21efa092c2db02d61194067800f024a01f454f86b10d661cdc37a87930e9e18cc14a818c824b22dc03441038af204da067c069001e003418b831b10b605f411387c5090e033c481807d05b605ac54f86b30dea18cc15387aa819f138c278818f0add030e2ea85d70b3101a63e1800d00d2040c06180cf10b621c43e28e630f55040e03487c30186033c439821704321fdc3c787d8819f033c23483b902a1033e007800d03c21d6442e40c38cba15e443c887302e60ee408284c280d31f0c007800d10962144429884f095a1cb41e384670c26063425e85d70e921b443ad87770afe055a007c00d06362194034887b08f2030c43f83c713361d143a386ed0eda003c41f80cf0c62220c24b8875000e1a82007c069001a0c6c18e811702061284007410390fe030c74c81cd042e201a067c06910f621fc1e3800d10ca11e44cd87450e6e22c43e180c3095a0c6c0678883092e21d4309874f0eae173c43640cf85c20222061c7cb019e21d4081818900d221ec006886508f221fc3e183c7024a030c04440cf8312033c3e5806910f60034432847906360c7408b87ff01f61f0c727816c83131f2c06dc0810009033e034887b001a219423c84f509c6170c25586b680d301a4441868d00db05f4706406989ea138c006861f0b860c744328a6f062e01a2007c00d09ea138c2e1887f001a219418b831d110629bc24285611b7a35642058dcc801b003443f800d00da21ec00787b102e2036c27a802b09c613c427582170ca208643f0843d1cde0b5406781cd0fba3962067c00d0e7a20fa007c00d07722152006c319063a003476d806d001e06240be80cf062e0c6449d87a51dae20a20c5c1711fb5062618c831702fa0d9a006c00d02fb138c2788317063600140ed856f012a237a006c00d10d601b400783c709c613c418b831b000a35046c081db0ade2882036c0db093200ac18b8019063a39943bf400f801a036c18c831d03c221a476d882f0f5a0a5c3e1887900da003c3e3817d0d5a1df42f985350a6e211403187da82fb1eb40b48319063a3b6c298882e801f20bc0078871095e078427a802b103208cc49c883b0c26087c32f86eb12c1033e1e180cf109103d610b8004801f124c244400d801a006401580cd062e0c74726800f0859003600680db0f4210f407a83b5044e201440c40f581b6127c42180e1062e0c7434081710ee63f6c2d386ae801b10f400680f50f5a05f457b800482fb0ee43d340f581ea399406d40f58f0e003406d849f0932124c3cd87ad0f561a0400282f31475003606d802b00320a84070800503b6003424f8499019a112472680f50c9202f41798b8481eb1f1c1c286810d55003600282a1062e0c74215842d0b4e003405c80f50d4e1b84173826281b7036c002416186320c742ea816081b7036c41388830f660a840c484f509c6171418b831d0d06079c0b782e70f9a0c2c56486fb01721b4421984650936399c43e40db831e13d427185c50056006421e818b01b602243d0816f11a21bec368817d103225dc3fc417d9cce11ac1ae881704461ee206dc18b0cfa10f411c84e309ea171406d87b11d5e1bec36881e70f9605f4111887b10ea11ac73341e780560c5c00c831d0236113c066864e82fb25dc3e540db81b6054e10b87ae81b716ac33e830d062e0c74757816f02fa1bdc37988bf0cb617442e985d70d521b8c376855f0fd2262c232843301722ad4132826302a6036c0bd81e709b60af436e8224831719f427a84e309e213ac3f1879f0ca2062c0be423985d60bbc3f14223892a18e2110c5650009078618c831d0baa175c3e74197831e02320cac317063626020c7c1db0009063618c831d10563b6c426418b8baa175c38c418986320c7407080df101105862eb880882670c6418e85d50bae1e8a07ec7310e8d033e1e08840814705ac34380fc80db15e4428406990fe15843f8400d800e17ac10e84f509c6003403485c5000a076c01384f10c8a24e40ec87e680d3003400385eb001f00140ed84f509c60c5c18d85c50c8a112446f400d800e003400780690bd613d4271806d0f76170a034c02b003203340078069062e0c74051406d80d20c5c18e8e6500da028e216881280db0a242d38319063a02e440c87a10d0205c41d78f1710163b6c40a400f8b4e001c2f5821d000a076c27a802b09c6009c278831700320c742e285c9085a02e4066893903b2003c12083391c6204e40f0400f862e0c6c0368c04801b001c1a8829d06a2001c2f584f509c600340078317063634d46a7831d1a8e001c7bd87270dbe0a54110400d8636) (q (ReplayFast.packedGroup 6 0x67456981b3045608e40d38ad107f22b3420681e507e908ae11582268473089c0d38ad11f062a3a113c227034e2b441208427156208e454a424183be069c5688a950482057c5478aa70be22a32120c259156108e612c8a8e844f2b5c558825b1529077e0ef82411529077e0ef82268457069c5688649096a12dc09f84a6844f2ac41138a8e8023004450b4227834e2b447c18a9504922b5a112c24b12b1065e0cb848308d623fa111c29905362242066c03b0199088628682490b6508763a08abe83cf00cc38341e59f262a320c5c0e1031507860e1821283bf091c54a41a7834e2b141c38ab9034e2b1425a8a9903b30d941e641a79eee069a0ddc5130add069e25b8e0915aa0e8c5464197920211dc511419584be2da20c7c2550111063678d819082330b2408c40ab8cde19942fe4043808602ac20f80d2805314844cf4005800a00a2048c00501210626002832e82fb00144eb4173800a1ce203fc00500fd05c6002867482db00145204017800a005a08ac00502290586002899c82b700147614157800a3b020a9c0050bb905460028e96829700143954137800a19b2099c0051d9d04ae0028f06824f00142e64125800a3c1208bc0050d95042e0028b2e820b00144114103800a3a4207ec0050f0903ee0028e0681eb00140a540e9800a03a2071c0050ae9036e0028de2805b001401640cf800a13e2061c00500be257c04d40bb81c20cf2015c6830055009e27b80268147176c4d3407d80e201f2023c4af008d01a6450870c80570a9c0d340278bca08aa010c2931dc900663468eb6801f26cc17f400d97b62fa411e8b58800f05e47c54005800a085c00c81ad004e003c00685eb09ea00ac18b8319000e08cc6408c8f194a32540e18e39206230da00cc027001e0034418801900d2250443587af10f2038c0b880f70d521d24344889b09890066010801900c9009e0068027055206ea03ec1f90589009e007800d0bd6001c64084f5005608d43d78319063a3b6c43580e1001e003467480050bc20c6c08b8909103a3be417386bb1101003e0c7800f02a61e7a007c18f0512003c01384f103b20034036d00b042101a638e800c801f0a4c14d880b05460a6c27a84e30faa254c48281cd1036085c3f1400d80d20c6c18e80f5107a045c439800d06d6214a006c00f00da03d405187c310f20c7418d8069107a045c006807d121221cc05d83b508de12f43a4877701860c5c69a40bb88de0c5c18d885307720dac69884bd1caa030a03ec0f5014621e418e831b00d220f408b887300fa214c1dc852a80fb03d418c831d017621ac76d8831014621e43e1807d00da0c6c034883d022e21cc237800f001a0c5c1da84bd0e921b9c3bb80c31a92128449c821d12c21eba061c319063a3b6c41885d70f5e037c14b84bf0bdd02ee07a80a310f2003c06183b501761eba061c00f00da03d4034883d063a0c6c08b887308de028c067800d062e030c6a48d331a7e353425086450706352a061c00f00da03d4067800d09ea138c2e480c2819f16b440e40c386360c746c4837f1b3d028e07a885300fa03d418e831b00d220f408b887300da003427a84e306d6399442c85c31b2101f60138019032e03d43e480db01ea0c7418d8069107a045c439902310a501b6034800d107201b4433886300fa0be430c407d8c2e13d4015821704321fcc49887d680db0034110807d00da1f0430f8a6f032a04fc04587f305de348203ec00d00d220e430f8221063a0c6c08b885b08e601f4051886280db13d4271800d0c3e170c18e831b00d220e408b885b08e616bc0824069819e088406780fb001a01b43e080fd0922216c23980c3001e19dc30580690b5e204c31587890eee17bc15087a881fb03ec006806d001e033c33b84f509c601a42e185af10ba11fc3e0860b020a03f408583170636156c081813f05ba340207ec47f0c160c6c07e810b1c5e04fc16e8d10821718ac3c586d11ccd03f623f837f071203f451f410589c613c418b831b1b2a356c085838b0712165c6e681ff0ae5040e5a78e2f1a7a0e4459240fb819e121427a84e3001a01a42e186b701f6033c00785a909ea138c00680690b86009c00c81030922001413c86b48207033c00785a909ea138c00680690b8612ac08286b481f7033c24284f509c6003403485c30d6e13d4271800d00d2170c09284a8819f01a418c831d019e3b6c437806d0f9a003c006886701f6040c43b874f07a21cec397843b0f6504960ca8105827620ca081c069001a219c03687cd01f60c6418e80cf1db621bc007849110fa215c34083b9097a1d243bb87b302e61a041538bd281f7119431c855c819f033c16c8004819f01a441a806d0f9a003c07d84910c7221f4232868110ae0ee425e87510dfa033a07dc069001a219c007887708de21dc341816110ae040c44040cf852a373a036c0fb05ca182c034811b001a01b425480cf09ea138c2e1800f020a01f454f86b910c61e2c318407d80fa0652082c677062e0c6c18e85a91b2a36fc6ad862f07161034095878a81f70b6c006806910ce033c00781050f65033e245848710cd01b6036811b004e006418d831d0cc2116c0028279024901b6036811b00d20034013831700320c6c2558a6f032e1d0a034c0cf00d2122423287ff01f61fb4007812700fa1a0c0b582db153e05b435986f50616) (ReplayFast.packedGroup 6 0x19247e186010bf603b410941d59d9a059a0b8c17100ea377a0b8c1db00e200e4046412983d63972040c2b10e7e181a03ac05103e218ec32181db00ea00147b384dd007e057c109808105fe0c840ba828f013502060ed80051ece00fc109805103e218ec321815f0a26191c3258075057e075417d80810bc205a2040c215000a084c0af82b502d2394c13e813d02f207d409480971f4a02042408790825307d415a81db1736014416a8129056e05c406b890f042e265a15bc7fd0d2904a6094823707260f1c449902d0da50ad610a830c842f085c297428f9c8e026413e813c851b00041b341ab82d606aa13ccc91048e2e520f6c2b7056a1144616418982fa02aa0adc551173d031656c8adf07122b6a03ecb9b0afa15ec0b68fc280a71a2c5cd85f7044e05f2002c0051bbe014c031807d018a3c2430040c580c6076c0e18213007e3c8203ec00503b601ac10981a503420c3c04a8533051e33bc0f68bea80a700146ef8053018a015c0318b9b00a202540498071031201f409f815b1ee628b4450893a818b2e6c02881db041a08440d281a1061e19ac01f810b0156166c2da8f6e80fb024c029800500ae018c5cd805100e201f408b80db034e0624098813f027a117c0568559180e07b44da80c50636094c0f4c2471909031603180c51736076c0e18213063619bc01f810b018216942db8318831301c402e827880a700140ed806b042606940d0830f00a627f4303405383b601ac10981a1034a0c3c0cc8211000a141c02b8063035a2e6c0288095012601c408b80db013a069c0298189023604fc0ad8f730e6a0a3c6f085851fee2e940f6897308221e320c4c1db00d60844038805d0119014e02882d5062e03145728ddd00a503fe2fb85f902bd014e0108a32800b03fc0e281db173607a40d28605031218040ed81bb03b601445cd80ff03d2084403a81c503460684002834f03e218ec321815f13fa0a3404c813d00a61bfa146c15f069e00d439a41eb939207ac0f7cc29180a0d4c6074005800a076c0dd4005800a2e6c0ed860501fe07140f481a5063903fe0ed81c303dd00160ed806b00c6084c0d281a1061e03fc0ed8b9b00d618140c48051063627f457282c30b5a16ac18c828d0c86192c215806703ce0012146c21714c103fe0ed8b9b00d6084c0d28605031206840cc80570422018c028809501260c8408b82bf00a20b5418d8ae501fe08dc2c3828d14650c760c4860081df008c07742c3961a07ac5f84075858601d47cc431b842e282a146c0211185014e029828c80f701ec06d4317842e0a3a17eccad195e0dfc65842778f6e32ca0f4c57d03d1059e6f888de81db149c13b405180a2059c0ed8ac31d6600e40b081db0126084419080ed021e02b4721857083df181418b41bb8c0a06ea028c05103de2fe2140cac3042107a63378665007e01ac2a4828102fa17f20c4c51103120bf42b6405183da07a40288d2083bb03bc09e405183ba153c0ed8051062d0c6610b8a5880a301440b381dd03b60c640f8807106422e6c049813701b603b40568e4286330134310405183ba153c0ed8051062f2aec109405180c607740b381db012a0142186c21712a10146038832104162e6c01c80930186043c07680e9015a01447218f3686171a2c2ff42fd8c7a07920eec1e903b90bd612b8bfe83bb077463141f183b615c20f7c1f11855059e0f7816685e702b407742e58c52189c6d942e39e361fea170c0e308850b36056813c8593306c6d3824919350b161df891a857b15541be42b5856e097c154c247194d0a86150825304762dc2150cb7b048e31fa14fc24704a63202089c113052f043c016428d887e0bd20aec4c9098e057478140b781ca02da142cf690599099e146871e84cb1a34743426380760592122c28b1b9d032e07180cb1951090609e815702c900d62928348805300d401440ed806a03b211cc035050907de01a81f6845700d41f34091806a0242113c0351479089601a8a5a81e300d4078421d806a0fea037c03500dd079e01a859c83cb00d42ca41d9806a27120e4c0351e4d045e01a8116834f00d476a4105806a04120cec0350d7905ae01a8e4482d300d43c04165806a37ca0b1c0351bdd057e01a8672827b00d40b240f782d60b6c2968e5e818f00d42ce8400808f054c2ff403582c600d41cb821c806b00d41a781d8806b058c0ec8acb06c62afc5698035159a031c2068047033a072454a4047808e2b5a063c15f012a2a32023c1630816140434e87090e0a1a8c3b181e6806b07645658ad306c62afc0b1813d034e2b4425a84b9096e0f3c1fc841d1c262b5c5478aa7006a105434e81e50b1e1c0438487050fd61b6435187630bda011c54d80c71dae037c0b48a7b06b603da0f3c163082a00d405c831f027a069c56884b5096e0f3c70787fb08623e720f2c163034e2b441fc8e1315ae079455341d9896a2a4a0e4c163027a06cc0e44163957207645658a95034e2b4455c803d02c62b4c333851306520d3c2588a8f027a079a0b1cab903b22b545658383158a058c1cd8a8c83b312d40ec421d951a12dc1bf870283cb142c11241df884a3f8209ec1df154e079454780a9044e069c568813d0d2a3d4a0f2c1e515ae097c54a41e5952a079455c8227034e2b4432481df084614542e5859b154d0796569831f03ca0d3c7c2821c83cb)))) (q (q (ReplayFast.packedGroup 6 0xb0409a830281df03bc1e6800281ff03fc0b640ef80be01645cd800301320aac19185e113520ccc077807d024d0cce01181a7016210b2077c5e101d603bc0b38210865b12540a143238566100c0a9815a86332f24499415b80021bfc0ad430d82a6019a11ccb8117da091c64140cb9486269420d80ca82b733b45f582cd19850316062815b07220e845c640a38a2208e4051819285a72e4456e8b9917622d6c70f81bd1e550b3e1f88204859b00140de83f484fb181413e42c782c6034a15ec3190c0108a64a280ba840f18dc2e541d5869a0832083c5f90472234c26583cc819b02642f08283056a02bc11a82c7040d02c60748a0d027a041c253408f81620b32001c08f0006033403c82b6819b0a540474003845200f4001808f0a9a2934289832d0ade26b471d8b9b1eca008c03c80cd04020b543218647015a0acc0a9833303a9092e23688cc845308a4000800306ce244c04d8175019a2e8c2998da3183606f45234229811e00041b3830c80070b3c45b8229057a092c4508002859f0af401e8f7f06b205e40a9819d1282019215ec8b706b200041148735066a0cec2c381bd06ce2592114c08f0452406414a42298566023c15585e100be0a34114808f1be20ade1028348845329341148aa2852b37c40cd821084fb16f4797422b857a2eec0ec42298a2a08a4526417f82fe3cba0f2c0eb132102ee4a6894f017622320d5ca270772285205ac0b51439064e4018f2e82a709f415b81e4811f22dc04741298d162e6c07589910422084c0968e350aae19a415581a902f9023e377808f0a2600f41bd8b9b02a604a43458567045202b20a9cb9b01d6084430280a31f1904b60ec81aa8253023c28986050ad5028e051810b02a5023e481800106ce007c005837b011e084c1068af911c2026c075857d0646258c2328175039a0dac167408f80020d9c560803b009a007c005837b1efe026c0ba812d055609bc0d488e1025219ac075820b05a60dac047412982520842096c3670016070419181928253001414480ed055608ac137829502520d0c744812d159e3c421bdc37b070a00f40008ac1069e0acc00181c106b2368c60d8b351ad2360470f85030a360e3c3618da10ebe19e43a5853e86670ccc5f4438580020d9c00582b3065e064a1bdc00115f221846d18c5518362cd46b486091c3d03fe2ab855301fd08e62f0823885cf17e417340ef8ae21a2c07785fa80272bcc0098c3886eb0f141db896e86e71a3c2fd436f887208121b6ceef0ac20a8c14888ba86d7028c0b9435d83360dec1bc861b01fd0d260758210837f07441a441b3837e06ca1adccaf070632e21acc60d054621820b0d01912260582162cee9122e0b1449541538d16054a16ec90d05ba24920e0c1c107650d5e085821281df144431e80ee86a313744f1400399da333428d8002869b01343c143498352033a1a0c4ef07610b9e2fb823902d90a1e2b18fe2842b08541ac41b185ce06c210ac2e7050d01fe26f807e824b2e6c092406186ca227202dc06100b6085219ec0050d9d03ae00280ea85f73afc17d891e86772974663433991ae354c5a183971b490cde19b839506990cde66e837f19c90a0e808828484370a0c10d80e88587022445782a705850cd65178be4866706f4671400399c233b4582800317d50cbe13e8323844625220a8c21b02a10c8614e829b119d0c7614d88c4863314547c442c385862fac23a8cc283272c140c98cc2862f3c74145829b11690c3e1c48cd8861b40647b2430180ce3e2217dc487091629d2179c10f02050b3e0e586d2845b2e6c0e982cf045a036a177c0e3088907de0d381f685b31ca458742c380ce3e2437f42b7854e28c215ac09902790a964458943125a24dc24e893c837306e44cc406f81360244037429591d2270c1ae89bc82a7054c056863502bd01de03b8378837f0a8c148889883730bc447141b185d60ba447b414982922f8c5e081b917f505260a481bf0362310a007c00f060d06ce4458293125d055e189853c829330ec0d98cb6828f2e6c0a381490076055a0cbc3a91a3a065c50c428f85ce0bbc483428785b20bb447c428581d200b409e80b1050d07760ce81dc83ab3c2c0ea400b9276002c69683551aa109f614c82a50111092e01e89dc82e3039c0b840d787ee035a114c5bd0659085e6b68d4506a636ba10acb9b005907ae5748391190d0796446829d11290756044894f111222320dac1b5118a0a5445a41b585260a9c51a4139812604e20b8c3eb088504e60b180da81df08e42b740ad82a617ea037c06f0119025e087813d015a0b4a03ac1e51a4901ae00d80ee80a324a43e8403f812e04f2002c00500ea2e6c02881db04220834332866b007e01ac0b4810b01460c04114828482632fc45ea824b16a104a64b481b512c502067e7896280eb00140ed807500a205c40ba81310136000404081391fde0fcc09e819d1d9a04a45cd805f03d63ec40744081800a04c403a808103ea04e60028075026205c40ba809b009a0752098c00500e202540b8817500a204c40ce808700ca08544a0890f173604f407480e305e604e403a82b505560a8436a8ff703c50856002817102ea0144098813d00e22e6c043809501d201d4158873f0daa02cc48741f584260aac80541e997de07a45c141f1841607640b441eb8d160d9402c8df10e86) (q (ReplayFast.packedGroup 6 0xc3a05dccc919e60e1c66e40b78b72170406740b5998a0e3465f406b999233141d18afe80bf017c03540a39b4a2cd41d18da081030cdc664891d198101ae035894480fb0fd4656407780820caa037c25b196101ae14d828a80bf0a64151829111550166143899480a3164c0ab404b9e2617d4507402f85ba0bc416d8a4a80070f1c1dd8a1280030144017800300023a9401c805e805f01440018095004a01440258059051200ba02cc001000600e48058160805f000c00080950c42013c00580010006022c01c8ac115f200bc47e895b01010146000800300a237fc159800300023e1c04a80670a661d82028c04b056600040018621009e025401c8ac10016083419781fd0bc5012e000800303ca1882017c1cd0419004608a846280030044001809300b2000401c8b9b003e02140fa85e10509007e07582128003000c026809303060004081808b0022250404a801f201638d4078812d069a1a2c0e681fd03f237c41f78a67005e078c19d836d128900be6ee819f00a232d200fc2ab009a03b400181830002040c0088093034e023c0b180850116250404a8275016e28340878379005e0d9c00f804b042220942518a2b03f214cc28a819f154607b40cb404b81de26a4217866914cd007e1b3807d1f86145451540018006024c04a80eb01860004002801106ce06ec00f80f1036601aa00fc0030072013404a8093003e0aaa008c003012601640258365173600441f9808b02060acc013873f02c601bc0d78b7d1bba291a037c1fd03a9009e047827e8023000c02c804b06ca004404582b3004e1cfc1a681cd03fa07e46f88ddd033e0d6c65840278006024c5cd8103011e021401c8027043619bc108830d037d00460028003012601640258365007216240dd801100d737740e0893e80232e6c00882b08097000c04a828c8077023c016401f8306004613a806e8007007c0018b9b007601841b28ecd2032244c00881e50132244409781048077000c04c801f00760b1c025806b003e00ec02fcac100bd01ae025801f0002016403b86010842290c02f801f000602645cd803b02c60904016816d00d501de02c8003009602645cd801f00760aac120827500bf01f4109404b8006026400f803b0566054c19180d3014e02944d8401f8006017c1b28077064a138428a801f0c02028a00fc0031d9a079402583651226406400f803d1582018415980cd055501de001805f00ee0af4051c153060101de001805f00c20d9476681e51222026402589132032007c01e8ac105660aac0ce85e1019a26a414185b70b460b04217405f80be031c05a80c11c66000c1e5801f014602ec1558077042601fc80588d30fa62442060c68f0d1a171a05dc0b50006017c1e580010176032c0a986ff02b62df40e0833301822242065c68f099d02ee00183cb20320264159810706ba237a051c0b50006017c1e58913003e031c00080eb042608440518461055608a4723835103d1028e6f88a2901761a3c05188de8177001415981c1063102d602f80b50c02032a05ac2b305561a3c2f085fa80ef05a403b80b50c6a244205ac1991c8e148c03b84531e96244203bc1991c8e148c2298e4702d21374103405f80be039409a80c7055638d480582131c8e05a426e84e913b1017e00081350bd6039406382d30bc2000c04c800500ee02d4805845501e207044c88211054a07340938f8100be0a7c5f581ef044502d6063813501ca00042f582d300ee17e405a80c101fe2e6c05d40ff800a04a41528219114902d6063813501ca2e6c05a85f90177028c0b38204816b001409482a50432275203bc00114522e6c2f085a7000600141da80b500ee402c22a81c1042224b405d894f12aa22340e683090f2a182c4a34077816a000451483b5051217e405d8af9009a09d415a807712260ccc0f781bd1aa2103479d8db680ef017c051811500ee237a072c0e5026a0aac30040e5826a18047e180ff03da039207fc26f0425039607281350c020a247e180c7000228a40018099076a0ccc05d8213016a07bc13a882d037a0ad410e84591cad039609a860105123f0c2f08aa3018e00045148b9b000a000c1da805f00b20464086812701fe039415a4135818e04d415780cb02a6056c03386590e2504d600180c700020ed451482b30382054c05d815b16fa2fac14f83fd0e25046602c805f03da09c407f82b4821b264c4c789990ef6225a07fcf61022a01dc47040cb8566054c0ad8cf1198610545be40c781fe032c191868f1c66123400183cb1226406400f80991bea000406385bf0b6e106c52181d506ae077408c8168818f1a3c2188fc31356031a07fc3230006032c1e585e10d1e007c30185fb01df16dc2df8357021606a407f821081970c8c0778b9b065a16fc2db810b03ae07c44898461203216f40018099000208a413e81e91d122444181810d0196077409a843483d300140d986ff047207a42c189be84fb0c8c13e832c84530ccc37f81c1128907c607783230006402c71a805f065a16f40eb8b9b080600041da81d5042607c46f8827d0cc60cd43ce84b30452056c19dc29b03c60db4145c28b111d08a60e08228866b00140d98766865b0c8c077860083af000c19180ef03ae0f32086c10d0659075e04c80f11736017c02c8601201600b41098b9b02db06a40eb816c8667282c10c89488583) (ReplayFast.packedGroup 6 0x18415682b50f3a03a20abc20b0389054617c811e8277071c32d820d033209a208fcb9b023d03b60e78b9b01b5009e5cd89530342009c07641238342254c0e78150801337b46f48008824339941e640f98c2203e208fc1cd042208340d1866b0ed20bcc168411d86ea1fd2050c0a1170e2b7c0918bb681430284090811d1691028658b811f1a4d01166c68391168200fe6c683891aa236341c1803f1b450106038813f03f2023201fc0d50082011401f8bb0808b03540028dd31b9201146db84191d9101166148d8d02d6103c1b8858d0142097c019817b06261a5c0ab86c10a321c8c34883e1008a10dc19f8d7506be0d2a06acd8d071a370201fc425027600fc06a416b84be14142c6840f1eb629420a3c8d91d9504be5cd81e8824f061408540f98a021c4207bc015025d03ce0868f7280971a3402540b1802a02c2070c17d0c99032e2de864c816f082401d820080971854390403b81f205e405b810d01c2076c0fd800100ba2274025821d0c02082c02a803b1cca207c132868d1f1607dc0e4882d01ee0b0a01dc0e1021a227410e804b0002015c07c81fb03fa05e405b8185068200ec07981470936029a01dc601000201740e6803b019503e605b81bf021a03840d481fb0c0206ec03740e183163d9c05b80e08197072c07c80ca819f01c449340b78a9e14442b585110a9e061431e816b019e049c0868511030a153c0b580b7064a08747b3416b8c7a18d4086816b0446227410e42238a223d9a10ec04b03a5086e2228035088506f67c3804a806f00dc2818005037a3e6c75d8710840f06b400041f59bba27ca0b0c42902c107c628180050e363cfa0f5c0f7011107a60898e3e82b3056452441e78bc20c2a0f2c0050b0e26fa0f0c5b50b760492063c0c706420a9c04441dd9cca04341e68e3a83af01340e241d585660c320e9c1c5000106c6243848113a50416082818b8002070c00f41058a22038630080e081e704cc00040e1800a0b6403340df8d3618742d040c1910a037c060806311d1030647180e111e2030447b867b11e60f2435240c18182037e46d821911e5030606f80c111ea038447881051dae2392060c1d501821a2c2de89ab11de037c07988e50bc218b2079c0e111e21a2474f8fcf03161d243738243143d037e07081d28183038447888ed03ba06c407088f111e61a1480787490d52086446d80e111e203ac10981a111ca030406f80f311c5038647980e10432236a070c1d711de0384075806304260684474819911ca03042ec8ef50dd21ccc7ec88ea83af07840eb88f50d1e38cc1a785df01d6057c00f8055134a110407381e708ae0ffc20d866883af075c0f0c8e903bb23cc10c806311b5075e479853511e619fc075821911b6084c0cc81a10ef223920eac29b11c5074e47883c711e5070602b800080c3018402541bf821a0f320ddc10d00d106e610289db03a60c0a0d9c1b31b8505360a68212836f0e541c48d60836706cc4f08d5283670e7c1ce8b42832f065c1de8d748357126432a419d833a06aa0aac155042506c647483c911e506be0d78c1904ba2d5a0d7c25b04b22e820d5c6f9137d06a644e804a833b0f0c1e289ea832f146c28f8c5883272fd41c18bfc81ff0c6c4c4402980520d2a069c0ff05d2034a0b6c801180505a65bd8cc1081a337a0b0c51513d904b60d8812c80b3001402c412d825a06e2006c2a10019057649682191329056e0258204828307ac1f641358a0613fc27e8c348007000c0d5412f80460fac177412d85da0a3a094c5e7044d049e0cc820b08a501f603e8be3037a32da08cc2cb0dae0a5a037c75500de0222088cceb160a0e7c6614009836e0022034c8a100d1035e08880d680ff2e6c03f41058342007a07bc0f7020a046417a8b52823309441278b60821f09b44fe406f80de139c128825517ed01be273806f17d103e675580f880fb01f45f1410584a6093412a8b88819709dc04480cb097503e65eb81cb04ee022207bccf1196609745be40ad811e08ba052c47101ed016e02d841902b9016e22084430cc60da2029cda11b4e101c6cd404b8002014c05281c3020a070c07c810d00b6014c10081cf039a02b40e1800b0096083c30740ad83862e6c109810f1f86005400e80990159043e10680ed839e036a056c0230cde046202dc10f106e00040e1810f0a92014c7978fc3015a03b402d8115839e0832056c10f009e162a029c10f00a60d3c41b800b022a02b41e6411581320452056c68b0d9a3f0a053c2250281014e5cd80a70d16159c2b480ad0c6a014a08cc2850559029e08780a701260456000866f0229029e08780a70cde05e400081159736070c02e8057041a0ab40e78284814f04340878001079a15a45cd810b0cd6070c7bf820d1fa21e3c0fd822d014e229a087c1e1000104360318000820f070c000410583f6083207cc1fd041903b618882ac814b13cc052403b830a068c0e7803a80d301a41e3869e814f01a442f8e850c1a03e416240a58682104c0768192807f0294053803e81ff27fc16d88fa81e33f3c50d40ef80aa0832076c2e71a49039653082f11231034e16b890a819b023c11940cb8196095c11f8b6a81972e2411e8c88818f233c14e88ae8187001416c40c1910a0a4c47240bb874e0c74044406b80d602ec1cf83a119e502ee585839d160d02d605d80b5073a))) (q (ReplayFast.packedGroup 6 0x62c00380b5021a0674007801900963a7c3a486a902de007c4c2404b80023dc414d8689029e3a9c7e780c101b20bac0068133056a07d200cc8971d3e1d4437e804b001a03042608018809722a417582450033018444c400f8316001c05a899311460a6c4f58687021a06740008f71029e0304006813313de38741758ce51d36036415a400783160d240078001000e02d402e810d02ce0c9c6fa80c300cd003e00780078692000402e8edf000e0c1c096800100ba05e40b28b8500320014060401981720d246f88007060e04b405a800100ba043400c80bd0282051c19485150a51006605c80590142343c0028b5d091a105a00ac49b0191003e04a80b2800f1a343cb80b5001a0064000805d1ee2015c17f8113000e003c00a804b0c2e05e403d84df09de05f203dc00100ba015c0898377012e01ea003c00100ba003405d8007018a180406640c5821a001c4108019019e37c405a86490e850066000805d001a02ec05a810d0032032c0638559019e001c00680b5000a2d7406240cd800a2d7416c8b7c81970c9c19485150355031e05a87e70002015c02e812f001a02ec063800716b9031e10a8b84817705e40b240b580760a02057c03b020e0832056c08f01b5029e07e80aa80cf019c04d8f8903a62fac04d8cc319da029c677802f199a0d8c02a40a7813602545828cc3013a019c2b7854d1c4d026e0868ced19c20274033809b03c90276033809d014b0434790409d80ce330c04e8b0504c204441c58cd70a9a1ef405b409d99862fac5cd80950002024c02b8085020633b470a8139034e1c4c166409b9c2a3c8466140278e1e009a048c7e5010f0f141db8a6514d2232404f8a6a80bf054c0f3805e8107112c3a6407f9e4213741a24011905a004203bc63d02bd018e08a820e805336ac3128dac802f02dc0754015821a18dc323863f0c92005c06585bb002a076401487e7001a0344719806301822d740d88bae80c7018c31b8647002e18fc2dd801503b200a410240638c6e191c31f8649002e032c2dd801503b238cc03b80eb05f2024426680868053166c0934015802e16ec00686490c6e191c065859b0c7e376c7de823104661a6c06f84fb05f20afc00a801d00520cac3f380c116ba23540d440178b36005c03185c9055a2efa031c59b002e08c415f81870b8205f200bc01700c609ec13981d2802f005c2cd81d50105005e31f86491c66166c0578637030e09b41378271056a03ac17c807f025204ac0488017037609aa048c6490c7e166c11a854b00460df411584df01ad021e034826a81072e6c08540638c7e18dc0af400d821a04840ba809b013a020c0ba800100c6022c5cd80db034e379c1bc808f1272015c086808701f60d1c0488133027200ec5548e9d09be070c790800d014a04fc07f8735042e078c2c180d4814b051424f801100160c5c0b4409d81160d22031ce650375007e0758905003d018600288a501d60864482888a808b00ec10840379f160f32017c583006d007e002815c802701146d740118002004400f810701d6084400f800513aa068401d80130fdd00ae0d082131fbe02d2009c9a10526227a008cb9b0022004c015815080270b5400982d5023e02dc0868057020e025406984a51d4a002a015c1a505aa047c009819f005e043403080d3016e031c49180950a6a0f14671401382ea022c09980a680232e6c01580110342004c0ba808b02660bdc02e8107027a07743008107021a02b411288031e3e3cbc3ce820501c6082c7b98195062e018c0f781c7115d018e14d829313f1004e00881a3034a00ac5cd805d020e0184009803b00d9004e3ce802d00c60c0c74481cd0026024c338406381a22e1448881f30495018608681e10616176c09281731042145a009ce89039a15ec05580fd040900460158b9b002608340e6803b042615f4335807f0022038418181550376244417d8d148023045406d805d00ae0834109866b0cde01840bc8df1034e004425481e106e501861098fc303c212aa009c20d011605d45cd811501b60274109805700ba052c08682250afa3eb408d803b03b606b46f888210a0e0fa40628c7b12e6091c36080131bd20e9457d8c970742322a015cb9b018e00ac0ba8061011604cc71d8225004e07740a183b508ca27340a8819901760292015c0630055029609888ca80c7068415680c700ce0684156819901ba0344063812516fa2fac14f825f0b3633c2015cb9b00c6084c33781150afa0294063805d03763eb42598fcf01e2232c48f8a73005629b2052c0d101da029405dc5c701da0ab40bc80c702a2066406e80bb019a023c1a0879d01b505461098157041903b60bc81a10426045405ac66f00ae017414240a582f2054405682ad00c6034406380a50076181473f820d033202d405b8647017603764578089004227e205ac1ff18be025417e40a580c605e40a880ad055a0344063879d01da08441068203040a066c75280b503321f4c24780bb014a2874457808901ba27e2076c06303a2055c0768015064e06540fc80190e9a1d920cac59f0ecd04c651b802114e502ee09880bb05522ed205dc2490329029605d8089140e23ec50489ff115a1a0c05f80a4838f08ec1298b7516da0d4c5b740d780461e642e480d706f906a64db89b9155a26ea0b7c16f0ee905f6085821080c32e6c71d805d0266) (q (ReplayFast.packedGroup 6 0x1bb415c813b005d0046003800d1c762e6c00783030016001405e801902f226b445b8a0304c63a9400881ff010a0de42a28b5e8033001c00bc0690009003e0028e89039a0834034800d02f222dc338804d0205002e002800d1c761f92004c2d505ae05645224005801a00240868d410016227441080050832028a002c00d183600346a0810d113a3c8426f8515000a2e8c0068da51b36369c377816b08960dda005c00d0116000c60d4009863e005c007800901160034001816c80130214004808b0382043401c800d007607fc008802b01de2fdc00580d2802f0c7c0068017015e0ce200bc00d063e005c1b7800d001600047b8810d04da00d40da8066802f074c086805480270074073821a800b004c6a08207002e0584057898d084a100c20f8d13000a369c00c801b026a00cc60d8d9b05c6064200dcc1f003e006c12d818c803f36c46d489f51b3900661728028802f0584300816100dd004e00b81071a8237ac0338da70eaa180400940179a82005c6f58da6802f35041038017003200fc02180af0b4e368c62a8c9b1836369416484ff0a3a077c6cd83150b1e169c6d080530c460e3411086c71b021dac01887230ea62cd47a785410105006605780a903be1a4c05140178b4e18043aa80670027063c60d40118116000a006c00d012a004405782b6802300440098600802b22b42c888868023003404a8007040a001c000805d015e011401e8066801b001c04a8011021a000402e800d0076061402b81cf059e00b441080150799004601d8048801b02640068001000e098c0c2801300ae01740e7802d034e004404c810d006e2082008c4310021004e0118107002e004c00c801f00020254003806b004e27f2011c01f012a074c0258040802f005c0098019003e000402b805d012a0264003804f020e0144102802300f2237a011c305005a008c4fe809c80a3025400c8007002e004c2e3849b059d013e04a8019000e0c1402780170026171c000805d03a60ab40df849b060606e409b80e90569013e04a80b7000d004e009804b8032007c024c09502cd01060ad800680270004009806c803300040578f71006a05fc00bc001002e16ec2da8018802f005c2e085b9000200660928006802f000404a8799008202bc28886470c7a3dc407a80170031010604a8007000201740868ea9016e19240d9403f82f606045ed4019803201d201ec66f024627f201ac0450c0a15f405340339b4e306c12d8d12805f0b7c01e40098012000200ac1770029008e01180b080572e6c08c401b8a1a14246d940038006021400340038002000c1448f710072015c016808d038a024c04a802b034a006c108857b0ce227f401780ab01fa080a017c28913fa0624181401b83fa07e40f1830903e5003e039829480070004001807300ce070c10740098126061c0564003812a000c0008009001e00ec0098a5f198d004e0e1820c801f004c01f8d9706fe3572004c095021a3e1c00980691c1a199401f8213038633d2001c0030012025400580010012001c1a784ed00ae00d407980930072021408181a705dd002600080030012006c0178093012a015c08681ad000a161c0f2837f0702211c0818163011e003c0e181bd189609e428e81f0801f24644618081198a2df40ff800f017e039403e402f80ce025408681c3041a001c02381fd03f2346200dc009012a043400d8cd51b0a00ec0de834880370024049800100ae0434001801b0306070c65f858703ca0b344618919020602fc0b18b7c8037000402b810d035a07142c381e5037a129469d8c5301f2359a004c095021a000c00080390ab6002400d8081072a0e640e18d3703ca0834023804119ed006e02b810d19aa34c40e1802f094a06da004c55b012602540008057021a000c1c180050b0626fc0408389108e230c48c81030386069c0b1808f188e34fc5c78c8d0a3a00cc05e80508007000400180090036043402b809501263c246ff84e5070600142c189bf0206058c04782371415006e00480030002006c04a81ad0136070c0cb83831ad231542c180490679006e02b834f1bfe139401c832700fe00d407b8103000d00260048003021a3e1c6bb810d1f0e025400d83551b49006e01c810d064e3e1c04a8da5021a01a41d587e5004a207c02d88c114aa295c04f8a4e8007000c0868f871b1d000e001800986c237fc26e8fac8007000401c8009030a0254038808d03f2043409c80db00363c2419381af02e236042c080030212282c012881f010d0026003800103b6043404a8093010a3c246ff84e5027202b40338c6f035a070c0f684470d821b0c004875f18a23ab4626404785aa047c069403d82020aea00fc5150149006e00d804b003e344c488818a803f006c08383b5029a06ea00dc01b0c0214547c480470036180421189e90376344a00dc04b008e007c212801b06ca348468e83991a25006e0258047003e1094214865504ee107c01e8b9b00b2006c027804d03ae0b840a48971130625e44b383311a12341c3118d0480b3011c00f842904ee1094025803d00ca01640258b9b012604e404a811713b607cc3f389f0803f00f408683290a2a007a02ccd1d1a420e8c58a404b821a2272023c10d1041007e13b860103d5006631a8076801f181400781050ade003e0338b9b0c8219142b38569008e043c02f4007800a) (ReplayFast.packedGroup 3 0x21a001c002800d000222dc0dd4001800e0214002800d1c762e6c001806902f2000406d81a7004a207c00980908007081c0058007002a00ec10480150076002c0038009020e00140068e3b00c604740238003032500260038017002a002c003803b039e2e6c007800d1c7605e40008003015a009c7fb88c31416291400482671465002e0038011020e002a00ac007001a08443328e0d002d0046006820d002e07e445b400b800e0b540058949004e27dc008819902a10046456800d00420224012801680170b54003800b1736003c0068e3b002222f446188910d0e009c18b88b5002a087c37b86f30dce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23695 : (runProg 6 (evenMask 217) (s23695,get4 s23695 0) p23695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h72 h76 h82 h87 h88 h90 h96 h102 h103 h108 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s23695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4303 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5529 u90 90) u120 120),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2135,(R Z7249 u82 82),Z2135,Z2135⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u38 Z267 38),(R Z4728 u120 120),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1389 u95 95),(R Z5861 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u38 Z2363 38),(R (R Z7573 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z621 15),(R Z5111 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6974,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z7696,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5311 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1926 38),(R Z7115 u116 116),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2871,(R (R Z7798 u44 44) u108 108),Z2871,Z2871⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4414 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1259,(R (R Z5574 u90 90) u120 120),Z1259,Z1259⟩,⟨Z2172,(R Z7276 u82 82),Z2172,Z2172⟩,Z3187⟩,⟨⟨(R u1 Z415 1),(R Z4946 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,Z6312,Z1410,Z1410⟩,⟨(R Z2395 u102 102),(R Z7620 u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3417⟩,⟨⟨Z690,(R Z5175 u120 120),Z690,Z690⟩,⟨(R u38 Z1723 38),(R Z6998 u116 116),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2632 113),(R (R Z7725 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3686⟩,⟨⟨(R u87 Z948 87),Z5345,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u38 Z1943 38),Z7151,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2956 113),(R (R Z7823 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4068 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4560 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1293,(R Z5651 u120 120),Z1293,Z1293⟩,⟨(R Z2236 u108 108),Z7341,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3217⟩,⟨⟨Z475,(R (R Z5013 u76 76) u103 103),Z475,Z475⟩,⟨Z1479,Z6588,Z1479,Z1479⟩,⟨(R Z2477 u44 44),Z7645,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3488⟩,⟨⟨Z718,Z5206,Z718,Z718⟩,⟨Z1791,(R (R (R Z7028 u44 44) u108 108) u116 116),Z1791,Z1791⟩,⟨Z2700,(R (R Z7749 u44 44) u108 108),Z2700,Z2700⟩,Z3741⟩,⟨⟨(R u24 Z988 24),Z5380,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2038,(R Z7177 u82 82),Z2038,Z2038⟩,⟨Z3008,(R (R (R Z7843 u44 44) u108 108) u116 116),Z3008,Z3008⟩,Z4164⟩⟩,⟨⟨⟨(R u68 Z183 68),(R Z4663 u120 120),(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1310,(R Z5787 u120 120),Z1310,Z1310⟩,⟨Z2345,Z7432,Z2345,Z2345⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z519 15),Z5072,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1507,(R Z6902 u82 82),Z1507,Z1507⟩,⟨(R u113 Z2527 113),(R (R Z7668 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3564⟩,⟨⟨(R u79 Z747 79),(R Z5269 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u68 Z1848 68),(R Z7052 u82 82),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u38 Z2767 38),Z7769,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3800⟩,⟨⟨(R u24 Z1079 24),Z5406,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2107,(R Z7226 u82 82),Z2107,Z2107⟩,(R u127 Z3051 127),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4312,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5546 u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2143,(R (R Z7254 u82 82) u116 116),Z2143,Z2143⟩,(R u63 Z3127 63)⟩,⟨⟨(R u72 Z285 72),(R (R Z4918 u76 76) u120 120),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1394,(R Z5872 u120 120),Z1394,Z1394⟩,⟨Z2367,Z7587,Z2367,Z2367⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u79 Z646 79),(R Z5124 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z6979 u116 116),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2548 49),Z7704,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3641⟩,⟨⟨Z875,(R Z5330 u90 90),Z875,Z875⟩,⟨(R u38 Z1930 38),Z7127,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2880,Z7807,Z2880,Z2880⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4432,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1274,(R Z5582 u90 90),Z1274,Z1274⟩,⟨Z2182,(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),Z2182,Z2182⟩,Z3197⟩,⟨⟨(R u65 Z440 65),(R Z4951 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1429,Z6464,Z1429,Z1429⟩,⟨(R Z2399 u102 102),(R Z7631 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3434⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨(R Z1761 u102 102),Z7007,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),(R Z7730 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3708⟩,⟨⟨(R u87 Z961 87),Z5350,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u38 Z1950 38),Z7157,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2977,(R Z7827 u116 116),Z2977,Z2977⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4580 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1297,Z5691,Z1297,Z1297⟩,⟨Z2241,(R (R Z7357 u44 44) u108 108),Z2241,Z2241⟩,Z3222⟩,⟨⟨Z492,(R (R (R Z5033 u76 76) u103 103) u120 120),Z492,Z492⟩,⟨Z1493,Z6624,Z1493,Z1493⟩,⟨(R Z2502 u108 108),Z7650,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3496⟩,⟨⟨Z722,(R Z5225 u90 90),Z722,Z722⟩,⟨(R Z1814 u103 103),Z7032,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2727 113),Z7755,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3760⟩,⟨⟨(R Z1046 u23 23),(R Z5393 u103 103),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2047,(R Z7191 u82 82),Z2047,Z2047⟩,⟨(R Z3015 u90 90),(R (R (R Z7847 u44 44) u108 108) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4180 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4680,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1363 u31 31),(R (R Z5835 u103 103) u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u38 Z2350 38),(R (R Z7448 u44 44) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z555 79),Z5078,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1512 32),(R Z6909 u82 82),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2531 113),(R (R Z7673 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3578⟩,⟨⟨(R u15 Z759 15),Z5276,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,Z7095,Z1871,Z1871⟩,⟨Z2797,(R (R Z7777 u44 44) u108 108),Z2797,Z2797⟩,Z3830⟩,⟨⟨(R u24 Z1087 24),Z5411,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2112,(R Z7231 u82 82),Z2112,Z2112⟩,(R u127 Z3063 127),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4392 u90 90) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R (R Z5561 u90 90) u103 103),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95)⟩,⟨Z2154,(R Z7265 u82 82),Z2154,Z2154⟩,(R u63 Z3139 63)⟩,⟨⟨(R u15 Z318 15),(R Z4927 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u32 Z1399 32),(R Z6196 u82 82),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2378,Z7595,Z2378,Z2378⟩,Z3317⟩,⟨⟨(R u79 Z657 79),Z5136,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6984,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),Z7711,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3660⟩,⟨⟨Z886,(R Z5335 u90 90),Z886,Z886⟩,⟨(R u38 Z1934 38),(R (R Z7132 u44 44) u108 108),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2930 49),(R (R Z7811 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4460 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1283 u90 90),(R Z5595 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2186 u108 108),(R (R Z7290 u82 82) u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3201⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z6516 u44 44) u108 108),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7636,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3451⟩,⟨⟨Z705,Z5196,Z705,Z705⟩,⟨Z1770,Z7014,Z1770,Z1770⟩,⟨Z2659,Z7741,Z2659,Z2659⟩,Z3721⟩,⟨⟨Z972,Z5361,Z972,Z972⟩,⟨Z2001,(R (R (R Z7164 u44 44) u108 108) u116 116),Z2001,Z2001⟩,⟨Z2989,(R Z7831 u116 116),Z2989,Z2989⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4636 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1301,(R Z5764 u103 103),Z1301,Z1301⟩,⟨Z2318,Z7370,Z2318,Z2318⟩,Z3226⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5044 u76 76) u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1497 u95 95),(R (R Z6676 u44 44) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2510 49),Z7658,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3517⟩,⟨⟨(R u15 Z728 15),(R (R Z5232 u90 90) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1819,(R Z7041 u82 82),Z1819,Z1819⟩,⟨(R u113 Z2738 113),(R (R (R Z7760 u44 44) u108 108) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3764⟩,⟨⟨(R u87 Z1053 87),Z5397,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2084,(R (R Z7199 u82 82) u116 116),Z2084,Z2084⟩,(R u63 Z3019 63),Z4191⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4696,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1370,(R Z5847 u120 120),Z1370,Z1370⟩,⟨Z2355,Z7472,Z2355,Z2355⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z586 u4 4),Z5084,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u32 Z1516 32),(R Z6916 u82 82),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2535 113),(R (R Z7681 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613⟩,⟨⟨(R u15 Z765 15),(R Z5290 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1880 38),Z7100,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7785,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3849⟩,⟨⟨(R u24 Z1091 24),(R Z5415 u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2121,(R Z7237 u82 82),Z2121,Z2121⟩,(R Z3095 u44 44),Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4408 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5565 u90 90) u103 103),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2167,(R Z7271 u82 82),Z2167,Z2167⟩,(R u127 Z3162 127)⟩,⟨⟨(R u72 (R u68 Z397 68) 72),(R Z4939 u76 76),(R u72 (R u68 Z397 68) 72),(R u72 (R u68 Z397 68) 72)⟩,⟨(R u32 Z1405 32),Z6256,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2386,(R (R Z7607 u44 44) u108 108),Z2386,Z2386⟩,Z3325⟩,⟨⟨Z669,(R Z5154 u120 120),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6993,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z7716,Z2594,Z2594⟩,Z3672⟩,⟨⟨Z917,(R Z5339 u90 90),Z917,Z917⟩,⟨(R u38 Z1938 38),(R (R Z7140 u44 44) u108 108),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2946 113),Z7817,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4488,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1289,(R Z5635 u120 120),Z1289,Z1289⟩,⟨(R Z2211 u44 44),Z7330,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3211⟩,⟨⟨Z459,(R Z4989 u76 76),Z459,Z459⟩,⟨(R Z1468 u31 31),(R (R Z6552 u44 44) u108 108),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7641,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3456⟩,⟨⟨Z714,Z5202,Z714,Z714⟩,⟨Z1774,(R Z7019 u116 116),Z1774,Z1774⟩,⟨Z2667,(R Z7745 u116 116),Z2667,Z2667⟩,Z3735⟩,⟨⟨Z979,Z5376,Z979,Z979⟩,⟨(R u38 Z2032 38),(R Z7170 u116 116),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2997,(R (R Z7835 u44 44) u108 108),Z2997,Z2997⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z4652,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨Z1305,(R Z5771 u120 120),Z1305,Z1305⟩,⟨Z2328,(R (R (R Z7389 u44 44) u108 108) u116 116),Z2328,Z2328⟩,(R u63 Z3233 63)⟩,⟨⟨Z512,(R (R Z5055 u76 76) u120 120),Z512,Z512⟩,⟨(R u32 Z1502 32),Z6891,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2518 49),Z7663,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3553⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5245,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1840 u4 4) u44 44),(R Z7046 u82 82),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2745 113),Z7764,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩,⟨⟨Z1074,Z5402,Z1074,Z1074⟩,⟨Z2090,(R Z7217 u82 82),Z2090,Z2090⟩,(R u63 Z3037 63),Z4236⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4712 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,(R Z5851 u120 120),Z1381,Z1381⟩,⟨(R u38 Z2359 38),(R Z7486 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z5103 u90 90),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1535,Z6944,Z1535,Z1535⟩,⟨(R u113 Z2540 113),Z7690,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3617⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z5301,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R (R Z1919 u102 102) u103 103),Z7107,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u63 Z2814 63),(R (R Z7790 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3861⟩,⟨⟨Z1110,(R Z5514 u90 90),Z1110,Z1110⟩,⟨Z2130,(R (R (R Z7243 u44 44) u82 82) u108 108),Z2130,Z2130⟩,Z3110,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4304 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5530 u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2136,(R Z7250 u82 82),Z2136,Z2136⟩,(R (R Z3122 u108 108) u116 116)⟩,⟨⟨(R u72 Z275 72),Z4732,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1390 u95 95),(R Z5863 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2364,(R Z7575 u116 116),Z2364,Z2364⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5112 u90 90) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6975,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R (R Z7700 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5312,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1927 38),Z7116,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u24 Z2872 24),(R Z7800 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4415 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1260,(R Z5577 u90 90),Z1260,Z1260⟩,⟨Z2179,(R Z7277 u82 82),Z2179,Z2179⟩,Z3194⟩,⟨⟨(R u1 Z426 1),(R Z4948 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1411 32),Z6320,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2396 u102 102),(R (R Z7623 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3420⟩,⟨⟨Z691,Z5176,Z691,Z691⟩,⟨Z1736,Z6999,Z1736,Z1736⟩,⟨(R u113 Z2633 113),(R (R Z7726 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3697⟩,⟨⟨(R u87 Z949 87),Z5346,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u38 Z1944 38),(R (R Z7153 u44 44) u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2958 113),(R (R (R Z7824 u44 44) u108 108) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1294,(R Z5664 u103 103),Z1294,Z1294⟩,⟨(R Z2237 u108 108),(R Z7350 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3218⟩,⟨⟨Z478,(R (R Z5018 u76 76) u120 120),Z478,Z478⟩,⟨Z1481,Z6608,Z1481,Z1481⟩,⟨Z2478,(R (R Z7647 u44 44) u108 108),Z2478,Z2478⟩,Z3489⟩,⟨⟨Z719,Z5207,Z719,Z719⟩,⟨Z1799,(R (R Z7029 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u49 Z2706 49),(R Z7751 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3756⟩,⟨⟨(R u68 Z1004 68),Z5381,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z2041 38),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3012,(R (R Z7844 u44 44) u108 108),Z3012,Z3012⟩,Z4168⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),(R Z4664 u120 120),(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨Z1311,(R (R Z5820 u103 103) u120 120),Z1311,Z1311⟩,⟨Z2347,(R (R Z7439 u44 44) u108 108),Z2347,Z2347⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z531 15),(R Z5074 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1508,(R Z6905 u82 82),Z1508,Z1508⟩,⟨(R u113 Z2528 113),(R Z7670 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3566⟩,⟨⟨(R u79 Z750 79),Z5273,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1851 68),Z7058,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u38 Z2769 38),Z7770,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3823⟩,⟨⟨(R u24 Z1080 24),Z5407,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2108,(R Z7227 u82 82),Z2108,Z2108⟩,(R u127 Z3056 127),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4372 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1168 87),(R (R Z5548 u90 90) u120 120),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2144,(R Z7255 u82 82),Z2144,Z2144⟩,(R u63 Z3128 63)⟩,⟨⟨(R u72 Z287 72),(R Z4921 u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u32 Z1395 32),(R Z6036 u82 82),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u38 Z2368 38),Z7588,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z647 79),Z5128,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6980,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2549 49),(R (R Z7707 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3642⟩,⟨⟨Z881,(R (R Z5332 u90 90) u103 103),Z881,Z881⟩,⟨(R u38 Z1931 38),Z7128,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2912,(R (R Z7808 u44 44) u108 108),Z2912,Z2912⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4440 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1277,(R (R Z5584 u90 90) u120 120),Z1277,Z1277⟩,⟨(R Z2183 u108 108),(R (R (R Z7285 u44 44) u82 82) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3198⟩,⟨⟨(R u65 Z441 65),(R (R Z4966 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z6476 u44 44) u108 108),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2400 u102 102),Z7632,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3436⟩,⟨⟨Z696,(R Z5187 u120 120),Z696,Z696⟩,⟨Z1762,Z7009,Z1762,Z1762⟩,⟨Z2652,Z7732,Z2652,Z2652⟩,Z3716⟩,⟨⟨Z967,Z5351,Z967,Z967⟩,⟨Z1978,(R (R Z7158 u44 44) u108 108),Z1978,Z1978⟩,⟨Z2978,Z7828,Z2978,Z2978⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4624 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1298,Z5692,Z1298,Z1298⟩,⟨Z2295,Z7360,Z2295,Z2295⟩,Z3223⟩,⟨⟨Z503,(R Z5038 u76 76),Z503,Z503⟩,⟨(R Z1494 u95 95),(R (R Z6636 u44 44) u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2503 u108 108),Z7653,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3498⟩,⟨⟨Z723,(R Z5228 u90 90),Z723,Z723⟩,⟨Z1815,Z7033,Z1815,Z1815⟩,⟨(R u113 Z2731 113),Z7757,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3761⟩,⟨⟨Z1048,(R (R Z5394 u103 103) u120 120),Z1048,Z1048⟩,⟨(R u72 Z2074 72),(R Z7192 u82 82),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z3016 u90 90),(R (R Z7848 u44 44) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4684 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1364 u31 31),(R (R Z5836 u103 103) u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2351,(R (R Z7456 u44 44) u108 108),Z2351,Z2351⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z556 79),(R Z5080 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1513 32),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2532 113),(R (R Z7678 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3579⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5285 u103 103),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1873 38),Z7096,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7779 u116 116),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3842⟩,⟨⟨(R u24 Z1088 24),(R Z5412 u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2113,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2113,Z2113⟩,Z3071,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4396 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R (R Z5562 u90 90) u103 103),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95)⟩,⟨Z2155,(R (R (R Z7267 u44 44) u82 82) u108 108),Z2155,Z2155⟩,(R u63 Z3140 63)⟩,⟨⟨(R u72 (R u68 Z390 68) 72),(R (R Z4934 u76 76) u120 120),(R u72 (R u68 Z390 68) 72),(R u72 (R u68 Z390 68) 72)⟩,⟨(R u32 Z1400 32),(R Z6204 u82 82),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2380,Z7596,Z2380,Z2380⟩,Z3318⟩,⟨⟨(R u79 Z658 79),Z5137,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6985,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3661⟩,⟨⟨Z887,(R Z5336 u90 90),Z887,Z887⟩,⟨(R u38 Z1935 38),(R Z7134 u116 116),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2932 49),Z7813,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1285 u90 90),(R Z5614 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2187,(R (R Z7291 u82 82) u116 116),Z2187,Z2187⟩,Z3203⟩,⟨⟨(R u65 Z450 65),(R (R Z4977 u76 76) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6536,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7638 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3452⟩,⟨⟨Z706,Z5198,Z706,Z706⟩,⟨Z1771,Z7015,Z1771,Z1771⟩,⟨Z2661,Z7742,Z2661,Z2661⟩,Z3722⟩,⟨⟨Z974,Z5362,Z974,Z974⟩,⟨Z2002,(R (R Z7165 u44 44) u108 108),Z2002,Z2002⟩,⟨Z2990,Z7832,Z2990,Z2990⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4640 u103 103) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1302,(R (R Z5765 u103 103) u120 120),Z1302,Z1302⟩,⟨Z2319,Z7375,Z2319,Z2319⟩,Z3227⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5051 u76 76) u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1499 u95 95),(R (R (R Z6680 u44 44) u108 108) u116 116),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2511 49),Z7659,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3519⟩,⟨⟨(R u15 Z731 15),(R Z5233 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1821,(R Z7042 u82 82),Z1821,Z1821⟩,⟨(R u113 Z2739 113),(R (R Z7761 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3765⟩,⟨⟨Z1057,Z5399,Z1057,Z1057⟩,⟨Z2086,(R Z7200 u82 82),Z2086,Z2086⟩,(R u63 Z3023 63),Z4192⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4700 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1371,Z5848,Z1371,Z1371⟩,⟨(R u38 Z2356 38),(R (R (R Z7480 u44 44) u108 108) u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R Z588 u44 44),(R Z5085 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1517,Z6919,Z1517,Z1517⟩,⟨(R u113 Z2536 113),Z7683,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5294,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1891,(R (R Z7102 u44 44) u108 108),Z1891,Z1891⟩,⟨(R Z2804 u102 102),(R (R Z7787 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3854⟩,⟨⟨(R u24 Z1092 24),(R Z5416 u120 120),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2122,(R Z7238 u82 82),Z2122,Z2122⟩,(R Z3096 u44 44),Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4410 u90 90) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R (R Z1205 u8 8) u23 23) 24),(R Z5568 u90 90),(R u24 (R (R Z1205 u8 8) u23 23) 24),(R u24 (R (R Z1205 u8 8) u23 23) 24)⟩,⟨Z2168,(R (R (R Z7273 u44 44) u82 82) u108 108),Z2168,Z2168⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R u72 (R Z403 u71 71) 72) u88 88),(R Z4942 u76 76),(R (R u72 (R Z403 u71 71) 72) u88 88),(R (R u72 (R Z403 u71 71) 72) u88 88)⟩,⟨(R u32 Z1406 32),Z6264,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2387,(R (R Z7613 u44 44) u108 108),Z2387,Z2387⟩,Z3326⟩,⟨⟨Z671,(R Z5168 u103 103),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6994,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z7717,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3675⟩,⟨⟨(R Z938 u23 23),Z5340,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u38 Z1940 38),Z7143,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2947 113),(R (R Z7818 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4500,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1290,(R Z5640 u120 120),Z1290,Z1290⟩,⟨(R Z2212 u44 44),Z7332,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3212⟩,⟨⟨Z470,(R Z4990 u76 76),Z470,Z470⟩,⟨(R Z1470 u31 31),Z6564,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2454,Z7642,Z2454,Z2454⟩,Z3458⟩,⟨⟨Z715,Z5203,Z715,Z715⟩,⟨Z1775,Z7020,Z1775,Z1775⟩,⟨Z2669,Z7746,Z2669,Z2669⟩,Z3737⟩,⟨⟨(R u24 Z981 24),Z5377,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z2033 38),(R Z7171 u116 116),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3002,(R (R Z7836 u44 44) u108 108),Z3002,Z3002⟩,Z4140⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4656,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1306,(R Z5776 u120 120),Z1306,Z1306⟩,⟨Z2342,(R (R Z7390 u44 44) u108 108),Z2342,Z2342⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z513 15),Z5057,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1503 32),Z6893,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2524 49),(R Z7664 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3555⟩,⟨⟨(R u79 Z742 79),Z5248,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R (R Z7048 u44 44) u82 82) u108 108),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2753,Z7765,Z2753,Z2753⟩,Z3774⟩,⟨⟨Z1076,Z5403,Z1076,Z1076⟩,⟨Z2093,(R Z7220 u82 82),Z2093,Z2093⟩,(R u127 Z3045 127),Z4240⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4716,(R Z244 u71 71),(R Z244 u71 71)⟩,⟨Z1382,Z5853,Z1382,Z1382⟩,⟨Z2360,Z7488,Z2360,Z2360⟩,(R u63 Z3267 63)⟩,⟨⟨Z618,(R Z5105 u90 90),Z618,Z618⟩,⟨Z1536,Z6962,Z1536,Z1536⟩,⟨Z2541,(R (R Z7692 u44 44) u108 108),Z2541,Z2541⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5304 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1920 u102 102) u103 103),Z7111,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z7794 u116 116),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3862⟩,⟨⟨Z1111,(R (R Z5518 u90 90) u120 120),Z1111,Z1111⟩,⟨Z2131,(R (R Z7245 u82 82) u116 116),Z2131,Z2131⟩,(R (R Z3118 u108 108) u116 116),Z4300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4306,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5531 u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2141,(R (R (R Z7252 u44 44) u82 82) u108 108),Z2141,Z2141⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u72 Z276 72),(R Z4905 u76 76),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1392 u95 95),(R Z5869 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u38 Z2365 38),Z7576,(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z634 15),(R Z5113 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1550 u96 96),(R (R Z6977 u44 44) u108 108),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2546 49),Z7701,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5327 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1928 38),(R (R Z7123 u44 44) u108 108),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u24 Z2875 24),Z7801,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4416 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1261,(R Z5579 u90 90),Z1261,Z1261⟩,⟨Z2180,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2180,Z2180⟩,Z3195⟩,⟨⟨(R u65 Z434 65),(R (R Z4949 u76 76) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1412 32),Z6420,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2397,(R (R (R Z7624 u44 44) u108 108) u116 116),Z2397,Z2397⟩,Z3432⟩,⟨⟨Z693,Z5177,Z693,Z693⟩,⟨(R Z1759 u102 102),Z7000,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2634 113),(R Z7727 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3703⟩,⟨⟨(R u87 Z950 87),Z5348,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u38 Z1946 38),(R Z7155 u116 116),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2961,(R (R Z7825 u44 44) u108 108),Z2961,Z2961⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨Z88,Z4576,Z88,Z88⟩,⟨Z1295,(R Z5669 u120 120),Z1295,Z1295⟩,⟨(R Z2238 u108 108),Z7354,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3220⟩,⟨⟨Z483,(R Z5019 u76 76),Z483,Z483⟩,⟨Z1482,(R (R Z6612 u44 44) u108 108),Z1482,Z1482⟩,⟨(R Z2479 u44 44),Z7648,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3493⟩,⟨⟨Z720,(R Z5222 u90 90),Z720,Z720⟩,⟨(R Z1812 u103 103),(R (R Z7030 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2707 49),Z7752,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3758⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5390 u103 103),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z2042 38),(R (R Z7185 u82 82) u116 116),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z3013 u90 90),(R (R Z7845 u44 44) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4172⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u76 76),Z4668,(R (R u68 Z191 68) u76 76),(R (R u68 Z191 68) u76 76)⟩,⟨Z1314,(R (R Z5825 u103 103) u120 120),Z1314,Z1314⟩,⟨Z2348,Z7442,Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z550 79),Z5075,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R Z6906 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z7671,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3572⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u95 95),(R Z5274 u120 120),(R (R u79 (R Z757 u71 71) 79) u95 95),(R (R u79 (R Z757 u71 71) 79) u95 95)⟩,⟨(R u68 Z1857 68),(R (R Z7063 u44 44) u108 108),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u38 Z2773 38),(R (R Z7771 u44 44) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3828⟩,⟨⟨Z1082,(R Z5409 u120 120),Z1082,Z1082⟩,⟨Z2109,(R Z7228 u82 82),Z2109,Z2109⟩,(R u127 Z3057 127),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4376 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R Z5549 u90 90),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95)⟩,⟨Z2145,(R Z7256 u82 82),Z2145,Z2145⟩,(R u63 Z3137 63)⟩,⟨⟨(R Z298 u102 102),(R (R Z4923 u76 76) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1397,(R (R Z6084 u44 44) u108 108),Z1397,Z1397⟩,⟨Z2375,Z7590,Z2375,Z2375⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z648 79),Z5131,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1659,Z6981,Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z7708,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3654⟩,⟨⟨Z882,(R Z5333 u90 90),Z882,Z882⟩,⟨(R u38 Z1932 38),Z7129,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2920 49),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4444,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1280,(R (R Z5585 u90 90) u120 120),Z1280,Z1280⟩,⟨(R Z2184 u108 108),(R (R (R Z7286 u44 44) u82 82) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3199⟩,⟨⟨(R u65 Z446 65),(R (R Z4969 u76 76) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6496,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7633,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3437⟩,⟨⟨Z697,(R Z5194 u90 90),Z697,Z697⟩,⟨(R Z1763 u102 102),(R (R Z7011 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2653,(R (R Z7736 u44 44) u108 108),Z2653,Z2653⟩,Z3718⟩,⟨⟨Z970,Z5353,Z970,Z970⟩,⟨Z1983,Z7159,Z1983,Z1983⟩,⟨Z2981,Z7829,Z2981,Z2981⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4628 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1299,(R Z5761 u103 103),Z1299,Z1299⟩,⟨Z2300,Z7362,Z2300,Z2300⟩,Z3224⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5039 u76 76) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1495 u95 95),(R (R Z6656 u44 44) u108 108),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2504,(R (R Z7655 u44 44) u108 108),Z2504,Z2504⟩,Z3500⟩,⟨⟨(R u15 Z726 15),(R Z5229 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1817 u103 103),(R Z7034 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2732 113),Z7758,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3762⟩,⟨⟨(R u87 Z1051 87),(R Z5395 u103 103),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z7193 u82 82),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R Z3017 u90 90),Z7851,(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4688,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1366 u31 31),Z5839,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2352,Z7459,Z2352,Z2352⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z557 79),Z5081,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1514 32),(R Z6913 u82 82),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2533 113),(R (R (R Z7679 u44 44) u108 108) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3589⟩,⟨⟨(R u15 Z762 15),(R Z5288 u103 103),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1874 38),Z7097,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2801 u120 120),Z7780,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3847⟩,⟨⟨(R u24 Z1089 24),Z5413,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2115,(R (R Z7235 u82 82) u116 116),Z2115,Z2115⟩,Z3086,(R Z4282 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4400 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R (R Z5563 u90 90) u103 103) u120 120),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2156,(R Z7268 u82 82),Z2156,Z2156⟩,(R u127 Z3153 127)⟩,⟨⟨(R u72 (R u68 Z392 68) 72),(R Z4935 u76 76),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R u32 Z1401 32),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2381,(R (R Z7600 u44 44) u108 108),Z2381,Z2381⟩,Z3320⟩,⟨⟨(R u79 Z659 79),(R Z5149 u103 103),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6987 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z7714,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3666⟩,⟨⟨Z888,(R (R Z5337 u90 90) u120 120),Z888,Z888⟩,⟨(R u38 Z1936 38),Z7135,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2940 113),Z7814,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4468,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1286 u90 90),Z5615,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2188 u108 108),(R Z7292 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3208⟩,⟨⟨(R u65 Z452 65),(R Z4981 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,Z6540,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7639,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3454⟩,⟨⟨Z707,(R Z5200 u103 103),Z707,Z707⟩,⟨Z1772,(R (R Z7017 u44 44) u108 108),Z1772,Z1772⟩,⟨Z2664,(R (R Z7743 u44 44) u108 108),Z2664,Z2664⟩,Z3724⟩,⟨⟨(R u24 Z975 24),(R Z5374 u103 103),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2030,(R (R Z7166 u44 44) u108 108),Z2030,Z2030⟩,⟨Z2992,(R (R Z7833 u44 44) u108 108),Z2992,Z2992⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4644 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1303,(R Z5766 u103 103),Z1303,Z1303⟩,⟨Z2326,(R (R Z7378 u44 44) u108 108),Z2326,Z2326⟩,Z3228⟩,⟨⟨(R Z510 u90 90),(R Z5052 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1500,(R (R Z6684 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z7660,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3546⟩,⟨⟨(R u15 Z732 15),(R Z5234 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1824,(R Z7043 u82 82),Z1824,Z1824⟩,⟨(R u113 Z2743 113),(R (R Z7762 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3767⟩,⟨⟨(R u87 Z1063 87),(R Z5400 u120 120),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2087,(R Z7215 u82 82),Z2087,Z2087⟩,(R u63 Z3024 63),(R Z4200 u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4704,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1375,Z5849,Z1375,Z1375⟩,⟨(R u38 Z2357 38),(R (R Z7481 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3264⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5086,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1520,Z6922,Z1520,Z1520⟩,⟨(R u113 Z2537 113),(R Z7685 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3615⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z5295 u120 120),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1897,(R Z7104 u116 116),Z1897,Z1897⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R (R Z7788 u44 44) u108 108) u116 116),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3858⟩,⟨⟨Z1094,Z5417,Z1094,Z1094⟩,⟨Z2125,(R Z7240 u82 82),Z2125,Z2125⟩,(R Z3097 u44 44),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4412 u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R (R Z5569 u90 90) u120 120),Z1235,Z1235⟩,⟨Z2169,(R Z7274 u82 82),Z2169,Z2169⟩,(R u127 Z3166 127)⟩,⟨⟨Z406,(R (R Z4944 u76 76) u103 103),Z406,Z406⟩,⟨(R u32 Z1407 32),(R (R Z6276 u44 44) u108 108),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2390,Z7617,Z2390,Z2390⟩,Z3327⟩,⟨⟨Z688,(R (R Z5169 u103 103) u120 120),Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6996 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z7723 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3680⟩,⟨⟨(R Z939 u23 23),Z5342,(R Z939 u23 23),(R Z939 u23 23)⟩,⟨(R u38 Z1941 38),(R (R Z7147 u44 44) u108 108),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2952 113),(R Z7820 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4504 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1291,(R Z5647 u120 120),Z1291,Z1291⟩,⟨(R Z2214 u44 44),(R (R Z7338 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3214⟩,⟨⟨Z471,(R Z4992 u76 76),Z471,Z471⟩,⟨(R Z1471 u31 31),Z6572,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2475 u44 44),Z7643,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3465⟩,⟨⟨Z716,Z5204,Z716,Z716⟩,⟨Z1783,(R (R Z7022 u44 44) u108 108),Z1783,Z1783⟩,⟨Z2670,Z7747,Z2670,Z2670⟩,Z3738⟩,⟨⟨(R u24 Z983 24),Z5378,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2035,Z7172,Z2035,Z2035⟩,⟨Z3003,Z7838,Z3003,Z3003⟩,Z4152⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z4660,(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨Z1307,(R Z5783 u120 120),Z1307,Z1307⟩,⟨Z2343,(R (R Z7391 u44 44) u108 108),Z2343,Z2343⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z517 15),Z5063,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1504 32),(R (R Z6896 u44 44) u108 108),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2525 113),Z7665,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3559⟩,⟨⟨(R u79 Z743 79),(R Z5255 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z7050 u82 82) u116 116),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u38 Z2761 38),(R Z7766 u116 116),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3793⟩,⟨⟨(R u24 Z1077 24),Z5404,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2095,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2095,Z2095⟩,(R u127 Z3049 127),(R Z4242 u120 120)⟩⟩,⟨⟨⟨Z247,Z4720,Z247,Z247⟩,⟨Z1387,(R Z5857 u120 120),Z1387,Z1387⟩,⟨Z2361,Z7567,Z2361,Z2361⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u15 Z619 15),(R (R Z5107 u90 90) u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1546,Z6967,Z1546,Z1546⟩,⟨(R u49 Z2542 49),Z7693,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5307 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),(R (R Z7113 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7796,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3863⟩,⟨⟨Z1112,(R Z5519 u90 90),Z1112,Z1112⟩,⟨Z2133,(R Z7246 u82 82),Z2133,Z2133⟩,(R Z3119 u116 116),(R Z4301 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4308,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1126 u88 88),(R Z5544 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2142,(R Z7253 u82 82),Z2142,Z2142⟩,(R u63 Z3126 63)⟩,⟨⟨(R u72 Z284 72),(R Z4911 u76 76),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1393 u95 95),(R Z5870 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u38 Z2366 38),Z7577,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u79 Z645 79),(R Z5114 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6978,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2547 49),Z7703,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5328 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1929 38),Z7126,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u24 Z2878 24),(R (R Z7803 u44 44) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4420 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1273,(R (R Z5581 u90 90) u120 120),Z1273,Z1273⟩,⟨Z2181,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2181,Z2181⟩,Z3196⟩,⟨⟨(R u65 Z437 65),(R Z4950 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1413 32),(R (R Z6432 u44 44) u108 108),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2398 u102 102),(R (R Z7626 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3433⟩,⟨⟨Z694,(R Z5184 u120 120),Z694,Z694⟩,⟨(R Z1760 u102 102),(R (R Z7004 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2635 113),Z7728,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3706⟩,⟨⟨(R u87 Z960 87),(R Z5349 u120 120),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u38 Z1948 38),Z7156,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2965,(R (R Z7826 u44 44) u108 108),Z2965,Z2965⟩,(R (R Z4092 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4578 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1296,Z5671,Z1296,Z1296⟩,⟨(R Z2240 u108 108),Z7355,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3221⟩,⟨⟨Z484,(R (R Z5032 u76 76) u103 103),Z484,Z484⟩,⟨Z1490,Z6616,Z1490,Z1490⟩,⟨(R Z2501 u108 108),(R Z7649 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3495⟩,⟨⟨Z721,(R Z5223 u90 90),Z721,Z721⟩,⟨(R Z1813 u103 103),(R Z7031 u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2719 49),(R (R Z7754 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3759⟩,⟨⟨Z1023,(R Z5391 u103 103),Z1023,Z1023⟩,⟨(R u38 Z2044 38),(R Z7190 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3014 u90 90),(R (R (R Z7846 u44 44) u108 108) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4176⟩⟩,⟨⟨⟨Z194,Z4672,Z194,Z194⟩,⟨Z1341,(R (R Z5832 u103 103) u120 120),Z1341,Z1341⟩,⟨Z2349,Z7446,Z2349,Z2349⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z551 79),Z5076,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1511 32),(R Z6907 u82 82),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2530 113),Z7672,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3575⟩,⟨⟨Z758,Z5275,Z758,Z758⟩,⟨(R (R Z1865 u108 108) u116 116),Z7080,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2788,Z7774,Z2788,Z2788⟩,Z3829⟩,⟨⟨Z1083,Z5410,Z1083,Z1083⟩,⟨Z2110,(R Z7229 u82 82),Z2110,Z2110⟩,(R u127 Z3062 127),Z4273⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4384 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5550 u90 90),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2146,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2146,Z2146⟩,(R u63 Z3138 63)⟩,⟨⟨(R u15 Z315 15),(R Z4924 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1398,(R (R Z6152 u44 44) u108 108),Z1398,Z1398⟩,⟨Z2377,(R (R Z7592 u44 44) u108 108),Z2377,Z2377⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z656 79),(R Z5135 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6982,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z7710,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3656⟩,⟨⟨Z885,(R Z5334 u90 90),Z885,Z885⟩,⟨(R u38 Z1933 38),Z7130,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2921 49),(R (R Z7810 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1282 u90 90),(R Z5586 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2185 u108 108),(R Z7288 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3200⟩,⟨⟨(R u65 Z447 65),(R (R Z4972 u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6504,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7635,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3439⟩,⟨⟨Z703,Z5195,Z703,Z703⟩,⟨Z1765,Z7012,Z1765,Z1765⟩,⟨Z2655,Z7739,Z2655,Z2655⟩,Z3719⟩,⟨⟨(R u24 Z971 24),(R Z5360 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1998,(R (R Z7163 u44 44) u108 108),Z1998,Z1998⟩,⟨Z2984,(R Z7830 u116 116),Z2984,Z2984⟩,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4632 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1300,(R Z5762 u103 103),Z1300,Z1300⟩,⟨Z2317,(R (R Z7365 u44 44) u108 108),Z2317,Z2317⟩,Z3225⟩,⟨⟨(R Z507 u76 76),(R Z5040 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1496 u95 95),Z6660,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2505 u108 108),(R Z7657 u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3501⟩,⟨⟨(R u15 Z727 15),(R Z5231 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,Z7036,Z1818,Z1818⟩,⟨(R u113 Z2733 113),(R (R Z7759 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3763⟩,⟨⟨(R u87 Z1052 87),(R Z5396 u103 103),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2083,(R (R (R Z7197 u44 44) u82 82) u108 108),Z2083,Z2083⟩,Z3018,Z4190⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4692,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1369,(R Z5840 u120 120),Z1369,Z1369⟩,⟨(R u38 Z2353 38),(R (R Z7463 u44 44) u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z562 u76 76),Z5082,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1515 32),(R Z6915 u82 82),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2534 113),(R (R Z7680 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3596⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5289 u103 103) u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1879 38),Z7098,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7782 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3848⟩,⟨⟨(R u24 Z1090 24),Z5414,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2116,(R Z7236 u82 82),Z2116,Z2116⟩,(R Z3094 u44 44),(R Z4284 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4404 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z5564 u90 90) u103 103),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2162 u44 44),(R Z7270 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u72 Z394 72),(R (R Z4938 u76 76) u90 90),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1404,(R Z6220 u82 82),Z1404,Z1404⟩,⟨Z2384,Z7603,Z2384,Z2384⟩,Z3324⟩,⟨⟨(R u79 Z660 79),Z5153,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6990,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7715 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3670⟩,⟨⟨Z889,(R Z5338 u90 90),Z889,Z889⟩,⟨(R u38 Z1937 38),Z7136,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2943 113),(R Z7815 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4476,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1287,Z5634,Z1287,Z1287⟩,⟨Z2189,(R (R Z7327 u44 44) u108 108),Z2189,Z2189⟩,Z3210⟩,⟨⟨Z455,(R (R Z4988 u76 76) u120 120),Z455,Z455⟩,⟨Z1454,Z6548,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7640 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3455⟩,⟨⟨Z709,Z5201,Z709,Z709⟩,⟨Z1773,Z7018,Z1773,Z1773⟩,⟨Z2665,Z7744,Z2665,Z2665⟩,Z3733⟩,⟨⟨(R u24 Z977 24),Z5375,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z2031 38),Z7168,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2994,(R (R (R Z7834 u44 44) u108 108) u116 116),Z2994,Z2994⟩,Z4128⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),(R Z4648 u103 103),(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨Z1304,(R Z5767 u103 103),Z1304,Z1304⟩,⟨Z2327,(R Z7380 u116 116),Z2327,Z2327⟩,Z3229⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5054 u76 76) u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1501 32),(R (R Z6688 u44 44) u108 108),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2515 49),(R (R Z7662 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3547⟩,⟨⟨(R u15 Z735 15),(R Z5244 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1830,(R Z7045 u82 82),Z1830,Z1830⟩,⟨(R u113 Z2744 113),(R Z7763 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3771⟩,⟨⟨(R u87 Z1065 87),Z5401,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2089,(R Z7216 u82 82),Z2089,Z2089⟩,(R u63 Z3025 63),Z4228⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4708,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1376,(R Z5850 u120 120),Z1376,Z1376⟩,⟨Z2358,(R (R Z7482 u44 44) u108 108),Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5087,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1534,Z6930,Z1534,Z1534⟩,⟨(R u113 Z2538 113),Z7689,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3616⟩,⟨⟨(R u79 Z788 79),(R Z5300 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1918 u102 102) u103 103),Z7105,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z2806,(R (R Z7789 u44 44) u108 108),Z2806,Z2806⟩,Z3860⟩,⟨⟨Z1095,(R Z5511 u90 90),Z1095,Z1095⟩,⟨Z2128,(R Z7241 u82 82),Z2128,Z2128⟩,Z3101,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4413 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1236,(R Z5570 u90 90),Z1236,Z1236⟩,⟨Z2171,(R (R Z7275 u82 82) u116 116),Z2171,Z2171⟩,Z3177⟩,⟨⟨(R u1 Z414 1),(R Z4945 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z6280,Z1408,Z1408⟩,⟨Z2393,(R (R Z7618 u44 44) u108 108),Z2393,Z2393⟩,Z3331⟩,⟨⟨Z689,Z5174,Z689,Z689⟩,⟨Z1712,Z6997,Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3684⟩,⟨⟨(R Z940 u23 23),(R Z5344 u103 103),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u38 Z1942 38),Z7150,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2955 113),Z7822,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4508,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1292,(R Z5650 u120 120),Z1292,Z1292⟩,⟨Z2235,(R Z7340 u116 116),Z2235,Z2235⟩,Z3216⟩,⟨⟨Z472,(R (R Z4999 u76 76) u120 120),Z472,Z472⟩,⟨Z1478,(R (R Z6584 u44 44) u108 108),Z1478,Z1478⟩,⟨(R Z2476 u44 44),Z7644,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3467⟩,⟨⟨Z717,(R Z5205 u120 120),Z717,Z717⟩,⟨Z1785,(R (R Z7027 u44 44) u108 108),Z1785,Z1785⟩,⟨Z2671,Z7748,Z2671,Z2671⟩,Z3739⟩,⟨⟨Z985,(R Z5379 u120 120),Z985,Z985⟩,⟨Z2036,(R Z7176 u82 82),Z2036,Z2036⟩,⟨Z3005,Z7839,Z3005,Z3005⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),(R Z4661 u120 120),(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨Z1308,(R Z5786 u120 120),Z1308,Z1308⟩,⟨Z2344,(R (R Z7429 u44 44) u108 108),Z2344,Z2344⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u15 Z518 15),(R Z5070 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1506,Z6899,Z1506,Z1506⟩,⟨(R u113 Z2526 113),Z7667,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3561⟩,⟨⟨(R u79 Z746 79),Z5257,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1845,(R Z7051 u82 82),Z1845,Z1845⟩,⟨Z2762,Z7768,Z2762,Z2762⟩,Z3794⟩,⟨⟨(R u24 Z1078 24),(R Z5405 u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2096,(R (R Z7224 u82 82) u116 116),Z2096,Z2096⟩,(R u127 Z3050 127),(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z4724 u120 120),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1388 u95 95),(R Z5860 u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u38 Z2362 38),Z7571,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z620 15),(R Z5110 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6972,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),Z7695,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5310 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1925 38),Z7114,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u24 Z2866 24),Z7797,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3864⟩,⟨⟨Z1122,(R Z5522 u90 90),Z1122,Z1122⟩,⟨Z2134,(R Z7247 u82 82),Z2134,Z2134⟩,(R Z3120 u108 108),(R Z4302 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23695 ok23695)
