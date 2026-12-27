import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s29086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156241842216) (lf 57349) (lf 57349)) (node (lf 10920940896786378440712) (lf 138551887888424) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535523106831) (lf 122607492628530) (lf 44535523106831) (lf 44535523106831)) (node (lf 113643491687329514818043960) (lf 891803992932794406) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2885787659) (lf 8264825971336519286800) (lf 2885787659) (lf 2885787659)) (node (lf 4094074901) (lf 963880283634581558) (lf 4094074901) (lf 4094074901)) (node (lf 1549291054346977304) (lf 801715503818178568) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8658034801) (lf 846777891189915704) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268893319) (lf 810731500105793560) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393267) (lf 1008919579651211342) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852597349) (lf 891803990382395404) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 108858899628102) (lf 3359035) (lf 3359035))) (node (node (lf 188431) (lf 9297969746852769595420) (lf 188431) (lf 188431)) (node (lf 1459221259480481796) (lf 122607492284428) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943823) (lf 6174736396) (lf 16040943823) (lf 16040943823)) (lf 3342697))) (node (node (node (lf 1335443) (lf 1008906383028650038) (lf 1335443) (lf 1335443)) (node (lf 499725) (lf 1135026961187029032) (lf 499725) (lf 499725)) (node (lf 62127843434513) (lf 1004411581708681284) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250203) (lf 828755797172748330) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 918829991159250960) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 1080966172667019322) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 6789149491433807593480) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 101161244426296) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107210772) (lf 112160387104792) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 131954818089072) (lf 4094124085) (lf 4094124085)) (node (lf 6912794663) (lf 1098971775351734284) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 7248511064) (lf 3293509) (lf 3293509))) (node (node (lf 1826959) (lf 1080949679992602652) (lf 1826959) (lf 1826959)) (node (lf 127007486189767) (lf 127550328922124) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852679251) (lf 1098976173398310932) (lf 7852679251) (lf 7852679251)) (lf 3506553))) (node (node (node (lf 4764803079) (lf 117661167280214) (lf 4764803079) (lf 4764803079)) (node (lf 1966254) (lf 819754092523339828) (lf 1966254) (lf 1966254)) (node (lf 16309182611) (lf 1004418179181199434) (lf 16309182611) (lf 16309182611)) (node (lf 139105000128700) (lf 7231952437086679138354) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10035389081661512728588) (lf 963880281084444688) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 119860189937728) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 8560117987306438590472) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 891816085681651772) (lf 3424537) (lf 3424537))) (node (node (lf 10537361547) (lf 981896879154085912) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021045) (lf 119860458618970) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642281) (lf 1044936275599491084) (lf 66528037642281) (lf 66528037642281)) (lf 3293521)) (node (node (lf 10805780625) (lf 112160655999004) (lf 10805780625) (lf 10805780625)) (node (lf 110514207752328) (lf 14966161428) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727597867061) (lf 5906235412) (lf 68727597867061) (lf 68727597867061)) (lf 819744752043212816))) (node (node (node (lf 9740061028098481635332) (lf 113260637388878) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 133603213631667) (lf 981896881033134132) (lf 133603213631667) (lf 133603213631667)) (node (lf 103366625961301253300994070) (lf 14966161496) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056439) (lf 945853784188928050) (lf 2056439) (lf 2056439))) (node (node (lf 15944596496403) (lf 8043483061248158040088) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953443865) (lf 1008923970718318656) (lf 35737953443865) (lf 35737953443865)) (node (lf 13060808272824844976194) (lf 9003056017858387312648) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3211559) (lf 103361341489212) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569869) (lf 810733698323644444) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 8265123247394833252438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943787) (lf 909835981346619404) (lf 16040943787) (lf 16040943787)) (lf 3244381)) (node (node (lf 10847144912192706764806) (lf 100063611633704) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129207314768011) (lf 91266713640998) (lf 129207314768011) (lf 129207314768011)) (node (lf 8121147447) (lf 765703203366191142) (lf 8121147447) (lf 8121147447)) (lf 89620399194136)))) (node (node (node (node (lf 90119) (lf 109962841055278) (lf 90119) (lf 90119)) (node (lf 129205167055019) (lf 123158993305640) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 1004411580903374904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389615731) (lf 1044926379995037734) (lf 8389615731) (lf 8389615731))) (node (node (lf 13624270987) (lf 900805697044971536) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 109963377573942) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626072694811) (lf 891787497707765768) (lf 67626072694811) (lf 67626072694811)) (node (lf 8657969217) (lf 7305793459875714990136) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429642899) (lf 7896017195049270280216) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 981902379933450326) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 1044926379994693644) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 9002956974950468698186) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 837755296893321244) (lf 1319063) (lf 1319063)) (node (lf 13490495621) (lf 107758515421196) (lf 13490495621) (lf 13490495621)) (node (lf 16040714415) (lf 7248510988) (lf 16040714415) (lf 16040714415)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 109963646361658) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 131949449314344) (lf 1433647) (lf 1433647)) (node (lf 1513271052884099088) (lf 1098986069003329604) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2072701) (lf 846770195682263082) (lf 2072701) (lf 2072701))) (node (node (lf 13892722831) (lf 819734301314039824) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 927851486883987514) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 747672311108517896) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326217) (lf 945857084065988664) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462601) (lf 1080947480969347096) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570860061) (lf 981897982155374670) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 97861903990796) (lf 15638257831) (lf 15638257831)) (node (lf 3227975) (lf 134148204101720) (lf 3227975) (lf 3227975))) (node (node (lf 2214830097) (lf 927851484870721564) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 134148203995148) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577896691) (lf 1044936275599491092) (lf 16577896691) (lf 16577896691)) (lf 3375485))) (node (node (node (lf 11208302727) (lf 131954818023491) (lf 11208302727) (lf 11208302727)) (node (lf 1966224) (lf 1008905279020466228) (lf 1966224) (lf 1966224)) (node (lf 16376283332) (lf 122609640030288) (lf 16376283332) (lf 16376283332)) (node (lf 1056863) (lf 8560118010396182773810) (lf 1056863) (lf 1056863))) (node (node (lf 10805715081) (lf 109960827437072) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558569) (lf 138551887888448) (lf 35737953558569) (lf 35737953558569)) (node (lf 106390194929471084095537184) (lf 8560136001704948105224) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3522845) (lf 7748542341442337062972) (lf 3522845) (lf 3522845))) (node (node (lf 14698111123) (lf 1135019266484961304) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198964) (lf 1135030265090900064) (lf 138551150198964) (lf 138551150198964)) (node (lf 132506789404873) (lf 891816085010481164) (lf 132506789404873) (lf 132506789404873)) (lf 3277139)) (node (node (lf 1368227) (lf 9298167905236374257692) (lf 1368227) (lf 1368227)) (node (lf 127556839309448) (lf 1004400584578973734) (lf 127556839309448) (lf 127556839309448)) (node (lf 13724936103172250566708) (lf 6174736404) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 963859940119330832))) (node (node (node (lf 110511187370119) (lf 117658683899990) (lf 110511187370119) (lf 110511187370119)) (node (lf 8929061900174174208146) (lf 8043744285419708792884) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116164807) (lf 127550328922204) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023663) (lf 1098976173398622258) (lf 2023663) (lf 2023663))) (node (node (lf 10182836931263069331474) (lf 810731499300388888) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107974297) (lf 1135030259721961536) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876131) (lf 103358119706636) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 1098981670956793916) (lf 3457327) (lf 3457327))) (node (node (lf 10738704538) (lf 112160655343644) (lf 10738704538) (lf 10738704538)) (node (lf 581699) (lf 1135030259722158176) (lf 581699) (lf 581699)) (node (lf 1126030764498567338) (lf 108858899480588) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3440993)) (node (node (lf 819750800901554310) (lf 13690732584) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058123378647646346) (lf 1004411579963850794) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577781975) (lf 828753596270444582) (lf 16577781975) (lf 16577781975)) (lf 837759151358033948)))) (node (node (node (node (lf 1138821) (lf 927840490224205876) (lf 1138821) (lf 1138821)) (node (lf 1053944579064422562) (lf 1008919572671741992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532717199) (lf 105015709368376) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255266907) (lf 91266713583654) (lf 8255266907) (lf 8255266907))) (node (node (lf 909820593553129611) (lf 109960826781712) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 134702859493557) (lf 112162400829494) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825607806998102042) (lf 1044909887320064008) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248952545) (lf 8560172056890246201400) (lf 17248952545) (lf 17248952545))) (node (node (lf 1253401) (lf 918834389742698520) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 1135024767264325718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827461) (lf 882798990016725004) (lf 827461) (lf 827461)) (node (lf 3473729) (lf 127550328864848) (lf 3473729) (lf 3473729))) (node (node (lf 1269911) (lf 8264979100320919928860) (lf 1269911) (lf 1269911)) (node (lf 15369543813) (lf 6375997452) (lf 15369543813) (lf 15369543813)) (node (lf 62129856913489) (lf 91264834125844) (lf 62129856913489) (lf 62129856913489)) (lf 3277173))) (node (node (node (lf 4630618117) (lf 13423108160) (lf 4630618117) (lf 4630618117)) (node (lf 11745452175) (lf 112163609231406) (lf 11745452175) (lf 11745452175)) (node (lf 12470404365078690807826) (lf 122608834773062) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 114852675792889672658288700) (lf 93465736773674) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892706439) (lf 900822189719633936) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 1008918479200059450) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 6789167505832317108232) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 1098979471933505592) (lf 3457297) (lf 3457297))) (node (node (lf 101165338640520) (lf 963880281621315608) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575901) (lf 1135020369486250062) (lf 4362575901) (lf 4362575901)) (node (lf 16577781927) (lf 846777889042399244) (lf 16577781927) (lf 16577781927)) (lf 3195211)) (node (node (lf 4362346521) (lf 1080973872201596956) (lf 4362346521) (lf 4362346521)) (node (lf 8486430125394151096454) (lf 122608163454996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577880275) (lf 103359999082516) (lf 16577880275) (lf 16577880275)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 113263389204558) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158069854226) (lf 963880283500363828) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16376283332) (lf 1044950569250971730) (lf 16376283332) (lf 16376283332)) (node (lf 974943) (lf 8560136024794692288562) (lf 974943) (lf 974943))) (node (node (lf 5570207763) (lf 981896878617214992) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 123158993305664) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101313184) (lf 909801898767892488) (lf 15101313184) (lf 15101313184)) (node (lf 3490079) (lf 103360267681852) (lf 3490079) (lf 3490079))) (node (node (lf 8043618171440365453450) (lf 8043744270026546003992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 8265105228598277226574) (lf 516155) (lf 516155)) (node (lf 1080992019110461640) (lf 103360267517964) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490135)) (node (node (lf 335877) (lf 819754091852234792) (lf 335877) (lf 335877)) (node (lf 12175328519691862294538) (lf 1004411579695415334) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980549861) (lf 127550328897556) (lf 16980549861) (lf 16980549861)) (lf 819744752580083736))) (node (node (node (lf 110511187435657) (lf 123156242038880) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094074931) (lf 837769590544482358) (lf 4094074931) (lf 4094074931)) (node (lf 1108007568553951382) (lf 127550597431391) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1958079) (lf 1044932977333436466) (lf 1958079) (lf 1958079))) (node (node (lf 1237015) (lf 112160386908184) (lf 1237015) (lf 1237015)) (node (lf 12416630936) (lf 117661436018774) (lf 12416630936) (lf 12416630936)) (node (lf 1892515) (lf 5905743884) (lf 1892515) (lf 1892515)) (node (lf 3309875) (lf 891820485607211076) (lf 3309875) (lf 3309875))) (node (node (lf 12617777309) (lf 1134992876326158364) (lf 12617777309) (lf 12617777309)) (node (lf 1630403) (lf 122604674023432) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 111057922768908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539297)) (node (node (lf 3825541159) (lf 8053588008) (lf 3825541159) (lf 3825541159)) (node (lf 13758972100) (lf 122606955888682) (lf 13758972100) (lf 13758972100)) (node (lf 66528440295513) (lf 828753598149492774) (lf 66528440295513) (lf 66528440295513)) (lf 1008895937198424092)))) (node (node (node (node (lf 1204359) (lf 109963377926198) (lf 1204359) (lf 1204359)) (node (lf 499755) (lf 1008923970718318632) (lf 499755) (lf 499755)) (node (lf 1071978770998018190) (lf 122608163618876) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980599003) (lf 801734197529428010) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946296333) (lf 1008885487810969616) (lf 1946296333) (lf 1946296333)) (node (lf 134153036562613) (lf 109963645550650) (lf 134153036562613) (lf 134153036562613)) (node (lf 1126021967331868874) (lf 74772159561736) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3219847) (lf 891813888537444408) (lf 3219847) (lf 3219847))) (node (node (lf 48929945329673) (lf 837753097870065688) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 1135026966287581274) (lf 1548349) (lf 1548349)) (node (lf 134155989721284) (lf 93464394285068) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178821) (lf 1099005860212703312) (lf 3178821) (lf 3178821))) (node (node (lf 1237135) (lf 109961632284700) (lf 1237135) (lf 1237135)) (node (lf 12027664488512300269574) (lf 12818513932) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380161132323209296) (lf 891810587452260372) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 10939727936) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971407) (lf 1135017068938100782) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 122608834936902) (lf 16309215443) (lf 16309215443)) (node (lf 140754468946164) (lf 93465736871978) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 44531361898509) (lf 1008885487811166224) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 9298167921729048674362) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 801715507710803976) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 1044936275868319800) (lf 3277077) (lf 3277077))) (node (node (lf 3959660571) (lf 109961364307992) (lf 3959660571) (lf 3959660571)) (node (lf 8389107765) (lf 117661435363414) (lf 8389107765) (lf 8389107765)) (node (lf 66528037642343) (lf 101160438923276) (lf 66528037642343) (lf 66528037642343)) (lf 3178833)) (node (node (lf 6510092321) (lf 963882480913006620) (lf 6510092321) (lf 6510092321)) (node (lf 110514274869385) (lf 14965997588) (lf 110514274869385) (lf 110514274869385)) (node (lf 16309182643) (lf 1044943972181000212) (lf 16309182643) (lf 16309182643)) (lf 3539327))) (node (node (node (lf 1122313) (lf 13691543672) (lf 1122313) (lf 1122313)) (node (lf 133602945179827) (lf 109963243356212) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587159) (lf 14966030424) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105591) (lf 9002902918560800620594) (lf 2105591) (lf 2105591))) (node (node (lf 12013756563) (lf 1135019265948090384) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 963883575726948416) (lf 66524816023605) (lf 66524816023605)) (node (lf 942181) (lf 1044909887320686600) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 945859281747066940) (lf 3260709) (lf 3260709))) (node (node (lf 51129505521685) (lf 9298140881439586730008) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564855) (lf 8265123242996786741326) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 891820483057057804) (lf 1925227) (lf 1925227)) (lf 3277145)) (node (node (lf 30239321546759) (lf 1008905279020367912) (lf 30239321546759) (lf 30239321546759)) (node (lf 129207314784459) (lf 122606687322150) (lf 129207314784459) (lf 129207314784459)) (node (lf 1135041812513980596) (lf 1099005860212703252) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 927831143637172248))) (node (node (node (lf 900803497552822404) (lf 6641512492847125954576) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094107701) (lf 1008906378532094006) (lf 4094107701) (lf 4094107701)) (node (lf 53332287348761) (lf 134155384815724) (lf 53332287348761) (lf 53332287348761)) (node (lf 8658067577) (lf 7305757431078695960632) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838675991) (lf 1080947480969150488) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 13691846776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 765703198936973324) (lf 1990819) (lf 1990819)) (node (lf 3408183) (lf 1044942872938086468) (lf 3408183) (lf 3408183))) (node (node (lf 516129) (lf 900818891990007836) (lf 516129) (lf 516129)) (node (lf 178127595151426) (lf 14965440524) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175194347) (lf 6174670860) (lf 16175194347) (lf 16175194347)) (lf 3342691)) (node (node (lf 57727112241161) (lf 119860189937704) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 122607492530226) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926621024345) (lf 8560136018197622521894) (lf 70926621024345) (lf 70926621024345)) (lf 10939269160))))) (node (node (node (node (node (lf 90117) (lf 131952334995496) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 113263388508200) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 122607492759602) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445145505848) (lf 9002902911963730853926) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5033271307) (lf 684626316250775568) (lf 5033271307) (lf 5033271307)) (node (lf 7852236853) (lf 981894682144096310) (lf 7852236853) (lf 7852236853)) (node (lf 1794139) (lf 828737101985054728) (lf 1794139) (lf 1794139)) (node (lf 8658034785) (lf 8560136028093227171896) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282175639) (lf 900818891721572376) (lf 12282175639) (lf 12282175639)) (node (lf 103916399583387) (lf 1080977173689270350) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047258181) (lf 909818389160312844) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 1044943972449714246) (lf 3391803) (lf 3391803))) (node (node (lf 778263) (lf 819740898383806492) (lf 778263) (lf 778263)) (node (lf 13758963909) (lf 105015708942348) (lf 13758963909) (lf 13758963909)) (node (lf 16040943791) (lf 127550328864780) (lf 16040943791) (lf 16040943791)) (lf 3244397))) (node (node (node (lf 7158066364012550996100) (lf 100066497855542) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 892989) (lf 1080987063388209192) (lf 892989) (lf 892989)) (node (lf 62128917192721) (lf 122608700555332) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846250171) (lf 9002839863767970807850) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 900818891184701456) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 102262634971194) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 6936723444023752441864) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178761) (lf 1044936275599687736) (lf 3178761) (lf 3178761))) (node (node (lf 84628054252196339615170568) (lf 927825091357048856) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723570860085) (lf 1135039060915486832) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040927463) (lf 828760191729549324) (lf 16040927463) (lf 16040927463)) (node (lf 3342661) (lf 134148203970648) (lf 3342661) (lf 3342661))) (node (node (lf 8191210140627507527822) (lf 85769960554524) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 127558314950668) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852679219) (lf 846777889042399252) (lf 7852679219) (lf 7852679219)) (lf 3539321))) (node (node (node (lf 4765048839) (lf 119860190535770) (lf 4765048839) (lf 4765048839)) (node (lf 16107552912) (lf 837768491032854580) (lf 16107552912) (lf 16107552912)) (node (lf 133605361377491) (lf 122609103208522) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754468896956) (lf 828760193340211250) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 10035389081661512728584) (lf 981894679593959440) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558581) (lf 123158724870208) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555800657) (lf 828737105475076104) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490073) (lf 7748524327043827548220) (lf 3490073) (lf 3490073))) (node (node (lf 12550643867) (lf 1008918476918358040) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 1135026966556016730) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860044900) (lf 101162317971468) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342673)) (node (node (lf 15100813465) (lf 1135019266753396764) (lf 15100813465) (lf 15100813465)) (node (lf 1044945627757707400) (lf 134148203995156) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13724936103172250681396) (lf 6174670868) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 89619861864464))) (node (node (node (lf 9740061028098951421956) (lf 981902377450422358) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 133603213598867) (lf 1008918478797406260) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151126) (lf 134148203995224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056431) (lf 97862709608498) (lf 2056431) (lf 2056431))) (node (node (lf 29139004465171) (lf 8264843990133075312664) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524816023593) (lf 117655797940288) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 1098953083654602760) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 1098981670956761148) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663781805736280084) (lf 819740897712603164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 8855419057754612645974) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250187) (lf 108857020432396) (lf 16846250187) (lf 16846250187)) (lf 3277149)) (node (node (lf 100617059360903) (lf 109963645501480) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478226456770) (lf 122606687453222) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986667575) (lf 801731998506172454) (lf 7986667575) (lf 7986667575)) (lf 107212585238552)))) (node (node (node (node (lf 155655) (lf 112161864310830) (lf 155655) (lf 155655)) (node (lf 129204361715851) (lf 131955086458920) (lf 129204361715851) (lf 129204361715851)) (node (lf 100949364644899552838074382) (lf 1004418177973239864) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389615723) (lf 91266713518118) (lf 8389615723) (lf 8389615723))) (node (node (lf 11476885643) (lf 918820095554453520) (lf 11476885643) (lf 11476885643)) (node (lf 103916265447603) (lf 1135017069474971702) (lf 103916265447603) (lf 103916265447603)) (node (lf 104575551798932480008470554) (lf 909801896485683208) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8657838145) (lf 882806687403638840) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282159239) (lf 8264952076524132401176) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 1008923977697722454) (lf 138001260109979) (lf 138001260109979)) (node (lf 893029) (lf 91266713174028) (lf 893029) (lf 893029)) (node (lf 3375425) (lf 111057922883658) (lf 3375425) (lf 3375425))) (node (node (lf 1319055) (lf 900822190524940316) (lf 1319055) (lf 1319055)) (node (lf 15369609413) (lf 122608700391436) (lf 15369609413) (lf 15369609413)) (node (lf 8855513644349823500462) (lf 127550597431308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506545))) (node (node (node (lf 73733) (lf 112162669617210) (lf 73733) (lf 73733)) (node (lf 11142328850567594852366) (lf 138546787581992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513271053890756624) (lf 1099000917779185732) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 68727329366109) (lf 882798992701292586) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222795) (lf 900819990696345616) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 1008916280176803898) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846489067610) (lf 8560036922513145774088) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3375377) (lf 101161244491832) (lf 3375377) (lf 3375377))) (node (node (lf 101715631349897) (lf 83570937298968) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362575925) (lf 1008919579919646798) (lf 4362575925) (lf 4362575925)) (node (lf 16040911047) (lf 1044932977064558604) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 134148204101724) (lf 3260743) (lf 3260743))) (node (node (lf 4362346525) (lf 963880281889751068) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 134155384815628) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846332147) (lf 101162317971476) (lf 16846332147) (lf 16846332147)) (lf 3391869))) (node (node (node (lf 13355786375) (lf 13423108216) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 1135006070465888308) (lf 1466419) (lf 1466419)) (node (lf 1720516) (lf 14965997648) (lf 1720516) (lf 1720516)) (node (lf 1007727) (lf 828760195219259442) (lf 1007727) (lf 1007727))) (node (node (lf 87970662170760) (lf 1135017066924834832) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558553) (lf 113263388508224) (lf 35737953558553) (lf 35737953558553)) (node (lf 106390194929471084095471648) (lf 846751503984590856) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359007) (lf 909830484728037436) (lf 3359007) (lf 3359007))) (node (node (lf 12550627467) (lf 7896134288639582126104) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198940) (lf 131955086524528) (lf 138551150198940) (lf 138551150198940)) (node (lf 132506789388489) (lf 909830483788398604) (lf 132506789388489) (lf 132506789388489)) (lf 3293523)) (node (node (lf 1400995) (lf 1134992876326813724) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1004403883113906214) (lf 1663051) (lf 1663051)) (node (lf 16980549875) (lf 127550328864788) (lf 16980549875) (lf 16980549875)) (lf 1008895936393117712))) (node (node (node (lf 84122371432581) (lf 1135024762163740739) (lf 84122371432581) (lf 84122371432581)) (node (lf 8929061901273685835922) (lf 8265105214304626065460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164759) (lf 7248535644) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023647) (lf 1044932977064902706) (lf 2023647) (lf 2023647))) (node (node (lf 10182836929063844724740) (lf 819738698689347608) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416630964) (lf 131949449314368) (lf 12416630964) (lf 12416630964)) (node (lf 1925351) (lf 107756703088652) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 1044938474891575356) (lf 3162419) (lf 3162419))) (node (node (lf 103364831715482) (lf 981870486713860124) (lf 103364831715482) (lf 103364831715482)) (node (lf 614467) (lf 1004393985495842824) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 1098987168514752524) (lf 68727060930667) (lf 68727060930667)) (lf 3473761)) (node (node (lf 1035927981531652258) (lf 113254932676648) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 1004413778987139114) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781943) (lf 828753596807315494) (lf 16577781943) (lf 16577781943)) (lf 89620667170844)))) (node (node (node (node (lf 1204357) (lf 1008905283517022260) (lf 1204357) (lf 1204357)) (node (lf 1053937981793255562) (lf 1080977167783411752) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998051014) (lf 1099000916973879352) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255135803) (lf 1044926379995136038) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944059559947) (lf 112159850037264) (lf 15944059559947) (lf 15944059559947)) (node (lf 103366442524850) (lf 927841586850152502) (lf 103366442524850) (lf 103366442524850)) (node (lf 138003407855819) (lf 74774038544392) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304157569248) (lf 882806689282687032) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 13745439023113) (lf 7600878297068635340824) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 1008926176720978010) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443580645) (lf 891806189405683724) (lf 16443580645) (lf 16443580645)) (node (lf 3506497) (lf 7248478288) (lf 3506497) (lf 3506497))) (node (node (lf 1269903) (lf 8855274910680699322396) (lf 1269903) (lf 1269903)) (node (lf 8412634141899923931268) (lf 14965932044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129722695761) (lf 93463857414164) (lf 62129722695761) (lf 62129722695761)) (lf 3309941))) (node (node (node (lf 172037) (lf 113260637044800) (lf 172037) (lf 172037)) (node (lf 16040452267) (lf 963880283097710638) (lf 16040452267) (lf 16040452267)) (node (lf 12470512451469747699730) (lf 122608834805830) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 114852675792889672121417788) (lf 1098971775352045610) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892968591) (lf 918836588229115920) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 1135019268766662714) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 8560054936911655288840) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 1044936275599786040) (lf 3490065) (lf 3490065))) (node (node (lf 828750302635278472) (lf 981894680130830360) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389140541) (lf 981902380201885782) (lf 8389140541) (lf 8389140541)) (node (lf 15503777959) (lf 882806686598234124) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 6509830169) (lf 109961632743452) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 122608834625556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577880243) (lf 1044938474622779412) (lf 16577880243) (lf 16577880243)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 117661435715670) (lf 13355901063) (lf 13355901063)) (node (lf 11289920815357093109778) (lf 981894682009878580) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1999044) (lf 122609640243282) (lf 1999044) (lf 1999044)) (node (lf 909407) (lf 846774593728774194) (lf 909407) (lf 909407))) (node (node (lf 5570453523) (lf 1008918476381487120) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 131955086458944) (lf 66524279136281) (lf 66524279136281)) (node (lf 140752589668512) (lf 1044909887320621064) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178789) (lf 1044938474622943292) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 963853891194765336) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 8855401038958056620110) (lf 516151) (lf 516151)) (node (lf 128108541542600) (lf 1044938474622779404) (lf 128108541542600) (lf 128108541542600)) (lf 3178841)) (node (node (lf 1315106070263562244) (lf 98960341893160) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 120410416455883) (lf 122606687223846) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104664461493) (lf 7248510996) (lf 139104664461493) (lf 139104664461493)) (lf 89620398735384))) (node (node (node (lf 684626317392527492) (lf 1135030262339436640) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3557187605) (lf 109963377115190) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568553853078) (lf 127558314983528) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1827007) (lf 9003056040948131495986) (lf 1827007) (lf 1827007))) (node (node (lf 1677910035) (lf 927825091356852248) (lf 1677910035) (lf 1677910035)) (node (lf 12416614552) (lf 119860459274330) (lf 12416614552) (lf 12416614552)) (node (lf 1990891) (lf 127550328307724) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 107758045757508) (lf 3326259) (lf 3326259))) (node (node (lf 270363) (lf 918829991964557340) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1044909887320743944) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 1098989367538040844) (lf 7584211023) (lf 7584211023)) (lf 3162467)) (node (node (lf 2751782921) (lf 13691846696) (lf 2751782921) (lf 2751782921)) (node (lf 1679562) (lf 1004403883919212594) (lf 1679562) (lf 1679562)) (node (lf 66528306077785) (lf 846767994779959334) (lf 66528306077785) (lf 66528306077785)) (lf 1134996726765027356)))) (node (node (node (node (lf 1335431) (lf 927841589735833654) (lf 1335431) (lf 1335431)) (node (lf 352269) (lf 117655797940264) (lf 352269) (lf 352269)) (node (lf 8781650092016033906830) (lf 1004418178241675324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980598971) (lf 801734199408476202) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171471) (lf 1080943082922639376) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 112162668806202) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 74774038609928) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227907) (lf 909828285704781880) (lf 3227907) (lf 3227907))) (node (node (lf 48932092846101) (lf 918836588765986840) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575931) (lf 1080987069293920352) (lf 4362575931) (lf 4362575931)) (node (lf 1892455) (lf 93464662720524) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 134148204101712) (lf 3195205) (lf 3195205))) (node (node (lf 1564823) (lf 112160655540252) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 6376062988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194345) (lf 97861903990804) (lf 16175194345) (lf 16175194345)) (lf 3424633))) (node (node (node (lf 13154451589) (lf 138549404860480) (lf 13154451589) (lf 13154451589)) (node (lf 8781505959233624260750) (lf 927853685101936686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1098987168514957382) (lf 14430134419) (lf 14430134419)) (node (lf 1153060609606975676) (lf 1044928579286925354) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 44531361882121) (lf 79172890787856) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 1135009369001230394) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 9002812823478508863496) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 1098979471933669432) (lf 3293461) (lf 3293461))) (node (node (lf 6107144219) (lf 1135017067461705752) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 1135024767532761174) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129454243881) (lf 945857082320945164) (lf 62129454243881) (lf 62129454243881)) (lf 3211601)) (node (node (lf 10805813401) (lf 981896879422521372) (lf 10805813401) (lf 10805813401)) (node (lf 128106595147913) (lf 12818546708) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224480056519836713138) (lf 108858899480596) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 734170311808974864))) (node (node (node (lf 13745036271623) (lf 963883580894396494) (lf 13745036271623) (lf 13745036271623)) (node (lf 133603213615283) (lf 1135017069340753972) (lf 133603213615283) (lf 133603213615283)) (node (lf 65426915254343) (lf 127550328922200) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105583) (lf 97862441107506) (lf 2105583) (lf 2105583))) (node (node (lf 14161240211) (lf 6715317487938654404632) (lf 14161240211) (lf 14161240211)) (node (lf 31339638497305) (lf 981897974504865856) (lf 31339638497305) (lf 31339638497305)) (node (lf 942183) (lf 74774039166984) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 945859283089244220) (lf 3309861) (lf 3309861))) (node (node (lf 33537050976269) (lf 1008889887468552216) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 8855419053356566134862) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 107757508788236) (lf 7315742795) (lf 7315742795)) (lf 3391835)) (node (node (lf 56628540153895) (lf 100059853537320) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221707) (lf 1044926379995160614) (lf 120410282221707) (lf 120410282221707)) (node (lf 2023543) (lf 134148204101652) (lf 2023543) (lf 2023543)) (lf 963859940656201752))) (node (node (node (lf 900803498022609030) (lf 6715299469142098378768) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825639445) (lf 100063611715638) (lf 3825639445) (lf 3825639445)) (node (lf 66526426882073) (lf 74768132964360) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658067569) (lf 7453331383668640809016) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691175955) (lf 83570937102360) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 138552156946556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 828753594659684364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 909835983628353606) (lf 3424567) (lf 3424567))) (node (node (lf 778273) (lf 918833290499489820) (lf 778273) (lf 778273)) (node (lf 178125514752004) (lf 105014500835340) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175194343) (lf 127550328799244) (lf 16175194343) (lf 16175194343)) (lf 3178857)) (node (node (lf 3825541129) (lf 123158724870184) (lf 3825541129) (lf 3825541129)) (node (lf 61028331806795) (lf 1004418177570586674) (lf 61028331806795) (lf 61028331806795)) (node (lf 66527500640313) (lf 846767996659007526) (lf 66527500640313) (lf 66527500640313)) (lf 13423108136))))) (node (node (node (node (node (lf 155653) (lf 10939727912) (lf 155653) (lf 155653)) (node (lf 3959808043) (lf 117661435084840) (lf 3959808043) (lf 3959808043)) (node (lf 100948774286038799349235726) (lf 1099000916571226162) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 113643749955257345633878072) (lf 9002920926362240368678) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5033517067) (lf 702640709391581200) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299797) (lf 1008916279908368438) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 846751500762972168) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034753) (lf 846777892263657528) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429659287) (lf 918833290231054360) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393259) (lf 113263120416846) (lf 138001394393259) (lf 138001394393259)) (node (lf 860261) (lf 91264834125836) (lf 860261) (lf 860261)) (node (lf 3440955) (lf 1098987168515063878) (lf 3440955) (lf 3440955))) (node (node (lf 86441664369572614215221262) (lf 918834390011133980) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125907840344261) (lf 105015977410572) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911055) (lf 7248478220) (lf 16040911055) (lf 16040911055)) (lf 3285391))) (node (node (node (lf 1089541) (lf 1135007172595253302) (lf 1089541) (lf 1089541)) (node (lf 892941) (lf 123153356161064) (lf 892941) (lf 892941)) (node (lf 1513271053890756686) (lf 107759388057668) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846119099) (lf 7231970447087142141994) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 918833289694183440) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 1135009369000771642) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 747672310303211528) (lf 53332555816989) (lf 53332555816989)) (node (lf 3211529) (lf 101162318168120) (lf 3211529) (lf 3211529))) (node (node (lf 84628054252200188107210760) (lf 963853888912883736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 138551887888504) (lf 4094124061) (lf 4094124061)) (node (lf 16577798375) (lf 846774590507466764) (lf 16577798375) (lf 16577798375)) (node (lf 3162439) (lf 127550597431384) (lf 3162439) (lf 3162439))) (node (node (lf 1318945) (lf 1134992876326354972) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 7248535564) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255332435) (lf 101160438923284) (lf 8255332435) (lf 8255332435)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 123158725419104) (lf 9597689991) (lf 9597689991)) (node (lf 16107552912) (lf 109963242897460) (lf 16107552912) (lf 16107552912)) (node (lf 8929206034056095482002) (lf 111057922941002) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056887) (lf 828760193877082162) (lf 1056887) (lf 1056887))) (node (node (lf 10035389081661512712200) (lf 1008916277358231568) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772813353) (lf 131954818023488) (lf 31339772813353) (lf 31339772813353)) (node (lf 70925010313297) (lf 846751502105542664) (lf 70925010313297) (lf 70925010313297)) (node (lf 3391773) (lf 891816086218522684) (lf 3391773) (lf 3391773))) (node (node (lf 14698127515) (lf 1080976070956417048) (lf 14698127515) (lf 14698127515)) (node (lf 139100905971869) (lf 1080987069562355808) (lf 139100905971869) (lf 139100905971869)) (node (lf 13282160193960349040680) (lf 1098979471933243404) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162451)) (node (node (lf 15100813457) (lf 8043708243428550230044) (lf 15100813457) (lf 15100813457)) (node (lf 1044945627757707400) (lf 134155384815636) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13724918087124272316468) (lf 7248412692) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 109962102702096))) (node (node (node (lf 84122371432583) (lf 981902379597906006) (lf 84122371432583) (lf 84122371432583)) (node (lf 8929061901273753084066) (lf 112162266611764) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215052822) (lf 134155384815704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056415) (lf 1044932977064869938) (lf 2056415) (lf 2056415))) (node (node (lf 29139004497941) (lf 702645112806801432) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023577) (lf 1080987063388209216) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 93461307097100) (lf 1925349) (lf 1925349)) (node (lf 3424553) (lf 1044938474623041596) (lf 3424553) (lf 3424553))) (node (node (lf 85837127663781805736280076) (lf 85766202261532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 981902374564741206) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250155) (lf 108857557303308) (lf 16846250155) (lf 16846250155)) (lf 3318163)) (node (node (lf 127005875364007) (lf 102262634922024) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 1098969576328912934) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880279) (lf 6936804525309719674918) (lf 16577880279) (lf 16577880279)) (lf 89620666974236)))) (node (node (node (node (lf 9518817189505810874372) (lf 819754099167117364) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 129205167022219) (lf 13691191336) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405532717255) (lf 105015709204536) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615707) (lf 1098969576328790054) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624369291) (lf 8264843985735028801552) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025331) (lf 927853685638807606) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 74772159496200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050865) (lf 7748515317645549535288) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642887) (lf 819738699360550936) (lf 14429642887) (lf 14429642887)) (node (lf 138001260044443) (lf 1080981571735781462) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564549) (lf 828755793682972684) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 1044946171472969802) (lf 3408193) (lf 3408193))) (node (node (lf 1564833) (lf 918836589034422300) (lf 1564833) (lf 1564833)) (node (lf 13758931077) (lf 122608834625548) (lf 13758931077) (lf 13758931077)) (node (lf 1974385) (lf 1099005860212703244) (lf 1974385) (lf 1974385)) (lf 3539313))) (node (node (node (lf 4630585349) (lf 1008908582051905594) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 918833291707449390) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 1004413780866187334) (lf 1728595) (lf 1728595)) (node (lf 68727329235005) (lf 891806191956049962) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892706443) (lf 918834389205827600) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 1080973874214862906) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567305453124927516) (lf 747672312182259720) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3408145) (lf 1044936275599753272) (lf 3408145) (lf 3408145))) (node (node (lf 87971199107208) (lf 112163609051160) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738221977629) (lf 1080977173957705806) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911015) (lf 97863783038988) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 1099005860212736104) (lf 3342663) (lf 3342663))) (node (node (lf 6509830173) (lf 981894680399265820) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489772093634) (lf 122606686879764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443662547) (lf 1098979471933243412) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 138551888207996) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 112163609280564) (lf 32439284441139) (lf 32439284441139)) (node (lf 1999058) (lf 7248535632) (lf 1999058) (lf 1999058)) (node (lf 1007711) (lf 9002839868166017318962) (lf 1007711) (lf 1007711))) (node (node (lf 1204243) (lf 927853683088670736) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 117661435084864) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471083827036192) (lf 882780301003620360) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3440927) (lf 909830486070214716) (lf 3440927) (lf 3440927))) (node (node (lf 14698111115) (lf 8043708241229526974488) (lf 14698111115) (lf 14698111115)) (node (lf 138551150149788) (lf 138552156323960) (lf 138551150149788) (lf 138551150149788)) (node (lf 1080992019110461640) (lf 103359462211596) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359063)) (node (node (lf 1466531) (lf 109962840096808) (lf 1466531) (lf 1466531)) (node (lf 12175256455500754599946) (lf 1004406082137194534) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104664576181) (lf 7248478228) (lf 139104664576181) (lf 139104664576181)) (lf 89619862323216))) (node (node (node (lf 110510650499205) (lf 1008926174237950042) (lf 110510650499205) (lf 110510650499205)) (node (lf 1482805) (lf 8265123228703135580212) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 14966161500) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023615) (lf 97863783383090) (lf 2023615) (lf 2023615))) (node (node (lf 10182836931262867980292) (lf 83567179005976) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717040857240) (lf 138546787582016) (lf 101717040857240) (lf 101717040857240)) (node (lf 1990887) (lf 108856348934156) (lf 1990887) (lf 1990887)) (node (lf 3227955) (lf 9003056046445689634876) (lf 3227955) (lf 3227955))) (node (node (lf 103364831715482) (lf 1008892084880736284) (lf 103364831715482) (lf 103364831715482)) (node (lf 680003) (lf 1004411577682149384) (lf 680003) (lf 680003)) (node (lf 7584194667) (lf 111056580591628) (lf 7584194667) (lf 7584194667)) (lf 3490145)) (node (node (lf 1035923583015338118) (lf 123151745286184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758972100) (lf 122606955724842) (lf 13758972100) (lf 13758972100)) (node (lf 16577650871) (lf 828753597075750950) (lf 16577650871) (lf 16577650871)) (lf 112161126055964)))) (node (node (node (node (lf 1335429) (lf 837769597188259894) (lf 1335429) (lf 1335429)) (node (lf 1053944578863022218) (lf 113257751363624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999912930287337614) (lf 1004410481660166204) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980599027) (lf 1044926380263669798) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140957195) (lf 927820693310341136) (lf 1140957195) (lf 1140957195)) (node (lf 134152768102578) (lf 8265105215404137693238) (lf 134152768102578) (lf 134152768102578)) (node (lf 120410684874907) (lf 1098953083653816328) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 891813887195267128) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233365) (lf 8264961083723387158552) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224227824150619963546) (lf 1080983770759037018) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638241477) (lf 909820588183601164) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 134148203937872) (lf 3522881) (lf 3522881))) (node (node (lf 1564827) (lf 837755300651417628) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 115455096930316) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323242088) (lf 93465736462356) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342709))) (node (node (node (lf 4630683653) (lf 117658683621440) (lf 4630683653) (lf 4630683653)) (node (lf 11745419407) (lf 1008916279371497518) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668770955282) (lf 1044943972181205062) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139105067245757) (lf 93464663097386) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7600842263877932630150) (lf 109960826978320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418967) (lf 8043744288718243676218) (lf 135801968418967) (lf 135801968418967)) (node (lf 778327) (lf 765686710691774472) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 101162318266424) (lf 3522833) (lf 3522833))) (node (node (lf 101165808427144) (lf 1008916277895102488) (lf 101165808427144) (lf 101165808427144)) (node (lf 68723839311901) (lf 1008923977966157910) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266164902) (lf 891813885987192844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055)) (node (node (lf 4362346513) (lf 1135017067730141212) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 14965932052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846315731) (lf 103361341259796) (lf 16846315731) (lf 16846315731)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 123158993854560) (lf 13356032135) (lf 13356032135)) (node (lf 102816619602099) (lf 1008916279774150708) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 1099000918718709842) (lf 1761367) (lf 1761367)) (node (lf 115457138689183988937637950) (lf 9002857882564526833714) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013723795) (lf 1080976070419546128) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 13691191360) (lf 35737953542185) (lf 35737953542185)) (node (lf 140752589668512) (lf 74774039101448) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195173) (lf 103361341423676) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 8265123213309972791320) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 963883578008715342) (lf 516143) (lf 516143)) (node (lf 131957033582792) (lf 103361341259788) (lf 131957033582792) (lf 131957033582792)) (lf 3211609)) (node (node (lf 1368103) (lf 109963242799144) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 1004418176765280294) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980549813) (lf 134148203970580) (lf 16980549813) (lf 16980549813)) (lf 112161126023192))) (node (node (node (lf 7379382255801213173892) (lf 1135030259721961539) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7852171315) (lf 112162400370742) (lf 7852171315) (lf 7852171315)) (node (lf 9076798001593970114710) (lf 1099005860212703327) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445859000902036996286) (lf 1098976173398786098) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1677910023) (lf 963853888912687128) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 123158994157664) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 7247921164) (lf 1925283) (lf 1925283)) (node (lf 3375413) (lf 107759387934788) (lf 3375413) (lf 3375413))) (node (node (lf 270359) (lf 6862999529118679597084) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 74774039224328) (lf 1728707) (lf 1728707)) (node (lf 7449960527) (lf 115454224498700) (lf 7449960527) (lf 7449960527)) (lf 3195235)) (node (node (lf 7046766631) (lf 113263120072744) (lf 7046766631) (lf 7046766631)) (node (lf 1679556) (lf 1004410480989077554) (lf 1679556) (lf 1679556)) (node (lf 66528306077753) (lf 846767995316830246) (lf 66528306077753) (lf 66528306077753)) (lf 98966985670696)))) (node (node (node (node (lf 1204363) (lf 963870386754863158) (lf 1204363) (lf 1204363)) (node (lf 892971) (lf 1008926169741606952) (lf 892971) (lf 892971)) (node (lf 62128917192783) (lf 122608163684412) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315739) (lf 828755795293700138) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154255887) (lf 79172890591248) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 927843783054721082) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331868826) (lf 1098953083653881864) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3285391) (lf 909828287046959160) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846089) (lf 837753101628162072) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026781) (lf 123158725066848) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 1044928579017981964) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 1044950569250914386) (lf 3227973) (lf 3227973))) (node (node (lf 1826967) (lf 927827290380304412) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 14965997580) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17248952553) (lf 97862440861716) (lf 17248952553) (lf 17248952553)) (lf 3449251))) (node (node (node (lf 1105927) (lf 13691846819) (lf 1105927) (lf 1105927)) (node (lf 16174669969) (lf 981896880630480942) (lf 16174669969) (lf 16174669969)) (node (lf 16309248211) (lf 1099000917913403462) (lf 16309248211) (lf 16309248211)) (node (lf 1153060609606975676) (lf 1098971775352274986) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10035172900632860393480) (lf 112163608985616) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 13691846720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 828737103596027912) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 882808886963765308) (lf 3326229) (lf 3326229))) (node (node (lf 6107389979) (lf 927853683625541656) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 1008926176989413466) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642341) (lf 101160975794188) (lf 66528037642341) (lf 66528037642341)) (lf 3244369)) (node (node (lf 10805813393) (lf 1008918477186793500) (lf 10805813393) (lf 10805813393)) (node (lf 128106595131529) (lf 127550328922132) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007157) (lf 1098987168514752532) (lf 2007157) (lf 2007157)) (lf 89619861667856))) (node (node (node (lf 22541666230281) (lf 1008919577168183374) (lf 22541666230281) (lf 22541666230281)) (node (lf 133602810945683) (lf 927853685504589876) (lf 133602810945683) (lf 133602810945683)) (node (lf 48934106488855) (lf 12818677848) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105567) (lf 97863783284786) (lf 2105567) (lf 2105567))) (node (node (lf 14161436819) (lf 702645109048705048) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119913) (lf 113257751363648) (lf 66524279119913) (lf 66524279119913)) (node (lf 843843) (lf 1044909887320719368) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 103360267747388) (lf 3326245) (lf 3326245))) (node (node (lf 51129237020685) (lf 9298167903037351002136) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 981897976518230094) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7181262891) (lf 1044942872669356044) (lf 7181262891) (lf 7181262891)) (lf 3490139)) (node (node (lf 10847144912193109426215) (lf 109963377033256) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 129207314800843) (lf 1044957720237375526) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147507) (lf 6789167522324991524902) (lf 8121147507) (lf 8121147507)) (lf 963877532842246168))) (node (node (node (lf 900803498022609028) (lf 684626312492679184) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7852204085) (lf 112163609296950) (lf 7852204085) (lf 7852204085)) (node (lf 66526963769369) (lf 747672307484426248) (lf 66526963769369) (lf 66526963769369)) (node (lf 8658067553) (lf 846777890384609336) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838921751) (lf 1134990677302902808) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 963883583377424462) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 846767993437601804) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 9002920943954426413126) (lf 3506487) (lf 3506487))) (node (node (lf 221207) (lf 8043591149838238384156) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 122606686879756) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194319) (lf 7248412684) (lf 16175194319) (lf 16175194319)) (lf 3211625)) (node (node (lf 7046897705) (lf 131954818023464) (lf 7046897705) (lf 7046897705)) (node (lf 44535523139599) (lf 122607492595762) (lf 44535523139599) (lf 44535523139599)) (node (lf 113643749955258445950943288) (lf 9002857875967457067046) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 113260637044776))))) (node (node (node (node (node (lf 548869) (lf 138549404860456) (lf 548869) (lf 548869)) (node (lf 102816082649227) (lf 119860458373160) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 1004410481391730744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056315) (lf 91265371340838) (lf 2056315) (lf 2056315))) (node (node (lf 11476787339) (lf 702640711002193936) (lf 11476787339) (lf 11476787339)) (node (lf 7852171285) (lf 1080973873946427446) (lf 7852171285) (lf 7852171285)) (node (lf 67626206978131) (lf 882780298318807048) (lf 67626206978131) (lf 67626206978131)) (node (lf 8657969249) (lf 9002857885863061717048) (lf 8657969249) (lf 8657969249))) (node (node (lf 12282159251) (lf 7600869289869380583448) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 1135020369217814606) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 91265370996748) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 111057922818122) (lf 3522875) (lf 3522875))) (node (node (lf 1319067) (lf 819740902141902876) (lf 1319067) (lf 1319067)) (node (lf 15369576645) (lf 122608163454988) (lf 15369576645) (lf 15369576645)) (node (lf 16040911023) (lf 127550328897548) (lf 16040911023) (lf 16040911023)) (lf 3457393))) (node (node (node (lf 872488965) (lf 102265520652346) (lf 872488965) (lf 872488965)) (node (lf 7315365901) (lf 1135030259721961512) (lf 7315365901) (lf 7315365901)) (node (lf 1513262256791076880) (lf 122608700719172) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9298289549712696230074) (lf 846770193803214890) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745239183) (lf 8264952072126085890064) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 112163609329722) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 747672310840082440) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293449) (lf 1098979471933440056) (lf 3293449) (lf 3293449))) (node (node (lf 84628054252200188107194376) (lf 1008889885857677336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 963883583645859918) (lf 8389107771) (lf 8389107771)) (node (lf 15638257863) (lf 891810587452260364) (lf 15638257863) (lf 15638257863)) (node (lf 3211591) (lf 1099005860212703320) (lf 3211591) (lf 3211591))) (node (node (lf 2214830105) (lf 112163609083932) (lf 2214830105) (lf 2214830105)) (node (lf 118210990497927) (lf 14966161420) (lf 118210990497927) (lf 118210990497927)) (node (lf 7718199347) (lf 101161244229652) (lf 7718199347) (lf 7718199347)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 131954818441328) (lf 10134560903) (lf 10134560903)) (node (lf 16107552912) (lf 112162266153012) (lf 16107552912) (lf 16107552912)) (node (lf 16443400389) (lf 122609103372362) (lf 16443400389) (lf 16443400389)) (node (lf 1056879) (lf 828760194145517618) (lf 1056879) (lf 1056879))) (node (node (lf 9731956873) (lf 1080973871396290576) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136309) (lf 13422755904) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555735073) (lf 846751502910849032) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490077) (lf 891816087560699964) (lf 3490077) (lf 3490077))) (node (node (lf 12550627475) (lf 112160387563544) (lf 12550627475) (lf 12550627475)) (node (lf 103916332548252) (lf 123158993502304) (lf 103916332548252) (lf 103916332548252)) (node (lf 13282196222757368004648) (lf 882808885621522444) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195219)) (node (node (lf 1008894837687255184) (lf 8043744272225569259548) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127556839325832) (lf 1004396186532397094) (lf 127556839325832) (lf 127556839325832)) (node (lf 13724936101522781798452) (lf 134148203872276) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 112161125957648))) (node (node (node (lf 110510650499207) (lf 1008923975214694486) (lf 110510650499207) (lf 110510650499207)) (node (lf 8929043885775664726162) (lf 1135019268364009524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 127556167467100) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056383) (lf 97863783350322) (lf 2056383) (lf 2056383))) (node (node (lf 10182728842672787832836) (lf 9297861658262689251352) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279021593) (lf 123153356161088) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 101158828015628) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 103361341521980) (lf 3359023) (lf 3359023))) (node (node (lf 103364831715482) (lf 109961632088092) (lf 103364831715482) (lf 103364831715482)) (node (lf 565315) (lf 9298140915524447191126) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 1044943972181000204) (lf 15772246187) (lf 15772246187)) (lf 3408225)) (node (node (lf 127005875298439) (lf 13422297128) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634004080183119200394) (lf 1099000915765919782) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880247) (lf 7231952430489609371686) (lf 16577880247) (lf 16577880247)) (lf 819744752848519196)))) (node (node (node (node (lf 1106053) (lf 98966985769012) (lf 1106053) (lf 1106053)) (node (lf 837765199679471754) (lf 138552156323880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813078204559) (lf 122607895248952) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615675) (lf 1044926379995103270) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624500363) (lf 79169132494864) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460787) (lf 1008918478931623990) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608357357895706) (lf 74772696367112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050849) (lf 882806687940509752) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429905047) (lf 900819991233216536) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 117661166927958) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 958565) (lf 846770192460890124) (lf 958565) (lf 958565)) (node (lf 3440961) (lf 6174736464) (lf 3440961) (lf 3440961))) (node (node (lf 1826977) (lf 7600896313666168111132) (lf 1826977) (lf 1826977)) (node (lf 125907840311429) (lf 122609103093772) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856946281) (lf 134148204101644) (lf 62129856946281) (lf 62129856946281)) (lf 3178869))) (node (node (node (lf 106501) (lf 1135009371618508858) (lf 106501) (lf 106501)) (node (lf 11745452199) (lf 112161863499822) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668972421186) (lf 1004418178912763974) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 114852675792889672658419772) (lf 93464394596394) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745222791) (lf 819734305072136208) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 1135017069743407162) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 9002758780282980319240) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 101162318233656) (lf 3440913) (lf 3440913))) (node (node (lf 101165808427158) (lf 927851484602286104) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723839311925) (lf 113263388852302) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781959) (lf 1098976173398310924) (lf 16577781959) (lf 16577781959)) (lf 3162443)) (node (node (lf 2214797329) (lf 1008916278163537948) (lf 2214797329) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 122607492284436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443662515) (lf 103359462211604) (lf 16443662515) (lf 16443662515)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 138551887888451) (lf 13355835527) (lf 13355835527)) (node (lf 30240126951443) (lf 927851486481334324) (lf 30240126951443) (lf 30240126951443)) (node (lf 16376283332) (lf 122609640079442) (lf 16376283332) (lf 16376283332)) (node (lf 974959) (lf 846774592655032370) (lf 974959) (lf 974959))) (node (node (lf 3422724115) (lf 963882480107700240) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 119860458373184) (lf 31339772715033) (lf 31339772715033)) (node (lf 17181712606) (lf 891787500258377736) (lf 17181712606) (lf 17181712606)) (node (lf 3473695) (lf 103359999246396) (lf 3473695) (lf 3473695))) (node (node (lf 14698373275) (lf 927825094175735832) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 8043744299713359953998) (lf 532543) (lf 532543)) (node (lf 131957033582820) (lf 103359999082508) (lf 131957033582820) (lf 131957033582820)) (lf 3424599)) (node (node (lf 434217) (lf 112161863352360) (lf 434217) (lf 434217)) (node (lf 12175328513094792527882) (lf 1004410480183771174) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662517) (lf 134148203937812) (lf 16443662517) (lf 16443662517)) (lf 810737553325326360))) (node (node (node (lf 110511187370117) (lf 1008926176385433690) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825639475) (lf 8855446060660679245876) (lf 3825639475) (lf 3825639475)) (node (lf 999917328870719638) (lf 134148203995228) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1958111) (lf 1098976173398655026) (lf 1958111) (lf 1958111))) (node (node (lf 10182836931263069331460) (lf 109961363652632) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717040857240) (lf 113263389507662) (lf 101717040857240) (lf 101717040857240)) (node (lf 1892547) (lf 5368872972) (lf 1892547) (lf 1892547)) (node (lf 3277107) (lf 1098981670956924988) (lf 3277107) (lf 3277107))) (node (node (lf 12617752730) (lf 85769960357916) (lf 12617752730) (lf 12617752730)) (node (lf 1614019) (lf 1004413776705437704) (lf 1614019) (lf 1614019)) (node (lf 8389533805) (lf 1044946171204288524) (lf 8389533805) (lf 8389533805)) (lf 3514795)) (node (node (lf 1035927981061849222) (lf 131948912050216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758972100) (lf 93465736896554) (lf 13758972100) (lf 13758972100)) (node (lf 1112522164304265398) (lf 8560118003799113007142) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 927831143905607708)))) (node (node (node (node (lf 1138823) (lf 100066497396790) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 981902372551442472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 1004411581171810364) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599019) (lf 9003056034351061729318) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944059559941) (lf 963849490866176016) (lf 15944059559941) (lf 15944059559941)) (node (lf 134153036538034) (lf 1008906380142968886) (lf 134153036538034) (lf 134153036538034)) (node (lf 138003407790235) (lf 801715503818244104) (lf 138003407790235) (lf 138003407790235)) (node (lf 3187075) (lf 891813887463702584) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 819738703118647320) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 119860190183514) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 93463857414156) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 127550597431376) (lf 3547567) (lf 3547567))) (node (node (lf 1826971) (lf 9297996768450533867548) (lf 1826971) (lf 1826971)) (node (lf 12027736550504854511682) (lf 122609640030220) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13577380161132323242064) (lf 846774590507466772) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3252619))) (node (node (node (lf 565253) (lf 123156241842240) (lf 565253) (lf 565253)) (node (lf 16040452263) (lf 1080973873409556526) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 108858899685446) (lf 14698602707) (lf 14698602707)) (node (lf 141304224719037) (lf 93465736839210) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1187857) (lf 112159850233872) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 9298140900131284402234) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 801715505831755784) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 1098979471933538360) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1080973871933161496) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 1080981572004216918) (lf 4094074909) (lf 4094074909)) (node (lf 1908841) (lf 909828284765110284) (lf 1908841) (lf 1908841)) (lf 3490127)) (node (node (lf 6509830161) (lf 927853683893977116) (lf 6509830161) (lf 6509830161)) (node (lf 128106595147973) (lf 122609640030228) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846315699) (lf 1098981670956531732) (lf 16846315699) (lf 16846315699)) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 131955086876784) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 1080973873812209716) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106587207) (lf 6376095832) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105595) (lf 891810590002561074) (lf 2105595) (lf 2105595))) (node (node (lf 14161207443) (lf 112159850692624) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 138552156323904) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 1098953083654373384) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 1098981670956695612) (lf 3227941) (lf 3227941))) (node (node (lf 51129237069845) (lf 981868289704280088) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564859) (lf 9298122896727891165262) (lf 1564859) (lf 1564859)) (node (lf 131957033566408) (lf 1098981670956531724) (lf 131957033566408) (lf 131957033566408)) (lf 3227993)) (node (node (lf 30239724216359) (lf 112162266054696) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813212455051) (lf 122606687289382) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443547829) (lf 127550597431316) (lf 16443547829) (lf 16443547829)) (lf 112160387129368))) (node (node (node (lf 900799099506311300) (lf 684626310882066448) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987412501) (lf 927841584031465526) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769431) (lf 134148204101727) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105473) (lf 7231970454783723536440) (lf 2105473) (lf 2105473))) (node (node (lf 3691192343) (lf 1008889885857480728) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 131955087179888) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990851) (lf 134148203380748) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 107759388000324) (lf 3359031) (lf 3359031))) (node (node (lf 270351) (lf 810733699129049116) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 1098953083654496264) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 5906235404) (lf 7449731119) (lf 7449731119)) (lf 3309923)) (node (node (lf 57728185999399) (lf 117661166649384) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 1004411580500721714) (lf 1695823) (lf 1695823)) (node (lf 66528305946681) (lf 846767995585265702) (lf 66528305946681) (lf 66528305946681)) (lf 100066497314856)))) (node (node (node (node (lf 1335435) (lf 981884785264377910) (lf 1335435) (lf 1335435)) (node (lf 7315218445) (lf 119854821228584) (lf 7315218445) (lf 7315218445)) (node (lf 53331750412305) (lf 105015977803836) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315707) (lf 828755796099006506) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301739535) (lf 1134986279256391696) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 1008908577555349562) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331803290) (lf 6272640657369000624136) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326211) (lf 101160975990840) (lf 3326211) (lf 3326211))) (node (node (lf 84626873552489231146975240) (lf 109961363849240) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 1135030264822464608) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 93465736462348) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 127550328897624) (lf 3260741) (lf 3260741))) (node (node (lf 1564815) (lf 1008892084880932892) (lf 1564815) (lf 1564815)) (node (lf 118211393167559) (lf 14966030348) (lf 118211393167559) (lf 118211393167559)) (node (lf 140753663541480) (lf 1044932977064558612) (lf 140753663541480) (lf 140753663541480)) (lf 3473785))) (node (node (node (lf 2617319431) (lf 113263120769102) (lf 2617319431) (lf 2617319431)) (node (lf 1425552) (lf 1008918478394753070) (lf 1425552) (lf 1425552)) (node (lf 14698569875) (lf 122609103142986) (lf 14698569875) (lf 14698569875)) (node (lf 140754468946108) (lf 6936804531906789441586) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10035389073414974177288) (lf 927851484065415184) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 113263120072768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 828737104132898824) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 882808888305942588) (lf 3375385) (lf 3375385))) (node (node (lf 10537361555) (lf 963882480644571160) (lf 10537361555) (lf 10537361555)) (node (lf 103916399665309) (lf 1080983771027472474) (lf 103916399665309) (lf 103916399665309)) (node (lf 66527500738601) (lf 101161244229644) (lf 66527500738601) (lf 66527500738601)) (lf 3260753)) (node (node (lf 15100813469) (lf 1080976071224852508) (lf 15100813469) (lf 15100813469)) (node (lf 127556839325892) (lf 7248535572) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727597867123) (lf 1044946171204288532) (lf 68727597867123) (lf 68727597867123)) (lf 810737552788455440))) (node (node (node (lf 9740061023700435124228) (lf 1008919579315667022) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816619585683) (lf 963882482523619380) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151174) (lf 7248535640) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105535) (lf 1098976173398556722) (lf 2105535) (lf 2105535))) (node (node (lf 945853788618670227) (lf 918820096091324440) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 66524279119897) (lf 981902372551442496) (lf 66524279119897) (lf 66524279119897)) (node (lf 942187) (lf 1044909887589253128) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 1044938474623008828) (lf 3162407) (lf 3162407))) (node (node (lf 51131384569877) (lf 1080947481506611224) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 9298140911126400680014) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943819) (lf 107759387836428) (lf 16040943819) (lf 16040943819)) (lf 3539291)) (node (node (lf 10847144907794660253702) (lf 112162400288808) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120410416439435) (lf 105014501408806) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121147479) (lf 8560054953404329705510) (lf 8121147479) (lf 8121147479)) (lf 1008895936929988632))) (node (node (node (lf 1138699) (lf 918817896531165200) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 927851486615552054) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248956297302) (lf 765686706262343688) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8658067521) (lf 846777890921480248) (lf 8658067521) (lf 8658067521))) (node (node (lf 10268893331) (lf 918829991696121880) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648923) (lf 981897981886939214) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315726437) (lf 882796790993436684) (lf 7315726437) (lf 7315726437)) (node (lf 3522871) (lf 108858899562566) (lf 3522871) (lf 3522871))) (node (node (lf 221199) (lf 8264952078723155656732) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 122606955347980) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194287) (lf 134148203872268) (lf 16175194287) (lf 16175194287)) (lf 3309929)) (node (node (lf 7046766601) (lf 13422755880) (lf 7046766601) (lf 7046766601)) (node (lf 61028331806791) (lf 105015306584114) (lf 61028331806791) (lf 61028331806791)) (node (lf 113643749955258445950812216) (lf 882796791798988838) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 119857706909736))))))
set_option maxRecDepth 524288 in
private def p29086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fce1ab8ff280fb12ec03e44d589721352269c4b909a53f5e3318fd69fab07247ea4fb9897a3ee253dc1cb14f53f461ab8fd09f3314cc7cc4fab836e3eaa80dc68b1f0d3e762dc8f9c9ec70d9c7b15019837e3d427c1c3511f053dd61b48f749f1f12ec7c746df86ae1b7a11dc35b0475106e25f841a841f072c10742138396084a108c1cb04210e4e1b78392893312ec24c43eb86e60faa1f2c37307c90f8e1b983e2882b12fc20a4413897e104a20cc4bf08310ae61ac82b8857b0d6415e42bf86b20afa18bc357062d0c461ab8310861f0d5c18741ef839207ba0f5c1c903d508560e5821484cf0734133444586ea11120f4c1c903d10ece1b883b288eb12f423a4473897a11ca238c4bd08e10ade1ac82b685770d6415d426b839a09aa132c1cd04c909a60e68268842f072c10b43b586e20ed21d8c37107610eb61b883ac875f0dc41d743e786e60f9a1f4c37307d111b625e846c88df12f423750178afa3cfa250c4bb0941127625d849c893712ec24d449f8976127a726c3731c99134625c84d0899f12e42674ffd86e23ff27e1c1cb1f853d7e25e8f5e82e307340b84f6786b23d9a783c1c91e0d405628985d8a0271da4360c79d0d813ec60768fb107014046289854f201f13b42ec46e58f3a1b927f1c1051fc604b23a8c76f0ea11bee3ce86faa01b190c128500b806a40262e2900787021c843c95005819e0dfa801c231010e084a800c6bb0f253ffe024805507893ff602a8533076902be05780ab00453fee258868b0991243e7fd890f11de0b2c4ee490f85c2243a7fdc91f14e60b3c4f34ff9820a3f927fbc14d0146068a364c7170d913f6e0dc8fda9feb01c47e64ff38c360c427f8c2090621133625884cc9fdf14a42a94fed8af615e427d49db86b2040c15b490d8ed21e6e3ce879a91d724344ed88ed059a23aa4edc2e505a6276a486c2e705a20b8c4864feb8a52153a7f4c22f0421278632c86610c710dfe1b3803501d63ec41bf491793c2245a7f3c37506de113a7f2c4bd0bd20e942394fe3897a3d047ea85e908e53f860e1812e9fbf24e402e88c89fbb1a347bf8fd309f53f6e258868b09923e2c79e4a7b86e6159c27d431386ae0c4a269c1c309a5278653d82e10596278253dc9f1059e29ea48bc91711f60b244954fd9803201ca7ebc65b0c7d3f5602481ee9fa714c429686749fa3186c1894f7f8d1a3dfa487c90f0592247a7e7c77f0d4f1d943534fcd838204ca7e5c2bd0206042c03c4d739ad635cc1fc8d7e9f93072429481ea9f8f0274116431586ae0c527e2c3570c360c527e1c567011e08527e0c5030a8d3efe2c3858309f5135634884d49f7b22f404c89a69f7711ec23c8b1c9f7304142384fb7830e064409647218eca1c8235dc7650d753ed62ce859b0ce93ece17385c49f631c8c35ec7090d793ebe27584ed0c4d3d062998f4086c719f41a781b906660d8a7d6c67f06c13eae25886870846132a1bec3670a120df27d4c6eb0d6d3e9e1b884bf097a0ed27d2c11901d51bae3d286ea9f4715bc5a44fa183823e7e05480ca826b07ec0f98de6826304c40c481349f3b037422242a186a60a827c3c34f1f0d00b6016837c9f370dc402780b307693e661528f40919b108c20e88cc9f2f1c2c373c7b30dcd3e560c6819f01951b163d686c49eaf11f47ab46158c2e185427d458b8abe162a0f6c1c903d93d060e48f409f27158c1f383e3003e187427d4f918a26153a20bc4bf0166105a7c7c61d087a12727c6c4b103723e1c2658f8b8e261db63b7876c9f130d4c1648f8783720d927c2c1c102593e0e309813d05f13e061ab86231eff15e433a4f7d89760d5c312867482e316e406e826682df05bc0c381709ef709dc06780ec9ef30b841678a749eef14140e94f758a42010c1ce44ef811613c427784eb042e051c0114f7380be3dc636a86a58f4e1a927b7c61b0ce93db634686388e9b1d343d986be86f30d9c1bc4f6b8c56171a1c0c36707013da60dd812e8f071e5c3c1469d8d3a1e442e34f678bda043c15d472f8e5e1e9438c4f659d5e089469e4f638a1a00d41c04f6181a203b27afc5ed021e11c27aec0ed1eb71b6435cc7850d713d6607c85df024a180c361876f0f413d5e1a980f70bc20a8c30186f70f661e6203ec619093901ee03e800f00f53d4625c84d49e970dcc7a54f078a520aac02881ee88073c1c1fe84031dfd3c1e78384011df53d2e2b3808f07cd1b7e31183108c871bac3d2878e8c833d4436f44178b12105a003c6410cae190a001c00700063d2a7aac5a304a11b8e25f84168d431a8437147258f4a1cba34bc6970e493d4e3928f518f4a1dea7a7c7270e613d3608281a28e931a743a44001800e00043bec51d07351a6634c877c8ddf1a7437747278d321c9a7a5c55b079d1b863d386e09e931e9436f476b8ed61ac63c486b0821b042408680229e8f042c08380229e8b040407f80229e8718640a2849c9e8301540f74f3f89760f4c20b4f3d869e0d8a79dc09901790b0e79d82d905860b544f04f3b9e7629ec16289f09e770b1c16e89da9e7306240c8816c9e6f251c5a38479167139360a0814507d138fe7268e3f04fa09bc72a4e4d84f2393271fce3f1c9b0a0c1388e4c9c7f38fc13a8e869e6b2bd421188bc9e67197c32e804d00a2068a1bdc36706f53cc60158033005e31ea797c1b906c1) (ReplayFast.packedGroup 6 0x11dc23c8938a253177c2ff512788fa3cda892c0db01ae068a891c43708d944864a484a911bd447e0a1833f02cd44760d8832f0cfe0b5c1b0511b86ae050c0d150c5816215f4862511982860c5288bc38d07e943ce0dd90f302594456343856f0c1a128c31950d78426160486b51138b1202cc20c50f181fa43c2888c31b040a3462817c42316390bee0dc82050636184c09e902f05f61c0c386422b9f2e08aa7e2c3431f89443e0dc902e891f184c247510d963a232420f8b048aaf155c46b510b82863f422abcb4708462d2a2aac55509c6155a37ec0fd0bc6061437e82a0a21310dc23851078d82047a882c03f03c1440e2b28214a2032d1c25489c0a1ff041c15b50fd827e05a287dc24d1f0543e60878472a1ef041423947678ece18c287ac4370cc212721b9c37506e6126a879c191208543c62f182a0a1df0f4c87550ed8292068a875c6570cb643a624f90e783261b8a3d7c7af02c943960828f6aa1c7064c24f50e1886e3d7a86fc6990e3543767d28072998f331c0f98df6a1b70cc485d50d98d821c3c1b250d78ace1b8a86ac68f099d434e34884cea1a30f4c26884cf030e195c24f50cf87a641a2866c709027618340c284590919432e7a083c6a19305140b650c7838a13423b4c47901f21334230874f0ed143161d184189c4f087471350c38d1a18fa860ccd303ea329285fc1bf09a942f6818901aa1773cf40b290b98d8e1c4a85bc09f018142d60ae8daea10342041c050b3827e059a858c1e304be008a857c5b30bdd424e09c9092a15b04fc0a08022a1270ca484950ab81ee04927e2c1431f8942a632c86610c7d429e2f28674a14b16cc33a50a38aee08aa850c547213f1a6436a509d8e261db4266509b886e12743308470a1331a3c7a85053866a414a84bc66904754256254867d099541f619a907ca127183c17d4f4d897a3d32848c67f211f3cf4319908d8f221c32845c3830791422680b83d3016202b424d843f0045421e3479018a10b1864822c145208940ae0dc902aa02713348098124880f0f2c20350838d1e3fda840c6dd0e451dae3b584cca0ff0d843618124a0fb06ac2549076a0f710dc25050798bc603f42325077884640aa83ac103057540962b99024a0e73cf481880c08f5f1b243d750719c62345e1128d169a3304f430982fa94cb34641128e3694b329948198a58a0df172c31c506d87060f02835c1bd1f25123e09e848ea0d30e0c1f8506783160664096506582060af2831c52920bd41861e983eca0bf01240f6505d9f860fca82dc6911fed41662bf859ea0af14a40f6505581f20492829c67f1e7941460a2849ea09f0e0c229504d8a660eca825c1930195412609d84a70c1a123a823c1bf09a141161e9849e9f4301c47d05043837605a2820c3d3082d40fe1e9903d829e189424f503b873e10643348472a07306b42655037835640d63448f3ca0670e0c1fa50318d661c4a7a1c4bd086e3d0a817c68b1e7940b62e88638a0571a2c8138f3ca05304c408182eaa04f3e2c2655025813e101a811c5130aa516663c38598a0431c543c6501f8d2a1c627fbc1c51ea11b0e36187128f173e9403b473589961db43c546ab8e6a1aaa7f8c57704593fa62948fd48d6b030c35a85989fc71d2438f4fdd8c1a12327e5c58d04913f1e0cc81328ecf1e443b34fad820604ba7d2c045008e068a7c9c14502d11ad635a878c9f1b15f420c4f89802e01ca7bfc1bb02593dee2be859e9ed70e7c2394f59813e030a7abc4a909913cee06e85b904d13cbe0e48fdc922f07247f148eb86b23f2a3dcc47b1eb11ede0148fa48a0f141c7b547b5869e3e323d9c2d31ead1ec60d48f3a8f5b12ec7fb47ab86b63fc23d3c6171efd1e960e48fe88f3b0d547e3479791d6245a3c4c34f1f5900b61b3802c8efb0da43be476f8d163e223b2c3731f251d7601a8f7a86cb0d3c1b2422b86aa08aa265c4b109950e5e1b48396873b0da41ce42a386a60a8a116c35504590f3e1b583ce853f0d4c14f42f786a20bda38bc34f1e5d0d861a7836086bf0d3c1af435d869e0d72219c03506f50db61b6843287330da41cc439b86d20e6a217c36d085d10c61b68430891712cc245448f8966123a203c4b7080d1c5638b87148e0f1c5c38346ff8e2e1bfa35ac7170d6906163b781848d8f1dbc36347378ede1cda384c76f0eb91ace3b786b28d871dbc361400d8e12003236ec7090db91aa638486a88de71c2437947418eca1d023a5c7650e951e1e3c487868dd31e24374474f8f3a1d3a3c8c7ad0f551d6e3d6875a8e071eb438147758f661dd234fc7b30d3d1cd63d987348e031ecc38046f78f661bda3c2c7850f211d8e3c287628eb31e143ac47618f2e1d8239ec7970e791cce3cb87328eab1e9c3aa473b8f4e1cea3b9c7a50ee51a563d286948e8b1e943a246558f7219523bcc7b50ca91dde3db86548eeb1ec432a44e18eea13823b9c77309c11b463bc84e08d9f1ddc27041858da20612366c6cf03091b2e36681848d3f1b2c0c2400d8d3e003234dc69b00191a5634a800ca03b0fd41f442f986a20be217dc35105f512462598490891b12cc246445f896a117a231c4b508c5119e25a846688c312d42304465896a1192202c4b70809102e25b840a881312dc20443cd86d60f321e8c36b07a110d61b68434899312c426450038396400a7fdc1b91ff5)) (q (ReplayFast.packedGroup 6 0x1f8c5bc4953806e40223f1c51f0a3a2f2c90685fb033a12f40c784bb097e046c09787e312a60344067921f1f3a48865fb8ffd1791254e0ce818f025e147428f920d1796046c2fd84b9097a254c49c84d706fe2f3c1c18f36a43f12f425f8bd51ffa30ba90ecfa7007a01825b5c4bd097e2db47fe8b6aa2d7147428f916b2419302615282ea979712f425f8c091ffa2f2a5c6c4bd097e2e3290dcf490d45401e2e38037200d3dc601f8f7094d712e425e8909921229ac485490988ee11f44844b8f854a09925bccc7316f12dfe5bf91fb171d486616b9217824248563618360988f311c2428c52a427147c28e920c97e347ec112821b17e1481e1fc9206a423147c01f81f903bd2ece0dc868b06ca3e2c7fd4bad897a12fc28f851d175a3ff45d9520f938212945a34c2d9366129458e4c21984217d42f98c0e984331942fd8c1296df2dbc8ff8c2c8ed7107c04f81b70ed6030a5e7c4bd097e147c28e8bcf1ffa3082906c4bd097e2f5c7fe8c30987b012403c4be7897a12fc5f38ffd187930ce25e84bf0a3e14745ec8ffd186531ce1128bc097472e8c1128c729fb3004c7ec47778f361dda905cb0b241310745865207808614841cd4f618b4225647b0473388fa2d5234dc69b0e6646ba3dcc2e70f7148160258fa6a3ff12f425f91fea407298c4bd84a514c148068f58448a3ff012c1dc83aea34f469c39151fd806a0e0439186bd04e603aa8fdc4bb097e47e6047856707d547de2d78268a3eb167c473500f89c6403a8f9d143163947c620e89448c8f102432384caa3df423431751ed85fa0d228f5c4bd0976475a8f4c2fd068d4006252894092bb033c2d1850f006603ac4acd0010b8d255e0c781970976255c25288e512ab0d140b548e1897212ec470818f032e05a2470c8e112ba2554254895892bb1294253895ca147028485151e7897a12ec59984a3167547962ea8638a3c716f431c475589021d5438d51e19616107c57e4f878d163e1c115c0a10aee08aa8efc6890ae606d421085998b320d928eec68906bd16662cc8710a3b706e4345860d09460cbc8b191d9a11a18c289bc4b9097a11f489b4a6b88f629aa8ebc3751f39475614d8250a3a70a1c0e94b8d971a3ff45be51d180960eba8a0c625029e0c52847c67f0c1a423a826c05520993f461a08fd091cf45044d448e191c2239c4714f6f8d1a3dba8e7c0cf0b4609dc0758fa904a5437e86f8544a097061c82551778a0245da8e6c2f50429472e02181dea39308bc0f647038e060be265ac21b1969325e13a8287192d471e29383b0a38b13cc10a51c385fa3f0a8e0c66309311d2e3a586f0a37f19a42cf51bd8be611fa8ddc619093146e611791b7842613ac0f651b58ace0fa28d9c22f042546c617e8268a35f020c2ad83ce886b10d4395877ca35b0a940f751058a3e44128d5c51d0a8d46a61528266a34f1af407545d38ba618ea897c5ed225d46961d683b500960f22643c02f0056321a370c6e10da9468e1ac82eaa343143c2d181d304a21bac369519fa0a61a7c38550bb835642ea8cec0d30b4e10d255bc7150f451bce55b8ab9094a265a368c2530de61b428cdc6850bfe46663d1871506c9465e3428364a32b17541a551938d2a1ada8c8c465072a10628b3c5f50b892dee338865f16f6459a7a7c51d0b261512001c05f1f9e1512000c3f900063d3c000518f8a3a15128c6c35b047d462e0208060a31313cc2ec5081806e42040e9518786ae0d6c10bc567011e085a8bdd09f0a89449e79b8b35224e24fa5bdd17b16f546160078392a307251c8bfd17f15213cde22a8f3708ee11ec4a1517f85960b4c56a47498a0209dc8bf472b8e921caa850c50521423dda8c0c4b70142061243dc87b059a21f27adc0cf04e63d6a8bfc5a322ed45f63338195088e12728bdc35906b63f2285cd0b902c5157628e839687a3012c1d94085810a15741e8517988ee2c5a8bbc5f30b89459e1ad9166a2eb0d5c1ac917381ba16e41355171877a45be01c83929f67168c067916f04a21bc437586bb0f1e3ecc075516f859e0b4407590010b8945b62d78264a2d717cc52c4f5b81d63d6c7bb5169806603ac7ad81d29f8314747e0437b806e0dea5efc5a701a60db25bdcbdf044a2dea8b3c59f048106360cd818d0259459602481e8a29311ec8a45163865e1e22852c68920e706d483948bfa14a22fc5808421118922fe211841d117d42964638b03083e2c6a2dbc5b7214918ce3078632a2c336941438ea684bb097406f85ad0529457e2e585d11f7d45760c586e2a2b706442505159820a04b23b3c4a30c1a19f40d6909506761d9a0b6c1bd02d93dc60308f7103a5455e0a786250939028e05180a5004504fe0a0813f22ab01ac0328022a2a7070c84c51518f62453e8188364a29b04e430782f8a29717ac15f50b7836e107c85b45e38bc603f4151514981f2177c23151479e8e008c12b82baa28b330c08c8daaa2872c8420e8b04a28310744d8493188fa11dc2368930a27f0b4c07b85e105453e8e7d18b44a27b150475c513ba2763ae42fb8f2ca27717cc2fd8ebaa27324d489bcfbb161544d60af816119e11e862ef91290f421db43a884cd02ea118a899c25720e944c68988477162e128c5925131935612a4588512f821e11d2809c1b32025239e25188e6a25b06cc092512ba2562c3c23e8930a257) (ReplayFast.packedGroup 6 0x1f7226bc50509ad23d601988f48a7709dc29d4f6f86ae3dba8c0c03107013d3e27f8f4ea2e30d548c05077836e41da3d9c6830f6545361989036a20b07e48824c87806e321a864c3292299414e0d59052837f06fc8645095835a42523d5c6230f551c5e3458716a2d702a47c64bdd8d722f7287cd0f922d620bc18e87f2a2d70c7c19a87e8a1f3209c41d83290fd543b60e681cb21b70d24806c34d02860c5a805ca03083e2822804c3d7015a10527e0c5ed21f13eee29185250ce93e9e29491c89f3b14548b84f618bc20a827aec4371e6d230e58988c3083e2bfa79bc145093939ce1f583ec9cbf014c1d74e59832237660c481689b7b157c1f54d998a560ec2639c04f034531b62118af6880b027c20f840498b30a041388d9c814b06f405281a283bf147c0ef4c39987209cc1438e5e9873371c13a8d9a986730cc13a82731b7930ce6cc82871cb1307660e8e73050e367a60ec27504e6376260bc197032a302e2db8268980306c40904bfb83920dc429986148fbb129426447db8fb61f7427d4bed9e6e2cd423e893e971b11dc5c6486990d211e44384289849a0a222c0c58109f52fa60d6868b21b51ed634587b497cf15bc33d859697b3027c210857308112f4e32d86630c712f460e087ad22aa12ec8764bcf837a3e7a5cfc2cd0596256a5c6c68322511f8e3b887152035137625c84bb162626b42548b1881c7063c0cb84bb01c6111c26e8b9d189e31cc0b48c5902ba1f8c5c68c4323f62fb410f8c60971b12144dd47e398e631640ae85370fc6312a26ec4dd16db2e7c1128c6c89bb137407184b9097a063c0cb8b6d08ae2e340b48bad166a2f2e25e84bb094a2cca5d6c4bd13712e3622b84bd031e065c5d6816917192eb622b84b9097a12ec1c18b09094a2c2a5c6c38313552db60718447172e08946294b6989462522498c3831611038e0718b788a87115c5ef40e396d2140c26e86b9072a14dc01a83810e461af436e8543171a0efc5d691eb0b5e24c406680d116da038c7bb81fd18160a945e3c28d04cd24c6281803507021c6c34c86b909ba0e541bf826d1262073c7e04931a3d6067425c818f0cd624c25d6c54316d2140c01a83810e461af45e3837f178e09cc5d64bc7819a2dac5c54bad81ce30040ae8b80971b150c5b48503171a2df45fe4b8d8a861ae45b4850323d6313c068837f04da09ec6048c0e92633024097893112692e2e06880cf17f52df606791fc96db03bc073826d019a033c5b58bfb0b5e099c13d82a518152dae25e84bb161f16b4222454396d2140c01a83810e361a645878b6b022202042a1854505ce303c4708b9d044230725b5cb0f1896164c6304b0f89ba0e5425c8537161e0efc7dd4b0f89ba0e5425c84bd0a6e2c3c1df8b0a961f12f429b847d161e0e541df4b69971608946134a6b8b5e17624abc0331eba074a4a9c22f05fa417c275821091eb09ec0e948e185220bca35cc6b917ad1f8e337865d097212fc1c191f5135d1ae63f186b916f11f8e5be8c7309ba0e5429b83bf17b212e40c7819716fa05a40ae8bd309860e0c4de46b9897212f40c7819709762f645be816902ba26ac4d789ad08ee30b229dc0cf0b4640343a44285850a14ea35bc8f508ee23ea26ecb8d09ba089461c44dd897e12f47fe8b8d044a2f8a1b6cbe9043a30e2099c6eb0ee6094c2ac91cc8103146c28f851d01022dac9028b790a3e14740408b6b06da146c5e8827304f61f8c35c8bca810307fc28f851d01021f8c1b6827316f10206909805906da09b428e851f0a36067425e818f097e14dc0408bcb0266047435b85fb12722f9c2d784dd1ffa0f141c1894689bb06743358bd1057a3e9c00c82668103484c02c851d0a3e06740c78b79023204b40408be70be623ea040cb7906da16bc140851f0a3a47ac90f8b7901a2484c08c802906da09b426e851b097a12fc4708ffd1f4e48745e6803d00321a8c5c6869504d2020417e8bc691c32f441528267003246b23f1c4bd097e488235bc27d06db147428f836d241918b601c8c3c8a77057c3168f6089af07fc0e9436d8a3a147c1b68be70a76135c5e7453b8a76147428f836d17ce17cc8b587e30a361adc25c895b1866255c47046b7833a063c09682e923fe3f545e8453b86da1f8c28e851f0a361adc5bc81190a76113c5b591ff17a21ae602491ac89af17cc26b84db12a51ade25e84bb06ea3e745bc853b8a3a147c1b68be70be6135c26d85c50f1e1bac28d811916d614ec5e791ff17a22fdc7ea80cf23a914ee2f984d709b6402a1b6c51d0a3e135c26d851b097a12ec1b6921f06ea3e7422385ad175a2f3c2228035019a00641c0837f1f4e1c6408c8bd116da2fdc3758b6886db14ec1b6811114d629621b6c36d0d72147c28e8b6b09ae00ac0ff81d30db61aec353806100161ada35cc7e30a3a147c26d851b23fe2f447ea8049235a0a6c5fb80d304a21bc435d86b796f203ae01980ea8a770db43f1851d0a3e135c26d851b051a0a445d6803301a214ec07586b70d721bac36c81d303fe2dac8ff8bd117ee2da68ea8fd48a7704645b591ff182e08845c6436d8fc6147428f84d709b612e425e84bf179e2eb4068803506fe0e0438c87230e8a1af41b680ed08f211ec29d82910baa2da419e8c171ffa2f3229dc66f0cba12e429b92230a764022911c4b913b140262cf8a6e8fc7))) (q (q (ReplayFast.packedGroup 6 0x27ec23e88ee9bbf07fc0f98ddea63b07fc0f98e0898ff087463f4913859a244a98dc21d19f138ee10d8e3a996b32d46495319807e3dca532c21d14c94c5e01f93158a163dce0158f7303a54c4e71582191d7d39ae0e68e6aa59f142c0e940638056018a54fca9f133d262e4c58999064a2a62471c8e3259d4c4649080f915992a7e1928a9e93170cc418d898a94ef0b4c53b530f9dc208946a748e5844a3ae246dc8db11c94b560d882e526154b3e96a92cea61b08946a94e299aaa086c71446018d0a18041b24b9f8cb63fda54bc3251535264e198831b1325236e17288da922b2e7c54b82e512292afe5618abf15894c2e344836495c32b8423d8926952b177c54a5309883a2bba983c2cd05ca2442982c0cf23414c0e3448596957f107455f530183721a2c2668f8b221d2646198831b13214bfe3448594a5fb1a242ca902120694bee57f841d162944460c48199019528d65558b13222228d255cc47d1259117e2ef845e91c74b540d881ab11c50c7618e831f066a264218ecab9063a272296cc0dd089d2aee306813b094e1232472c9870596239254bcb9f152d272e96c8b4a932b272c18f83351329272e4e5831d15754be632d8f50a52b181494a490d8d0611dc4868b8c8e0f06440cc80911e891be637c8f608dff0d442f082c7049a195437f870725ef3d8417cc17d05f14bd60a29042a45b107c55f4601956e180290bcab72459441e02c910683c3010c0f04f578cf211f47ab470388f6485a37cc7030df14bce35e8780a5571a1495552f18c8a44aa956d2ad15ad4bbe2e08679036a0b648b192ed956e44a2975c2811b8d3a9e75185f31d4d3c5674f8f150bea3c42974c1b9099939ae7358022a573095495c8312a4a7494c7a848af8bc20b3491b48a988462b4a43dc8af10f60b9416988a8915f22ec44182cb115d4a5e33492970b014b9e79d844aa0df198c32d906e91b7237416688daa55719e4574525fa55624d2735c6710cde035492f4dd19ba209cc73543618d0a0d82972c99f153e0ca457452e3894a2b3a970d2e113860c7c4c652e19ff60c745595101a2022d3296fc52b07694b762d78266a5b702a420a4ae58d061a1457252d9883a2cba91bc685246d48e63429238a5af2b1459082e5126d4b560dc81ad03662372529ca5b14aa128c52952d3a3ae1132968cfc1225544e629583aca25744ac89c4645a51e1912967c927034e267a90bc0f9242d4a362d7928c946711dc51952cd88ee2bc2965cad315a210745654a958bc22a52964c4a716794b1e2e88bd2a58b157c1f3500ba016224a961c04f07614b061a58292a57f158410952bd8116068a95dcb2108ee2c3295cc19105754a36946844ea4cf175493352b7821e4a3415f52b583260c5a959c01707614ac62518a60a55f158410847518ea21c4a956c4a7159d4aae20e892ea41b0cfc12d920ca34b46941df52a98a461542943c2e9250d4a9e0db841f09994a7e16b8a589e5f19c4331866f0cd23fb479781cb039a4a7a952c2bb0572042c0f6529fa53e0afa951c43908e14a860c8807ca53f064418b529d887a0f4c24c529b8baa2f4a3bcc1c9039a0ae23adc75b0ef14a66291854ea52f0e7c94245818b0a160294ad28f09f54a4e16b9216a52310f479b5217836203941969216a51f0dd41b8846ca51b07341ba85b909f54a2e166921aa5133d7c178528784b241d2322c10d08e5181621c8fb88c0318143228600a50b10e4236528388723d7a940c1c309a9221e0d68886a4ff0414884527d810e084a93dc74d225941fe07c907ea4f303444ab527785fa084251dca3f083e28ea05ac01d003202d293ac2551ecd49ce08782bea017130480552718d0628a2937c479143549b60258414a4d7061c24e5231a4622c6a7fdc4a9066a3fea7e8c2551fa149a607b8f60a49f0cac84e50278d16409c38b44658bbe119235fd24f0d7d499e1a2863ca4cb14748504fcf80823f3c8c75263870e14662eb8518a4c3175c1c58518a42b06c4072832d242a048a92fc0d90345497601b802f1abd496e08782bca4b300dc0e95257805600bc6495255868618fa8e5c5212395494e0c48472a4a306247a8524f8dee0a8a926cdcb04e63992919c0d9246532ee0d583350f1132763ad870c992f325c64e82731975174e17e8294824f198c32d85d28247049c0ba8122a49724b455e82e515f1492617e834a91371a1483f489591362254923c41d113124a61738928a48b01440f751b1851e46c283fc1b120fd490e79d82bea48315bc57d523f969611dc59b523d829e0c5a91dc05503d9488e02892228c83147c90886410a8948e60d8923786c248d655b8602a4670bfc134523188fa2c82917c437089148b633c85c10bfd48ae10992298022005c03c52278092011c15f52258d0606cc23e84cca4470aac0f7522188f6415284ec1b92139487e18182149ff73fec7c58716a13b1a2c84e87169f9f3f3c02f4f298bea3ca290ed1250889486e2f08602a4270eec02591c6921b2434266520d82860c4a8c9d19301d9481606a8266a3ff486c02f51fd80960ec28fac5a3019e094a8ead0df0701077614d81dc9eab033c7aa51cd802e084a8e4c08b042545460da91509f6709fc7d946fd896a1bf23d0c4770f4142c60e690b0a2cf14048b351a184ea46827adc0331eb53eb61748fac982f036460b47dd835a) (ReplayFast.packedGroup 6 0x11fc61484b7096210942c693c518ea1d561de855488ff2f0c25b84b509621d5463184330e3e1c6c3ac873b08fe109463b86530ca2192429b85fd0f3e1e1c5d482250b291d565e18c63096a12c4219811b0ea931de63b8c74879b020c1e64c6f896612c43b18c6f02ba12b2218c4b3096a03442184399876e0e629e2c4b709624f129e5c6911ef50e6661d804107314f26088848118c54f1e25b84b5007a012c1cc8c3aa76312dc25893b0a78b109463bc59318ed4f0e2d38250a78301947e650278372409a9dfc8bd15ea107c5774217a55e085c37147b9835e01743dc51b5811e46d29dbc055276d45768ae84d0a77b070c26853bb868a001a9dcc65b08314ede29983b0a76b17a42395103860a440a9d9c4eb09ca154a132c5b704c916c62da85b10ce94ec61bd871d08494ebe29481eea75b24b445e805d13e54eae215871d8e7a1c722d4c5ab0b5219d2976c1b50d0a4bb41b253a983520cf404c8164a53b187494e4ff18c360c5a607c3331e7930360da831b1e791b0e0508ff08b4b303c60681a28b2315dc0eb879c886b1a2c0dc83650e1e1e6c2ef86030e261db426680f90d860b942ef868b037212c41a7841d0b222ecc1b2870f0e161b043a78775180211948a485a5090e034402084348d870b943614f538e1e1c4c3a7876d08ca4a9c8c78f530ef94e7e170939ea74306d49d053a78bbe11ec30153a5873e3dac9d1c19908314e868a780c2a73f0174361d12d0d86406a232c0f908f61192244c6870911466634182d923322e32758c39f222512260db84230999118e172901a86ab15dc1aa84b30e1e1c4c385874f22e21dd424484629c9b1a342be916b1d6239342cf83f50a4e408e28a85529c9b15f4346859f015245ac758857d0dc61a342939023037a05a431c86171c993ac6054916b0afa1a340de859f0776032a722ce4504ea3ac29cec33f2231485616b9214a73714bc33a5399839208ea9cbd097057d2c3e2298b0f08954e5602783ae8c0306d479e40c1a29e030227bc1b50c01097627b84f904ba008a9c9d393148a0ccc52d539386560ce4564539186ea112a9c7c077008a012c20c50a58842429291ac21504751be61d9804f0dc51736025807685f30b8c2e64175a46a0d920b9c17502e61be2150c70f0e161bec38082f905414e3633186570b3d4e2e2a4854b0c29490e0878fc11ebe442c92153898baa001a972c10305e508ae115910e81df038c5d140e9838204ba002c0ef000a03a218ec31d25c94e1e51384a712d94d1e0e0813f02cd4aae082812ea5471a0c95552918bca4a8a572c68115c949a61699268a50b179494244d78056135a943c5e7250d496e30e9290a41b187c90646058bca181291dc5ed24b5442e299923aa19b0d0c8855089896643321b9c37321112a262c4857d0481277e4ef934715122b529a3c2c905c62a42544c2d114e929ce9a38a8905a20b8c5394deb9d5a07d46f54a8995120b2456353858a824e0e58d8b15094a26c29bec1fd03e2383a9bcd37d16953306660938326f22b529c1c2e305ce24826f4cea303ea37a29c0d3691c414dfe0a2816ca6fb2d1423e8944a6f734e410d8e1ca41f483c5a04ded9bda07d4759537985c2251a9bbc013003201e2966d2cd15f14dd63ed88690fc11f6e3ed87df08f6219a3edc47d08ee1f6a9b9d3691c5141c668b9071043635f29b8cf2503ea3842688c225043a34429b7c6e50e1d4da61119368a6db157c1f1536b844a087468e4e3b9c76362a9b4c225043a343a9b3c1f51af54d962c9930ca6c737ec0fa8eeaa6c3175414b52b7a56e3d7a966d2cd15e94d7e00a801b00f13af675e935726954d760258d98a6b704a40d14a19944a286423d88f69c5f35dc10d8e2ea6b30e7c7e053579dbe07d46fa5355894a2b029a9c1250d860d729a8c04926514d3e0c8849ca69b12540a8534b8a2242026feceed03ea37f271bca651c6d4d2655e8bb315e9256e171895a99bb4c6c9994ca983563372570cca903fe07cc709452d8a5a07aa39acae115cd165e34387350b2d4d1e4f389ff059a2772937c9e713fe0b9447746b78d6e11f49374cdd99ba4c2a68bc21d1a2d4c6e98d8c7ea68b088468f53438a0a01047b949df941a27a416689dea6834d040fd81f119594d0666181f31be138866a1821b1c414c6e112931aa67f33640fa8ca698ff089463f531b83e64c6a99ece0b03e6335299dc21b1bc14ce666d81f31c214cde5058a09083a280a71bce370436361299ac0f908c14cce9998e1503e6337a999c1ff03ea32b254fc9f513f610744fe499193222a7a984c9e70662259a81accdd2069497e92f8936a6074c2457b4cdda0424c0a654cca903ea3372998c1f31a114cbe1788ca0a3ff00fc8ff532d98fa07d4648437f8a1a0dfa6f7ca0508f223c2660c8f1141a0b944f44cab85320a9414b4ca19bde32840fe81f1195532866508cc09bdf07ec0ff81f31bdd4cae282850b0a223be2994c52d03d932860fa8ca0a14307d48504ddd9be208746ee531983e64c62993c5a30b8d332615e8796996732cc0fa8c9e99474c9c66481f519454c9e0f981ff1bf14c9639783cea62f07cc98b45cd8a821802093c6630cb618ec09385cd1fd94c8e4ff89fb08ee27da652d32303f63292991cde903e632f2990c2f1051649ca860d31d218132960f88ca495732ae457c531f93fe)) (q (ReplayFast.packedGroup 6 0x1d1c3b08af288630dd42de865102f619242c984308ec3145c1fa4747833e0f3425988430cb24a3c18f865b0e8e457426883d503160e5c27d4747833e12cc1e68af28e4f04147f04411882212cc25a8b648823067c25983cd162d0c7e0cf84110d1e1c9c3a393bd063d1d5e318908d06c10c7e25a84b316ca2b7c5b383750b7a19440bd864912a2146c3ab87610a6e17f43d18715223a1e245348335063e271c9068ab48ec312d42598b6706ea05ec0c185cf1786411c5348383138e44741e480e5220e1c3a3abc4b509662c223a3c19f08220dd42d68659169d104639383750b5a067c32d8659096612d42588b61082210ba393c3750b5a067c32d86570e4e0f4c24e81870322134425a84b125222cd2393c41312621b8a217cb950831067e39384cf096612c40cf84110e4e0dd421785ad0e7d10be267819f096612c458984b3099e12c40cf886f10da1c9c2178581174110be1ba84b30962145c28983bf162510461cf8b12833f1c9c0cf843716ed067e39384cf07a610bc0c9841121ea067a217c3d30e4e133c3a38663085e10623a3c3d30e4e133c2588437093a06443ab8419073e2bd2393c4cf096212d42598b6106ea1c9c1e98b77088e0fb2393c4cf096a12c459a46538c3a13ec1ee849e8a3712cc25a8adf05ca254223fc14f0c4a0c4a23ac5130b3d10c61b28399956e17f20cfc19f033212bc33a8399085f0e7c5f2439988ea124c20943978b0a0ea420c4375872e133c1cc839706ea103632c865322110f3632d865927490e6625b84b507322bf48278b2687330e641cb8375079a12d48688fe7099e1344875818703160f747c7841910a613ec1d08af087330e5c32d84ce872f114c3b0840d06ea0f3425a84b106de0e5c1cc839f0746219c21f843d0712008c2c083df015a1b8a1ccc36f096a12c421b8867087e10f41c48581171210641ef8b54872f12d42588761081a11fc1cc839708620edc39f838316690e5e25b84b507720ef48898c3518a210bc3a38727072e3dd428d905f17b51d865f78761096e12c442f885d096a2d44206837508fe0f3421b838909420edc218cc5b16e631442188bbc984b05240114bef86ea12c425b84b5245e2d423b0c4b7096212d45a8840d06ea0f3491784b70962217c42e84b516a20ee401c84a1886e4a14891846f0cc217a40c8810d09f60f84250440d896e12c45808375081a10dc3b04ba58afa4aa2206c4b509622c2c1ba873f174a19a4331840d22b611c25d2cba506ea066437183d317cb12c457a4ba58e7e0ea41b88375079a12c423886610bca24c437183dd108a13ea498c193081e128239fc46f08da0664334841886eb12c4259893110da12dc5ac84b516c221bc1ba83cd174a1cfc94b93a308dd2e9649884b309622c4a498c4b509662e941ba8bc3126211225e1c4b509662cca5d2cbc306ea2d3e2388653831213421bac4b3096a2e945f2837521aa2d9a1bacba5096a12cc5f28adf08fe0e64329817b099e1a445b19047138e0cd41ba862b25f90dd65d28375099e1a441e68b4f08fe153c6344be5896e0dd45d28be1073e12cc8278b2897c313440c48473178719642674b4f977e3d4432d84b70966413c5a78fe5074a066420c8b28969f13b427584b7096612d45a78445074200741f48412977f12dc25984b50312062c7f28b4f17530e842c2841886eb2e941e68bbf1752133c26886590cb606241ba84b7096612d45848aff108610e423986e307522e6a5dfc18b09a12ea62598af2974b12cc2588b13096212cc43684b716b212d45b08375079a1cfc94b8ba18832066459e93b51ed619a42f2841317370f5427d4b95833211d25c4c413082a198c8714b778932126c33190e68c3b187431084fa96eb15f43714763815210623b0c4b509622c2a3abc669081a11d22aec5250bca13ea256c22f221511fe1cc84ad0b2612dc258855d18ae0e6423f84ad98be0e643b187570ec22e9425984b118d612b40ae8bbe96ab02c40114753896e12d45aa47298e7a1ca239fc4b7096612d42588b61073e2d62398c27f22cd13f639d8730879b2ddc1cc83cd09f91576212873f0eb21d8a213c04b077201e21e6c3cd096612d41c3838b084e1d142178b9515e210dc5794427896a12c43a991bd17350f3611284b709620f3436986db0d2e1d042ae8427186e02dc05d8b750f3f00e41dc85cc879b089425b84b1079a1ce43cf8426879b139439283cd188a2e241438bbe971300bc7bb821b03ea2fbc5f0808f23652dde27e8515174208946384763896a12c48de44fd89fa2e241128c2488ff12dc2588593084a1cfc3b1847e879b12dc25983cc8f3f109405b8fca89fb13f47e593b089fb02dc27e84b70962109c38e83788e870a1c967442f8b4212cc25a842e895701247d3447f896612c431584aa886312d42588119090210c43a2875287332f0c1cc873f18de2ea21ccc399278a31d202fc05f0d521d0a1ccc47f185214545e1879f16ee00a425b84b107321cb439486a90e7a10942c685551fd60edc5f28c63187604640f9918a87331e7c5bb847f185212dc25a839908fe30a428a84b51fde154c5f285271eea30ea3cfc47f185212d425880390f3e1ce439f86970eb24f1c9e48c75077a31da9e4c79f0e721a5c9e3873f0eb211fc6148039096a12c42ae8c3b077231de9e480788abb12dc25a855c8f3f) (ReplayFast.packedGroup 6 0x15047b04fe584be0c5a7e5c68324353ece1b793469397272c5a34fb18a224c627c5c0350a1a3eca7b0c1b9083a15cc2cc4c7188f231c27a9c22f04813cae58f89af094e2c4a794d04d1d772e848324e55868605aa715c51f0a0a07d42a34e23807201da707c67f23b20d7a6e7c32f138536866a690b51da136760d681ab035222e26cbc1cd0396189418b4d85816602a411f4d45879a3dea2ccc6890b311f8e34587e28c170d3c09d919e8c1319f426444e18c16182427045ff8bc20b342ff4d118a8248da63fc1b126151f8e3f192e898ef1a0c3ee4c7598fe32d2638c0f9180131be16d82e714b1219e2b988668f530cd43d44c6b832204ba634d0b90c01318e1a790890e26414a0b1c1ab0276058a62fc1970ce9316662c930e98bb088c62dc2211b09315e28892588e5f0fe48c0872f235d31460a1830e90a7095415c82b70cc2214a290c1f31c1d078629081e0938b3b1c76683f91da9165e20e859692bf27144af46b58d02027c21085730a821ad2622c2ad03dd30ee0ff93308c6715bc3194c3784e639ba1b7c36f27211ee634085410f7130d6082846e985315f42094c25837605aa60bcdd31cda09dc7954bbf977e28222e9c5d305312fbe0dd911a97cb295423e89028e3b1c742144bdb97420af25e1cffb12cd2efe4b48ffb141d2ef612a82f2974314bc2f683d0973710744fa4b99811a0faa5cac57d26b92e3623e80f705a644b25bbcffb11092dce16f89d296cf17b495b4b659b9e09d46ce45bb8cae16ea5b1c4e52311284e509841f14452d8613d934a96bf021c044856896bb3ca4792474d86b602ac04681a288c303e423c81250e9a11825adcf1b0a76397250cc43b089d1ade35b8a1896b32824478847d14190dc61b883a5250613ea5abcad108ee2b325aac47d11f12d4e281851f23a92d4601a8fb0969f11dc17380f924f6119259cc57d25bd2bae0548b7495bf06b425284ca8c8f107c04f864694830b445204adb8206491256cc5ed24e52ad61cf876286473aec1918d4494d3188c18b4a17811e159c1094a11802e0f924e3c2f50695271613a8283050e365a4afc95f04e60a0472a495f9b6e09c46d0411f813e12dc38787130d821acc0c2811f02aa02f24a8c199031601bc096413982720ca40b2494d8afa0eac20c4217841e02b410b4931859642aa494cc5d044a2e62440c4ed09ce154a203c7130e6e10842b9809f080e0fca437c4bd214d21b62db826a90cf108481a486585e63d9a0a4c149087e126a0bbc23503d903160549111207502fe05f81770189218e4a1885fa3e224f2429c19106251ea633f813b094e42ea3ccc09f21491e262f382bd057e0964179475383d607a427591cc8647087c71140fb864603ea3a3c20f010e4af2308c2e320351236246848b0c220f3a393c727253e251a393c2d905ca2412091c12303624362069c0d327851c1610c8d1e8dff0ccc18d8ab28def0b8c49446f592be0b84575464d89d613942a7418387f2060a324c4f109d2153a318c1cb273118be7e0910b2475161e1ad86910afe19d225ac257056d12c628a8527076e154a0b3d0ad02cd12266888e2b0436357a218c1f51eb50bde28f8544858f06c40da8880854311f4387879b0e9e1b0417281b908221a0c23280f9274e2e349cf912d0a0201047a9428982060d6433a828920c90a7e08183590bda48ec33a8289857e0ba41858c16849b108c5084183a64a0dea0b9c14901bd03ee163824d0c1e19e42e084310f5218bc07d8705043a0bda07dc5c10c1e19e412682c708621ea431786310bc21e642fe84ff0dea0a2401982a102e61e24136829b0df60a7c9348f6103ea147c078818301f61bfc2c7848913da0bac7f088ec891312a407392f30a8905ce163824d02e510c637b870125ed10462448f8b26150dd61ad85870ce90d86148812e863f0a3c7b3419f8a4e0eb20bdc31f06ea067c0bd84d1030e111c208419f86c205ee25b819f09660c7c56d83750b7a19340bd8649277a411c267894d138a1a443478b5d16b610c45af4361863e12c425a818703860d8420844b589a20c7a258c19f096e0c7c82383f5136d0d8621b831f21aa067c1ba85bd0c9a12dc0bd8649096a2b645ab894b066a133c3a9869105ca0d845a94411893a195c267431f8822067c25b84b309622d6442f885d096a2d443a3831f074a18741d384370e4e0e2424e87af829a30923a3c4b70962067c58084b1033e12dc208885f10ba12d45a884b316b21c9c1c484a08e4f067c25b84b309622d6425a8b51086e112a328c1051efd146e21b849a882312dc258819f06ea145c1fa8b2a881b1ebc318431f833e12dc2588b00833f067c20883cd081a0c7c258851b07a62bd228dc19f21d60c7a208c31f033e43bc25a84b1166a103618f90d1033e1a3c34884b5081a104459b8acd16760dd42de864d02f6192425a93bd208e24fc4dc843185ca0cd41b0c43123de0d82208c40d063e434425a8b38881b0c7c206819e863f067c2598411063e194439393bd0a351c9e1608727079a24cc1728ac08ca312c4259819f162612cc25884b5079a2d8218fc19f096612d4258831f16c20f34589431f896612d43288b09082212d40cf8691096619445b18adf08620dd418f851318e2150450b431f896a12cc4318865033e0c7c32d8bc309a22efc5cd915c8ca3067c1ba84b3079a)))) (q (q (q (ReplayFast.packedGroup 6 0x541a3834d1fe2064416281c109d213c43dd8553106301c4096482190621bc23ddc36f0f8a0c3c114823f048200541a3834d0d1a13e4274859f1e5e0baa167d16f08a50b163e190a7059e0bcc1878229039a13c441080c9058a4a943dd86591ea10b1618781c903960b140e78ddd03ae2032410c2cf05e62082419c4a517d120c63a08428904b1f1440a8341104920a640b87e70f52207a368c0cf0b461b42167c30f04520b3c11f48218392072c9a0821d104207cc0fd8ddc904307240e58cb103e2327a167c30f04522084167905b048120860e481cb1052207410e82251a1a07c467c481d839642e43e8c1c903961f3e6f0821b1a150b3e0e58e370f7a20d440e82f10f910b1616287d105b62032162c2cf058a1f3a40ec7d1103a11e4410482f9bbe32ca416c1ab094e1ea410f908e905706c49a94829839207343e547c9861e07240e581d7059237723d9c1d70f651f06038916e89eb1cec21440158f92005400d84f50f8240cc03c47c98f82411c3e447cb95b20bc23e4c1cb0faa21643e488548f8313d403881cd03921f044ed87ca904f33ec0fa8d408f970c3c0e481cb14e620640eb8ddc8f831f143e584f502521f0419f905b00e2410c0a28829061e20c442282fb1085202e0ca8c5e8f8307340e482eb0f82202a27ac7d3104e13d40de8f9f039232840e682f115b2006c27883b5078d209e0e481cb0fb233723f8c4e70fe118ce193863290270b8c7b0472f8a121cba3a1c0330e85204630c8638882306e420847038d0a1c0a405d0ed0f8920260a38fe490071a2c97447fd816225322c3c10127810b1e0dc82c6896b12e42c34107820e12d20bdc17b17211fce0bd8c4c815f0dbc114830f015d1fc6276928c8e070b9438147eb85ca48e23f4c2e511351bf61a986fc8f431a0c3d047e183fe4d0a3efc1a71ead1f6e342928a8fb313a4278855289eb13d43e9c1bd0f9b444409647c18cc20afa27ac7c10f8a0c643e6910f0e161b9c260830f039a07240e58bcf1c6e13d443087e110d21b0c56c81d7104513d6260830f09f2073427484f5039213c423e87db0fb22b6436181d70fa11f360e588390fa61f2623e8e368f8342fc0de87cb0f8a0c3c43988370f821c2c37387c910ba428c102882d067e073c40947c989d213c48b587c91f3d1f063e283190cfe1f023e5c30f0f9608140e690cd105640cc41447cb861e08a411f87c520b639341a281cf0f8a0c641878813101e08ac40847c582de1f123e3c0a90dc508b68878f9704591f163e381cb26e607340e587c51fe60c3c10287e90662209a3e4c3bb0aa51f1e0e593691dd2072c9a247c59dd21f140e681cb06660cf48758c510fd51f160e681cb10763ba418d8331105e31443f947c3861e08a411f47c1839a072479e835f221e06c416088010fbe0b244ed88208f7f4df46f547bd89f2073427484f5039213c456c87bb05d24dd23ddc1cd03922b6427c84e909ea13c44ed93748edf17549dd430f90120c3c3b790ab0f7e1eec20f87bc8f7f202c11e87fd083a200a3ddc80b0ff91dbe1878b9f100118c69b38d04861f42ac4048631047a2e7c18787cb039208f43e287c7039615fc11d819903161f043e481c9039615fc11d81990f7e3dfc0e4823d0f861f34171901b0e1e1e6c2bf87bb0ede14dc650859f21760bc23e4c80b003e13d487c834b1b2e0fac83447bf839208f40e5857f047606640c581930036005403981cf0f7e30941b0904e8f831f0c3e682e320361c3c3cd87c50f8e216c29b876f0f7604b41de83f48edf1a2c0e681c9274e11f43e4928b15b21f02187c809101618c40e4823d0afe072c11d809b0326062c0cc876f173e0c3c3f887df00ba44723f8c809101618c40e4823d0afe072c11d809b0326062c0cc876f061e04b23f7cff1068d0c3e31888090392072c2bf823b032608f400d801500b201cc82188090392072c5cf8837036a15fc11d809b061e1fc43d886b10e223cf434288708edf006c00a841f10a220cc41f876f00e6218402c868b05c6454482187ee90b71a342cf476f90661a2c0e681c90ede2b6415b82bf10b60b042ed901b10c21c3c23b879b0c0614dc845476f9066206c3b7812d0fb11dbe3b7870f0d8201745c688608c6318c48558b9f1012202c42a8851083a215a41ac8370fa611e441a5123813e4e82318c631049138a620f902a8c6320248918d970c6238a4835834b03964da2714d15b1c524dfc187515b9b2e41ac1a5512d9be207d475c4e29839638a2810d2ff20424772318d1231012029c318929b1b2e198c32d863f20d60d1a2cbc1b90b2d448e404801f09ea202c85ac3eb07e52e7e4048b9f21690c3e18c830f22461fac1928826a2470c6c19887e8a23b072c63a50f983960c3c87c9372a20f06d498550f5839a07240e5819103264e5a875c83b064e209a85ac809216a0922873c2e30a821662187c1cd03960c3c18881930cc618c285ac1c9039642d2871c18b1ea130ee61d932ca1b333ec0f98c82a17707340e481cb0cb2196c15f81990475219e0da8866a17307c47104b9f814e2e7c31850b58afe08ec0c584d4901702cc2c486309013202440550ab839641c2853c1cb1c6d42960fa8d529dd3072c9b94809a0662022727cee904ea393a319c67b0c6542360e682949b2f053c6cb508987a643a281ac58304753f9e34293a09ec3) (ReplayFast.packedGroup 6 0x4cc22681d9a3d62e02099c287006608743c986bb0f1e1bac31581f3019e168c7aa80ed01d6076c0ec815908c21a5403f813288c312e425e836910d6118443a4133897612fc3b981330ab2156c1f58bea8b8f314c09084bd097612fc44093b3088a007485a4571850e00cc0e986d90dae1e143c185710c5620c406785a318c245a489b85c48ae3171c26f85a3106215c42c68554850b199432e8ba317ba14140fa8b79006618e434e87270e921d6c142822310611c9e09083830e4d1d6e0908383006607d414381d30db21b5c3c287830e921d6c26f85a1106218ac2b8859314b630641458bf8906312f425d8c0323ae314a3add1770eb51d2601981f5050e074c36c87850b461d243adc50718c11a7622891eb175e42040e98c2b184e2fd436c862b0b461a72393c4b9097a4c8c6324717803a39ca329c5a516e2045c5dc463d80664282257c1b118bd116e0dc84770bbe194a1aac45707f2116c1ff875b092104861aa81211ead0d560c7819702d23d1a0bcc17917e208946234179974e2e5c10e848516fd048625d872702f239346ef84af121a048462a8955036603e423c84bb0d160b5c94989bb249e0cac20f87171116270411e85df06aa25ca090c7271bbe12ec257890d01f211e47a38e4d02f2199432e84b90baa238c31e831912aa20c438b909d0e1e1c4c20f86c10242281c4dd88d102ae45c411e8a3c940f1c9c72686651e8e19742ea863d063212ec4aa8ddf095e243423c81791062427420f8341094a263444582fb047a25ca4aad2e31335243680088de906312ec1708a07094a25a2393c4af09762434393848710620b843d04727921a12bc59f82df8e4e2b5449082df148d24360c78197121a2da44aa8e6a96d324345b48a589727310c2428c4e96d324340e78a0c921b243425e84af09722fb43418179097612fc5038a03140a23c43d085df01f206cc59f89d713d20cac927871720160d5411e89ce94c3236425188d0921b05e42578b69121a06e425e84b917da1a0c0c784bb223e2cfc37f91e7090e31442ef81ff246d24360dc84bd09722fb434184bb097e073c80d8a5f14c2297448285df01f20a841aa890c96d312ec4188b3f039e291a59fc6650cba499a516c1f5264512be257819720852436516823d114920c656784a315ad1e8650784a3140d1dde00b8076895f1ddc4e084af133619be1718968895f1ddc0bc899b1e8e199432e84af06320cac31e85d518a912be0dc8bad1382177c23b866f0cba12bc91b47778976054c2528bcb1c9a2b3c5a084bb066211dc3bb82e3140d1dde0ce818f09764274579841f10622342257c5370b3d121e5b4894082f3199432e818f032e12ec0b48e4d1e8e3d8459f8b93137e15cc3438639097626ec6ef8f47095e16f42ea8c55138211dc2ef8fa10f422434894848702f21dda7d0c2dd12d12e4e0cb818f02d23d8425d8e4d167e2de40ae8b929ec3065c0c781691e8e3d5e332865d0c72065c0c781691e8e175462a84b9039e28227a3c4b909763d167748f2f96922cf425389bc9dd32d0c4e184a3137539ae73584a3169939ae25d8b40968712942548b42993f327c5334e5584e62ff262ac4b90976480a602c28718a92ebe6028bc504ea2eba602c28704e6301259fc41d137e129459f4e4d897212ec25f8b29165612944db4c1b82be306a6f5d1eb17e9377e5e58bac9bbb0af415f82e904d10c7e148831e9b2f05141b9838d20c133766c7821b1c792d9e0088017011601cc095935a960b2d9c4a5d10b1f8124be582847d125d1cce399894f08ee252a399c4790e6532ee1c18b1e9967144480345e58bca04242374cb18a2629aa64fd2b114c529b64bf84a714d931ce97282be98bf03e490c4851902219644284c5188f641fa626c1bb18d6410a425c4a710952fa621b846e9003005440047f5802a1fd25e8c81502592e7e0298c7297231a1c81c49db813241ca4a6c1bd121320dc0b4489b82863952439d0291efd21c63b8871508c521a60ea8fd30a5203ba430c0b100452176198902a90b3128c4fc4855828a3092428c43725424422425c13b1fba327465d4845a216105c9db48438842491a2f2c46d1f8217941334841802a1fe214fc197053d20fe408815090773d440c491088a5714ac9cd4839888216bc06f465385b2485c8b1436f86de194a30ec36f0c3912861b784a08abb0dbc2ae47af86de1eba0b3c36f02cd20de1b790ac906b0dbc9c5482d86de39aa093c36f024d1c1e1b787068b030dbc2c0482986de2f42412c36f22bd208e1b79154827f0dbc09f40a386de028a40fc36f228d20761b78fbe90370dbc858481986de3fb230ac36f0c29205e1b78f46902b0dbc7a2410d86de0432011c36f004513ee1b784fa901f073c406c90914b11f9e1e987c68fa30d9c8c08031203d1f260fa8f16858b212c42284771081005618787c90f86005416287e703ae07240e587bb0fa11f9e17482c10f8a0c6418787e71046205c342835f0e161b9c851881b1f4220623e4c30f101a075c3e447e78f8a0c641878205102a209419f8d970fce207c4168816901b0b140e681c913b600543e2830f101a081410d8815104a0cfc6cb8828901b1f240e581f1103a089468647c98392072c40e87bb843a089467c4015839e0b140e681c9002a276c40687c9101d00560e581cd0f8a0c3c114823f0482)) (q (ReplayFast.packedGroup 6 0x5a2418c31b26011e9e0c58fc68f2b0d6408181a28f274034188478f90e248923c5c1c1014e068a3c1c20126de406a3a6c763271d1d264fe889113f61d8c5cd47478aba1912398ca7b07e11cae21b91568e4f14541de85528e2f0bf479d46fd815e08ea379c22f142d1b5e028804d034516e606e85b923511af606481a28d7314445be467584ee3d52339c0b31f1919ae04581a28ccb490457b465d87ce0f942b1849c8ca719a429787c70761190e16189d114b20b344e94005800a2e7a2e3c00521b914ae002852a8b8b00145b34265800a09922dbc0050e9916c60028bee8b5300143a345a5800a21b21bac00506e90a2600282888b4300146054571800a16c22a3c0050b511436002878a814b001405244df800a3eea26dc0051f6912f60028f6e897700142db44b9800a446a230c005224911460028fa4886b00143d34433800a3f4a1e7c0051f010e6e0028674834700140d142db800a16c490e429d882e435a02fc3f90082017c214427f800a2e7c1d8400989be136c1e78009073509d6148834c84a30b9421a41f78b5e46c20d0c47d15c5067659788d7083e2d1a0cbc4771466075c540418f8b4232ca0bcc3c10a4e153a0abc4e70a9d04865288a5508ee2962077c02b03e63dc2071c50d0ae103361c1912681433fac15f4081803a0852002cb6d000a04440bc8ba3014204845bc80cd0236020422691eb08a63194230904f17fa0e3413f80cf0b461cc43c786eb04a20a7461e86b881030284002817916f2033408d866b033a03bc0ea82bd174607dc04081210976141447a827b0daa420434c8c230706111c0ab854705a62a0a066c17916f22e8c05080cd180e140c225845323d603bc5f981f50e9103360908383000a044405081a1033a12e425e818f032e038a002c0a1024206840ce84b9097a063c0cb8005019a0e0c16d40e3a2561692066c0a1000a05e45d180e301de07d45bc8f5b17e612ec25e91d7089500165bc80a10cd606740bc80e301de075415e8ba303ea141447a827b22d21b6c06686bb16d62e2c00285af0865038e0bc8ba30a0a038c13a81fd16f209ec7ad8451210237aa13ac0e302f22e8c28280a1180e304c1bc871f0f0a48045f982750b4630842e240e38242063c0cb838302d2038a2b8c2772009137653684a9094625f2219c0eb019a2e2c1478266800b03ac00280d1183500d601a91a70865094e29383b482f3094c05084bd0972065c0d0819d031e05e416dc2db0b4912fe22b86d70e562f7a1b6c933126a128c49d417982f202840ce84b9097a063c16dc12f225505e60bc836d18622f5c6308bb904f600cc0f884bd0976142c96786d31e92078414e8bfd23ae313c068895702ba2e7216bc2d705b60b5448f42d791de0b5c4f34461834206740c781970ca505e67f7851302f1028612980a082f3145422940a182f202840ea81210cca197425c84bb08c203bc226842d0b8e18e4529446188c2114c2898fee88c30e2c7f741798142072409081790c52094c23084bf071a15c40248e23129a13722b8c19d097212f40c7812d225631943158c60897f0284229846183aa19cc332865d10d203bc2eb855284a740cc09041798cca19740bc82910c7204840bc829108a60e2c1c6904f051609b405084611fde094c5d18c6517fa141c06787930f2a1aec36e80eb09ae044461e8b7082f302840ea812102f203bc2eb90331fdd05e625e84bb25a60a5a099c3830aa5039e7aa86430a0d038e332865d0c721372050c0e30d7a1bcc0508ba30266308c223836d1862312c073857081c71bcc0508ba306da04cc25c84bd097644ac37e84bf088e05e40718c2f090a2c4c8bc8b0882f312e40c7819702f22edc62484c302d22e5c0ae89ae82f312e425e84bb08ae2c245858485098605e237ec19d031e04b235ec0a117461bcc1bb84bf824212f425d84bf27661c5c587436d897a12fc0cf4179987e47ec83840e380b22dbc8fd836c814304cc37980e303ea028425d89f882af2e4c073d1fb14ca3182050c1330142111c0bc40a196f204cc07186f3058212f425d84bf0f06112c58791eb019a00641d780a1184644dc39340a1806614140fa837926961c6439182731caa1a5c7a486bd17ee44dc073804303c2472c3be8f7502ae056405086fc901f30b458b47839c561dfc390837b010218f422582731bd51d6e251896a8e9309cc840472788622fd2379c66b033a04841c1844b23d60afc17584bd02420e0c25d8b0f019a112c8f581330cca065c13685d505220c4c3798c150446309a379c37b006e1c8c35e86f301da2ec41118bc08de7063c0cb816b0e4e12e425d8325067a1bca393cbb102ba2e1a36bc4571ee91a7640786b689bb12e425d8f2b09ba129425189b48d2b44c479545c7897612f45d791d7180a2eda2b8c4b9097a15c41fc8c431882130c22b8b0a8ae312e425d84bf16022bfc2618b928a0f143c13a9326826704cc2298bc10cba199431c8bc50c5611865dc8121097232ec2618bb484a72c9425e8253050b11dc588425389722c7a099c1330a16143c63c4133826631e41128baa826704cc0ecc42d089904ce14380330cba199431c813317aa2f8c8f58bc9019e168c283878f0f261bac35d825301da088c17a815306962f32099c121209e0a1c32e86650c720a142b885c70266141c2d1822503b22e5a099c2c1044a) (ReplayFast.packedGroup 6 0x277c82d8f6518620e6c25e8bdd06120a4c5fe8e3f024108ae4ea89e713f627d44e6832b04553156045802298a701e491484510606083a627ce370c5e44aa5f1cbdf06b22f741818be298974edc1d68e5f2295312656c93b71f812f7e1ac82110b5215945ef48e991d223b416c88fa988f08946474a4199823d92321c64314b20b8c5204c459c42089410e8d0c9887328c1119332988308442758565073608442d484f3020a17ba61fc8f1141228343c789e88f6729f44f98af515f228c43d9892c986314942f741e383c6008a4cbc31b0666265a37fc6ff15360c9c56b4aa586620cf41928aa4931705b44c54aaf8422083c27592b295332abc5648327153130be346863a955f0ccc18d8aae985b14147e7433986560cdc19c89a481f7252448d80fb1221116e5788afb149a2af457c845b15e921ae8c1886b260e2482435c86b22fd30ae0de833f0b51309e13d827d1b8d308e0cc818b025d3086783812c983f022c90f4c1b84120bf42f382be983315a427d4bf1869a2fc41a54c15837a0d2a609c08b0429302e21d846e980f0e0c2274c059fde452a601c6810c052eae18b861f17552ff628985470bb12fe617e81710cba15a25fbc52727692ebe1ab839b079e2eba5fac66d033611ca5f9c5690ab92fbe3308bee95432a842d44bf185160c5a5eec56517b92fbe2b485e697d748c449b4be58c4a48f25f1c1a317bf0abc1cd4bdd860a08425ebc3d70dc5001600283b297ab1b5c0f44bcd837a05a25e5c5e707351e4e1a482610f252f261a5929b068d2f1615e82bf17870a2c1794bc1a646279c5008bc313f52ee64f3909d13f52e6e5cd8daa976f0ba483a4bb5886607ba5d8c2ad0735071e0e382f10556068a2f2c1710bc92ebe30f84fa90df21bc2f484fa84bb205412e4a79883e2b2a4d0ca7913422b9a5d6c1b310f92eae31184fa822f045c64d811b19b52d7689d8b5c90d721ac1698a74974f444c8fc45e78bd6179c27d4ba584520c3c1ad8207060620540d14ba38c3a2e7e3d7849e973b158c1cd4b9b84e6392a5cbc229061e0d6c10a810d15430c0c0d149a185a6249a4acc9a1064a2a822facb970bea3bb42fb8ede8beb17d42fd8ee281db25640764b979d0e3a0c2f98e7e972714c46224117823a045c6e6416b8326062c0b54b7d97262df44cc4b9386660cc44da400988521ce434b872500121dca5c5d35513312e1e4d8833115891ca63948428970b09ec8b44b8183763d3239ece87050e368a27ac71b07f213d2376c73d0dd928f651e8ed696ff1e241784b7d867a2b225bcc50323a92dc60958b6f8252068a01fc50321be4602001c03f0a3e000a5b6cd4b1a920fe46a64b6b906e068a206c13b0c1a10325b4c04524d92d9e282850b1b152d960de8b3f828605a2585c6150c71281e30e8a0695ff20547b44ae384be08340114aa9869a492414a4a9397ca2962548c3eb15071ebc24e4a8195ba0b2c54946678cce127a536cd3f044a3ad2532c50f0066474a529c10d08dd29467c783ea8da3156c3684a3d850e36ba393cd7706c30894789430d86c2006c00b9213077a00e4186806501921c9c228866d0cbe3fdc9788928892f125c5034935926a35a410d8e2c926b08741128d128e4f14541de8a33126a14943934a338b364aa249ac3bd126a16742aa4935832a0d8400b8f9d073624d41f98a078ac60faa49ac1950736125c1f942898f2a154c2928288861b0d841de807b126a04ac124859b0b3a145401c855327661494186823e93770a4417548b18baa0baa286c8b11552107c555430d8092011400b835b04760dd4286830d042925f68c6850c926b0ef41b08049007214542a9852511d64ecc44082490b36167400c80171f3a463426f807b189a0fcc1f589350c323df42ec826b258124d61f58493089922ae455841f14fd1e0e16481d70f0522d691688b48eab187424f452998ba4c3a1b0c3bd1c461d5401c872709e2253429483610a4a148c4dd83bd1c4600e403c8361038224d41ac819b05d604ba49ac0391f3a0ef471180790e4e1d5411e84f10a52149429184ed09d6484c87b897d025224d24bec44d038204bc4be80ff0cae11144e98f7d0421274e0518023088a1ebc1ed809093a32d9414382731cd126ee25e8347000d26b61a384bd069925f6226812f01ae11140c8881507b6127a294c3610e4e13c41de8e23007214544a685290aa925ce4b9827b04de366a4b9cda504e6390a4abc3db093521d66e082731cb521c668281f11a711a5652b8a4f083a2952294c5250a4613b4275823d0bb212f41a3821113164dca1b0c3bd1c4600e429487271f3a1754278894d0aaa08f42928079242613b41b0869502520fcc50b9373126a0d5c4c546958aaa07047d6812f0526066c07f826b09b60c24539938086c3155482d81c11f5a43dc148836103360d2c26d8625060a38dc53986951c3e3ad410f8d3e8a530ef42aa83bd1c4600e403c85290e4e149490990f7025213c44a68523038221c443a893492ab12a425189ac926b149427881c1018e136c0d188291f5e24ce0a5890d828e008a43ac68d1022113406382da90e30ef432f86670c720d5c1a588708a530ef471180390e4e01e4292852909da0704475812f033603fc26d829505320c04135487193162e141128c1e90db14541de8ba500721d32435c2cb05ca2a42434c1bb027e))) (q (q (ReplayFast.packedGroup 6 0x32432c855b001224d462d82251a69316e01c80c9045a08941118d490ff601c47e080cd1ac92f961c18cc08ab700e450b8c45045a156c0388b998f1238da2adc6590ef2197c4758c3d20be040c3ca882909d62e62004c369016e2f9463082251a6e35045b3855b07f214740044be598b6088c1128d5317ca2db40fe89f4990f088c6a64c5b845a00e45f288eb20be30f427690750f2a3eb49194be580e20fcc6604be38e4e254e0fe86b68ff7197c32c88eb18a6254c83a473b85122a6403381668b633a9474e87291be113d62c6802d047a45ac32f8691007d13be160822d20ca3302201c349069a0bcc09485b086c7428c7cb8362878734243948d6e845b29cc0388796807f02dc1fe803f078608b449a8f03142e100a116d32b24ba08b41e184f50806285c5188cb488070fc462d840183fe27ca116ceff19aa28c478b403f87fa4cac05b80c9018e2f8c01f89351e0635a47788a17044246041f88efb0e361cec214842b08060fec1df822c807f2f8c92e932b016e13d428e8401142e122401f91d503fa07d46a184ef1a1500fe50b8489043600fc0fe81f5188a13bc6f04401816e4cac5f184f507e210046af87fb1ae1100611083bf080113d671d8d8b1df2285c8c084f51e192f8e8388d7d1dfe3bd478b851d007e07f40fa8c611c1601240f491b7055619aa1fed32b016e087411283fd0786321c1938be31ab2359c64481ff1a192f8e6438225044608749958be3142e31d45188d1c97c70fc42008d5c864f08941938c8d1af628c60ff8fce87fb089410e80c9018e0ff450b89350912347401b851d16f207f40fa8c4519f213be82f804903d20aac27581a3011a0fd41f343fd8192031c6898225043a02dc1f883fd09de12245f28d1487fb0894111821d016e35846ac8d491ace00dc1bd871d0e321c6c1fe83fb0dd61cec215822d00e2330469a89cf05e2238417981cf053635cc1458ced1eaa349a116ca31157a08b44f944ef844a088c10e80b71aba1004038806700da33044e781d103ea33fc82f81e909de068c1558d3317c634da67fccff17c6340a200caef14622af457a89f308020ffc116c1f5045935766ae8be51add344e112822320e20c9c6ad8d4d1af6147401b8b7903fa07d46308d0520be01240f484eb0556307c0d1471d8e3a0df2686c22b199b09b49a542199c62086476a4cad94ca371262dccd5199e33343fd8cd0989f32b4667872919a131060818f84874f0e9c0114729a40e0fe43944be5806e2f8e27a837c954b0b9c1708ac6934b0d341a5828b17c9265e14a834c8ff70fe438e837a8fd748a440b8bc48fb30a249b947bd802a1fea1e7c815025d0c9e1128d6285132a944cb8989064e2692016c28922223e1401682890fb238dc82d904b1f2a44442ce859b047a1fac2a4854b17c60f3c25887899f8203321e7ce3705e61ef41e0910b0f1213ec1e785ed14810f3e1e78bc5086a0e6c9b9856307e21bfa5f1c23d005a0a2482d8e370fb218bc35b8bdd988a262e0fd8c748fd738dc8958c4f25a217b4179910b178a0afc12a898b26e51f668888f8502690a265ef87eb00e21f6411e9063018e03242ce859b17ba0d6408182890f2a20a423a829f05b6113a5eecbdd17bf0c34258886c97bb08f43f5807120b60fd402c853713e628c455e8af50f0629f23f5c02d026a08f482d8e370fd60eec1de8fc114830fd489347eb9c6e418c8958c4f25a22b6417984b108d70a3422941358f2e0bc4622402d826a00b4107c1c10f9900b611e8a1715d600b409a846b0a961524101859d0b36416c3f58a41041e41a41609127139e4ce4623822503e6341a4e7c9e91412280c7c389ce841f152c2a481cb0b3a166c7d382ad002e2ebc1074b05991a07cc6824a4186b217b4582856507351fae82d823d142e2bac016813508d641a43f544fd87f246bc27e842892b7316c77047eb8c5e449c52047b392b6249a235d04b2222285c0e593b30422084c93e801701963e9c8e381c525a24ecc29b846b05e6095415f85db0cc2179c189851506320fc457c8abd0fd624b2235cf65057a33042f3851507e104d6016823d0192031c09a80710f2a4ecc8e44135847a285c575830d07e2418c06380c9005a16742cd8cc1026a15242a5806700da11ac91d8f6520b6449a235c1cb17c60bcc5ef8255175e19842f38313041a243209ad3b3245500b62ce87b308d604d47fb802c826b3e542a58549039616742cd823d038231040658baf200613cc8ac8c30805b11ac3d9823d142e16343cb906905e23f2401684b11eca31848258f952222449c5ac847308de4d043308cbb026a2f7265dc1cf18f104d650b8c2b026a0d048b98447052904d683d8cbb09863cba016cf651906318405b8b59026a4d04284802d0e361cec21584c31977089469f4c8399060894661446b8f6608f450b8aeb0b3a166c06480c7061a484c038879705e2416c2358cb397ba3a141108d4297bb088c1128d3088d7285c1f88f65224e11ac5ee4c7994b2241423e8a6297bb11cc3368aa088d72f7450b83f11eca449c0cd839b08d6112a632c2251d25318669c8bfd844a3a923d9c23d142e14dc9d9927d17fa444406581c503821e5c17887b30a2a154c5fb8c5fa2563d923d9c3f10f652ff611e93b30422084c0a5835724fa220450b8aeb0b3a166c064830d2452068c1f88f4d0252) (ReplayFast.packedGroup 6 0x31c000859f0ce2032400483c3126a08f495f808b03464abc2bc80390af6198c334842906c61fec178929b054e33b41894429844a34d4111822d1a9249dc95243fd806e147c36843c3805a08f4000859f22d6163482d867107f9002682d800885773114475822c84b30f0c6bd4009885200b411e80010b3e4d442bd85790cc619a48b5858d0dda0024838936904b20d8c148936b044a087467c8ce51a4207d47a7909f0e85096601c8c45045a0aec95288eb070e13ec12c8792801300e406380c90ce2198c33480b7142e4afc957800901160d8c3fd822503460bc41538313052232d2376c58d005a08f48b580010b3e19c401f4429a0b600b411e80010b3e45ac2c684288da307d45bc44298ce24a6c9a880c7019219a41b183fd0072002450b8c45045a419491d88eb019a38da1b1d351018e0324338866905e60bac035807102521e543fd87bd057e4da409f82ff17910aee4208015100a1de416687f6805700ac51841e9902e205417840638056000a02fc9f5139a279c4fd836314010006346802d047a163405b81e900be00040318e3b126a074660a8c7480c7412c888865f016e0aec7818d69199e07fc28292570442000c7638e010ab6018c72b829b10420bcc470826d1e0a07447b942bb816e0aec6c58c1519250aee50b904b0cbe02dc11082bb00c60a9414d882105e609b436887e11e2e3c347758e7107f20a442148dd70dda3cb2368c26d19aa332c6688cb905220fe464d86d119c51bb63768f5485774ccc19382bb1e2e13d678687291c290c9e6278cd48003017c0f4802d047a45ac34686910b1a02dc000893518ea087428582251a3a07fc5cc4001a09644440008326800707e400143278cbe02dc2858223044a35246448d670ab600ac0ff8d2700063404031829b10420bcc470826d1ad64c540e8c00b2341018e17881c117a9000632f80630536285c82591110cbe196405b850b044a00040e881cf064e2d6c2ad82bf09ea20860e087951e66021c8db44f58ab6142c50b80b705e62384615834b05ea13d40ff8d6f1b1a33cc69583f90da320847aa44f586d232446458c9518f6320428e86d080030894111829b0406000417483c70455000605b82f304da000402093148003285c8888c85191a324464588e10ab6000464a8c81260a31ea031d04b016e0bc41758111038209b45ea82251e6230ec28592cf0db61b54353869900c6463c648405f83d200b411e86590cbe1a342c680b709ea314c02f8e3b126a31d40fd82ba985b0a3c53542bba4ae30b202fc0b718a6444450b8c5b0576156c516805f1ad20884763405f80be07ec0fe8cde80bf495c02f8d8b19262d9c7e7405f84423b3402f8cca98a7314c74c4c5b878e29ca629ccc31d7230562829257146113d60f4802d047a196432f868d0b1a02dc27a893518ea31140fd822516ce2e625f1c4ff1f9d2e6610e802b1f9e347227ad111016e285c27a8b990ab60aec5398ff50f2d2e661128c871ac22d6e1118d531a9632140ff800100bd156e17e8c150b5113d66418c61044a34dc69a8d4116ce000451841e989ea00b411e803918b607a42ad8a171c762a64038813505e638dc14d853b8a761c169b982210e0914ee470828b16b6086c6c78cf50a7634b25adce1b1c7a14ec6ca4aa183ea4cea2adc1e918b613d401c802d018e032411e865f0d22163455087fb121a0bc42ad87891e012a860f484f500721a445cc8a998d1a195c68a9373153244645be490d8072031c06480b70ff60bcc178855b1f822434066895a945b35f41108ed4921b0a6c55088e105160aac48680cd1e161ca4708490d9e2e1c9c5ad8dc48ab700e42ad92d112b51fee0e580650252068c2d4808b1219156e550812918a507a662d84f50072031c064823d22d6197c348855b03d235a449a8e99044208b476387fb154201c408780cd1e0107a662d802d018e032427a823d22d6196432b865f0d1a1a442c68a2d03d234346229373045a4e4c95c8a9883d302dc038806703d23f045f141e98f2e07a42d84d0d8f8a00e405b895b1a1a0f3c045879514e6344a686d22925e128b662d84f5007200b411e916b0cb21a442c68a2d20e2311411687791a1a01c47e08d649a1b031c06486591a1a1e543f54a2d818e032432f80b71542064451680711aba043c5f1cbe31acb03347858eaf1e4a0fe40fe89eb91e6285417289ea97c73c5c5f18c609abb1e5c689cbd50b6128b632f8aa1032200e432c87fb18a629cc5ea90f71d5e3ae45168df098b700b406380c909ea1a44346865f22d608f42c68c5b1aba285c6898ced044a35861118d4899db100c550828b052204a4178829b044a359c6768d271ad614ec6b24d5d8b1a00b411e916b0d2213d462d803926d22e6468ac0c70192197c6868451034604a403c4d138b1a00b411e916b0d1a1a4427a8c5b0cb208946898d1500e20bc43c48c5c9a2b34547e08c5d25a24c8c1748d59839e048262ecc5d1a9d34563e282c105e201947d990f703d22df45e090a519f9344e05b858d005a08f432f869122d61a3427a80c9018e316c112803908060a2c1488cb503462a846868b9980e22e6409a4d0d8d1a19643de8d03026a1fae61e87ea9a07019409f8cff92660d2a65ac039008e04a4178807905360aac0878cb5019a35b43948d06996b35ec6778d291afe14ec3934c5b818e)) (q (ReplayFast.packedGroup 6 0x3d3216ac2d505c629623c9c61b185d1e06346885b0cc618fa290d33f03fe148231dd38d0c751dfe59c859e87870f0c0fe81f11bf11d0e342835e8e8319845f946ed828e208a368c7ef069919c60fa8df08ccf1e5404688228cbf3ab40ff8cbe8c8720dc67f45b183f607c465345a9a58e16a2219cb7b086516a683788188af32f7c1fa455b8382031c0358d0316dd15163068e0e8a772d941a4452d92962b6227fc2eb00e2310227ac08d004513be552891f05c624e2001c501000512261898207103510a67958955136a129458c4427940227ec25489668807071406543c39bca07d474143af8f5e126a0cac1950ccd0e1619c8977066626021abc32512ed0c9e18d833113190b3657a8abd15f63fec4d342c386360cc44ba42bb86b2205c01181a301b20afa13fd04b1799098607b882a84b3075c361423d869a0d2c116c255176d017e637805f05aa0b74495405f80be2962108c039084d08162f485348213042460541df9c6a086c6c041359bce07d4748405f85ce0b8c480405381f220aa016caf115f224b455e80f90fd100ae2bf9350804f2efc4f440258586190a004c96f12c60b344b240018012083c0168009004a00fc11e8001221601ac03882bb005a00040388b950b3e01ac54c802583821f3411e8a1715d60004038802706ae2aba004c025005a002417882f3053600ac71d853b1c6d00ae016800905e609b41788025007e08f4000910b00a644445e2802a80a700b411e8a1715d6080c029800905e20d6416080250002442c01383b920b60fc48939371139d014e016800905e609b41788025007e08f4000910b021e4c84382802b805a08f4000910b007e018c1ac80b703be084406481bd086a0a247758dfb1996141498c4009804a00b401f823d0002442c015923b057a014c59c859f0d22002471d8c4512a638da004c02d007e08f4000910b00560af48888359004a285c01383b907e23304004402b804a00b411e80012216163405b81350f2e37c46a18eb90a0a00bc0048003005500260168eb9047a00048858df10a3e30442c6802707720024749403f8cb246fa012c025007e017c9b491110cd2096202fc03f005a08f4012857924fa032c0e081c50afa000495f80171b324abc50b8203222219a4885806305e241a402f403f804a15f4334802d047a000488580c9018e2e54025807107724b7c82d803f26d204d4087822c807f19c41018a17257e0fc404581a3021e277c1788205139d0096016859f0cb20094888803f26d209667c2822d847a00048858bc5026900fe0129111005a167c348868d0cbe196411e80012216285c575803f045a096415f855b18863e1488582bf0ab6285c05b82f303be018c13681bd051209848348b5884c3311c98b8df484b344447c282f0845b00b411e80010b3e196432f868d0d22009450b8aeb007e44448858ca1057a3f343cb8f650457422c5ac40a589d60ed202fcca1057a277c4e7403f84064444885803f155e017c0e08063265d0096016859f0cb208f4000910b014a4da401283b9007208b2012c0a526d200b42cf86910cb208f4000910b0912009403881351c6e2f140878a40804b02949b49071005a167c32c823d0002442c2c680b7045647441fb871d004a08b668a82ba845708f4000910b0456311491d822c8457031c3468659047a00048858a99080601ac99040a5800200b4064859f0d22197c32c823d2216080c50b802715d601c41dc83f109de273c052820505e6088c11281f519fa341c9909126840b089441340a5814a0bc40e89127021e077e03185a883a308946c140a5844a3502031c2bd177a0afa01fd04b019609fc275900280571e5c1788c82804f000402580c7019208f450b8aeb23fa0ebc275821301163d349144009806e1b42000c02d001200ac000859f047a163405b803f1e0635a46678935004e141495f8003002e4ca4700403f805a002401580010b3e08f42c680b7007e4ca400b92bf18ea305471d403f807e074401f8a17182a0c9a01fcf171c76285c27a402b801200b4000859f047a163405b802b126a4afc00b9329007e13fc1128d0100c6322201fc2251acd00ae2c6802d047a00042cf8009209644443388663016e00ac2969329002e029495f8c7526d24dac5e48317054a311479881fb17c500ae2c6802d047a002405b802b142e31d49b5931b1e622f8a015c22516ce096401f81df0e5200ac64541df8056323201fc02b18f9002601680010b3e15e411e858d26a2002401f8f031ad2380449a851f03ea1414110802f0a8a3b1c3c092770dba395c7bb82731b7500fe0168009007e098471d9071047a00042cf803926a2031c06486630b1a08ac5b38d0b1a3e010c0fa918f0ef61a5c7a492071eea07840ef8d7108aa0a6c1028135045a01c46a189e3070a4e7494d905b178108ae016823d0002167c9a8800904c245ac11543858cd20bcc175806502521e5415f808d105908ae0168e3b20e208f42c680b70a0a086c550802f1bc2463c3bd877f0f023d243a086dd03c210ac7bb829b098209b409a807104550986016823d0002167c004803f142e4abc0e58261005a08f4000859f142e19c4004803f0b1a416c486426180724d442bd86690b1a02dc2d884ef045a4a944758261070a20621b1d3ab230100fe2c6802d047a00042cf867122d6416c01f4009805a) (ReplayFast.packedGroup 6 0x9243d7c7af05e513d618b880909e91ebe597882b0002071c120911300020904114830f05e201b403380c9018e40cc7a587af03460aac11d866325364db48358bf08f5f1ebc40d482b85e60004415824104520c3c036806701922422415c2f1165e0a2c03680670192031c00081c7105609045338c7b0e4d32266bd82251e2d31ee7e0908316e5315662a8acc90570bc4597828b018e01b403380c9000209044158a668fd34b2c43187e9139520ae1788b2f0516031c0e384150632000416080591f8231ec7a9908316e60fcc4f092cb10c60afc078882a990336041128f2098f70fcc8638c69a24e38da533c229061e299c1a58643040e07a40d14c55924211ec56a4b73a0d2449a5b6cab11a322cf2597cb2f05e528b65168225190d2cbe06480c7165e01b403387c505e2315414b49c5948e1bfc5b6822513892cbe03680670192059c5974705a6d21c12597c2f30002090406382f1165e4a6c6344b2f818e03245b9806d00ce1f1401180010192031c5974c69995608ea597c2f104822cbc2db82a7052d2cbe048814b0fb1299e114830f0696190c18b81a30cc60aac11d4a47965e2c9c23d893c92f707d4772492b92560922235c46b148e25ec19a8a66988700041204b7381b20a5a596c01d165a068a235c46b15ae0cec4cd446b865a373a14ec9951345071e0e38249218e0a721b8cfaf0a550a76621837116e6071c120824900da032406382f305e20eec108804b053a08a4187929b047631549b0429d82ce0904114830f05e609b417882c108d631a411d8c5518f6205c103829c98f708a418781a322961ebc8d2873ba36a105a235c46b15b10dc65b981c70482092406480c705e60bc410882ab054a068c1178cab0baa01b40258229061e1ebc06480c710de01b42eb83710dbe1cec9b94c6995124b7a631d2cb1056218a62ac2a701b231540d14c5b8bae173c27d4c5391c2114a5b9c8e116e531461179070989f000449541c7838e1a4400083bb1257416411f4925924a11dc495448b8276122a621c21107e931061d08bef87aa13ea18ec41f0e650a76893831c838f012c0008fd9155e0bcc17883bb042208fc5b9828d0522071c56c857f161e11fc01f82bf03320a720e3cbef16e6000411f8235038e14cc11f822f05e60a441468fd9155e1f0c17882110bae173c27d844b0dbe05449a690e1082e3ff25f7c2f316e62e76148816e863b0c7475e429d84763f0c14e80a504292dce1088452969719a45f749938046036606a80d892b3264c4ac45358af614d259bcda904e63922596c2bf029647da509c55f07c5263652c89d50a82295a46ac945166e11ec5a5455f8abe2e72466ca13119a235420f8b2c9207280c5058421112523a6108886c85af263416b89031489017e02f88e916e60b9494f4b7396e627c2525c33d0662292a617cdef141130ae43f89450846250a60cc4730cb23fda5facc19142d2e5601b8b9497c72fd44164bcb86b22f2a4f7ced11af2056c6e148f99b02056c6e446f789d6139427987308deb1bd447c8be313dd1bd637b86f4984f17ac2f685e707aa0ed260cd1131e952e56017803319d5284e4698b2b08422d1227ecee11d8a353c27e8eca91cf19e45ca4895a6062bd20abc4ed02ad210e47389ae849b225450988951086093260ac5810831302e505889308462822602c9f315f2150457b4bf3937e26dc20e89bc97c70b9451444ef89de49ba5eac9bf0a8227025e6c255062619840314bc78d0a2e525e2ca0d11e211ec5024bbf969a2b5419a89c0977b21fc46b847b119d2ede1b88fc08f130ee43c44b9997320a041388d9e973339441398db295c7072c57149db8662276a5cac2e518a125de0818ddc896706ac25941678f8a059a1b9c43306e50b0e19582c28bff1a142ff47f189e61fc230fc61f12ed21b6436830c92af16bc5e3414d829a255a3c5c35b0f152de61468cb096df1084812443380021f0a0eac1d50865047e0d7811e96cb06a4634460b894e318a259c4b30c15165e2b985968c8f06dc323425188f609425adc5ed2485207e0dc91988c8307e432047798ef2207a093c7c5024d2d5e5ab841f165e11f449e4b5790fe11f446b4b39916e29e45684aeba016282231ec51f0c7922ee17388ba95cf0a041418dac955f00447c44aa595b63da411e490d80021f0c4864aa196ae2b522e2c0870b892a6e17490649533309c8b04a5ba6963bca3bbc0110eed258e7bc8962939f489c15d490385c2240a3a5d19d0e96034a3d9c7b3139d294660285529483290452882d905aa2832528c9e905ba2b52520c9d705aa291a518cb3d137a212c5a449ed85c60b844a747b38f660b841738ae6939f27b451282e511ed26865a38b3515a231444a1498d85ae27524c0d09d13011d5e33c87569303404c49040fb81f6251a48ac915134125e6504909d13d1036606c81a291d7109c4fd902713cd0c76475831c92ef096c18849758e5e3a6a4b1c921059224424aac96714020cd44f342d193460b444c1495389522bea475d2e111d5252e2e88818927313cc2b28c310735247e0868470921b206460c490183662482475ca9b13360ca456b486f88961184587484192f2291419a8a5a906f17b487b482d90de0e6a410c0a31e991b5e56d81c10dae1e2c0f6481b811a0f923fdc54b09f51fde52884fa8fdf06ac1b247e18296))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1608b88a31e820f1498f85c917b9228e650875387924c7a18fcab915e9045e3a98513022e08fc2ce859b0a8e0c7c89585490d6e2f7453d8b728aa308bc03144d9882e018a18fc31f0ea6144c98f84ef1fde154218fc1170b3a1d4c11f859b0a8e144c00087c30a32152427d88a311ee1364382831f0f2d23de3a98513022e00043e1859d047e166c2a3854909f623dc451490780ba234a3d2c31d0f651d4e3a987a509dd23de91d87968f4b045c2cd859d047e00043e185190a96152447b87530f4a158c8348cc08f4b045c11f875309b61e942f687968f4b1adc5ee856716e51d4e08b8cb3188a166c2ce823f0a32228c483931f0ea60e6c18287a50aa11d4e895931f0ea63112483c59b0b3a08fc00087c30a96152447bc4fb09760a52451c117188a08fc9d985670aca41a426d912716b21d4e2f685510b9308bc3a9411791ee172465081168b93045c2e489070a263fac451490791ee15542e48797247623f6066845291ef045c47b85c891f73e9c11791cc91ef3d4c4c548a391464d02479c231034523b60318249014e08ea451c1f103f6089463e48798ec6203688982428a13140c2848eb88e6305e42aa45c9822e31147a985518aa24d022e1c0d904d513661178730845715bc58f411d8b9213642e14117822e08ac98f4117822e1adc98f89c50c9219342898bb70f2d045e98f851910f2047408b8999263e146413688fd0ade2d641c1934b1d25047608b8999263e146423e88a3023a046c43c880d1455228e08b847d13324c7c28c88a310f321e45ac411791ee4c7c28c8b59022e21e62ea904e822f288c513856f022e4512406c56f19351cc63178fc88a331cc402f85188d3b3a8c0ff8cbc8a3323ec34e89cf0a3223b4479880d039e2412406c8ed10f2242c20f81cf101a2bb4483490b994a3a941c1821d078212b470e48798002073c43c48f3839e242a476c0010d6e21dc47b8aed0d0623cc20f809f1d4a088c112907311d923ee34e8a59039e23ea560c38314112a4e1c18b588d3b017c34e48a787aa0fb234ecf6500be273c000869d152611f40e788a700ba320a549c69d039e296234ec9cf1526000434e8519158211f48198a0895db00043e190c50afa0e7c20c8109078202b41c4802295832274512841f142a2d641cf906c952732f408c8da4951307ec66c49cf9512273c28c90331209273e4e78c6f1eca2a2452c851908fa40cc5314a89839e273a533cf531889273e02f89cf1ec928ee1c18a0a9147228c51549cf939e08ac28c49cf8d6e14644e78f910a4a149c23684470781273e28c89c5a09e2d624cccb55145109be137827d1cd1256e11992be914715bc8a2483f814e018a3f5c0011145146616b8f650a324c7a398c05f1ec91bfe11480628aa3089486c4519839e2a4a1cbc5270aa10dc606c8268867716042094329944a108c44e429d853a2a8c1948aec86230dc4564833b1331090606780d11cc100b6016823f86b6018e621823e80a7398c1398dc8805b014c03d935f24524ddc00080c7019209042aa82f105e600b42f6810f1f8211c40d1929104221cc40318417072e146453d84fb0476158c2af8f9918a632ac18885d5269a411c349402d85e60bc4029807b01924ddc914935f00b2271418c88e105161bfc86a8345068244ac016803900461fac2288659107d1bfe18c895b00b20fd4016912b208e1bfa4adc07b0002090406480c726ee48a49af8039004630f440b8451272e256c272856707e645ba016c3f500592716029807b218e44ac29449a19f86105a4c0c2211b15256e61e807b00020904063935f0fd6307c84b40638e622e8403d80010482031c91491fd276e13ac031923491cf4c34775473195124d7237fcafb15f224b455e8af111ce2bec55e8335134d13f6563854115890dc6197832d13690aee1b883b2838f2b2456184a31581014e02982bb00020bc4179828d09fa071c02982bb000208fc2bf83bf0b3a151c86982f3051a000411f88e105820bc41df85490a961f0c27d87ab1f82444c39885d500b2449c37f87268e6323841df85490a961cc438244fd97be00e401f922700e50aee02981c70492031c064806d05e20bcc470828d130209047a982bb0a2e256c86384fc8f1307d467e44fd97be1e2427e495b8f8a1eac10389a089fb02dc7e181d10e4e256c62e8593044e13f215dc2f105e60a347a98ad90482444c47087c500da019c06480c7058201641df864d0a263e442f3914b057603c4047820707e2273c84189c50a51273e893872712b631741138c6283a3074479249a18bce273a4c0c05311c21c12450cdcd04e6399a404cb2d05751f263e48e0a80a7014c17947af85064baa029c1c700a61dae7e082f080a71ebc11f880900a616742678809038e444c029859b0b3a152c2a483bd05e21ebc55787c3058201641fa91271c6e1c9c11784b5042a159431c86fe896b09545d786610bce082495a903480a71ebc029823e815f167c7bd92c480a7202482c868d0cee4e3401f84b50afe071c88982f10f5e3f6455787c305821dac01c8073102e02bc024806304763f0c834912700a51dae0e383be80a70164450831900a61dac98093111301228614b8a2d04aa1bfe37f80528ed72d1c95189a080a72ce40ce92a3134222843b5893d00a62c9a450c87f00a6233a415ca3b114118f631e8df29013) (ReplayFast.packedGroup 6 0x1c4000900f20221b5c5708a0c875f0704038812d02023edc8ac838907060b0422385bd116232d465c8291184a1f145e887c516660ebc0478704966711dc2608f45159a2cec4dc8b33066a151265cc51700e20e0c4588cb508ee13047db81c122b2063400085d9201e3e3c8218f4520221b5c5708a04996b249c1488528924f419c0e08fb70f2a0baa458c07120ce07047db87951161248e163892291730b1c49381af117132c641a938c995708746904c9584622e9260dcf7d055211fa607c52f0769297e52f8a5891e70d6c4794bf98b3a157a493c2c71246249a509c35914260f941f182ad01552f8e92d836e956722dc5d988d294970874712433d864a0cf4559491f803a10ec48f45e59f8217921c2ca4b07092eb66bf828719dd248e0db8bac8bd70ccc84843758bd60dd2489c913124516d633685b517c5233e4698477119d2e5e25488d884e33a041388e4683cf079c3bc4b5d836a453c05e4a6194c2234a52eca5d083e298a129c253078125ee4bd8df69687107c23b8b269503198c24f469d8d3a07ec0fe8cd28d4f0e8460a40619eee14148bd400b8d4e002c03049ef93de2a02573c66d252916165a18c948ac310cc6cb43a58bd20e92102c5850409082e33f8c0e815702ac10542398ac208e224bc08d092d215e3e1800110ad211e3e18001108d12de17f8bf884bb13e412e4355896e0d5254bcb9704251d0633487409273158449c448989120c52333c1c10ccd182e0e58c1a881b129c20642cb8356182a066c0cd22550986165826094ef0b045ae4a43943e129451249ef85ca29da4c4c3a318a50cde0c88199152d0c8664681ff1af50b0e19b82c3064226224adc95b073505860b089ee8e771cec3a948a9915222da185c58901660c2a1abc2c306ae290a11cc23924f91cf637e824484f309e4573873c994f01bc03480228cdb196433645f79e2a3a9c2fb85fb1e3105e60bc83c8910f06dc443427984f609e413e8db699373adc75585f31d6532569648b48874b0e942364c91a55a266a52fca6308ee297a647c6e3082a16141d94c37986e3752645c0491c45320e7678ed30be63b5a405c4172216202a63ec0ad18f716043714c7388da11bc32c925098df00cc0178cee82c305846d04c639ebe44aa5f2cbe505d531768d484ed235916d62da846c86030aa4180839a98a702b420c4bd7804602b45eb4c438a5e42ba577caf515ee2be455e89f310262bba2aec55d21ed05860af816119dd2d1691f8b4493b7276c0114b4f80ba2d3a61eca2b144a12a44b74be58bce2ba2405c415082602c4994430b8616202c0d14bb7958a2c8c19a89b096ef33840f98e1696e72c8c58f841d160d25864ec84a912c122460b8844a90c322444fe842313f502b6056886096ab3cd457b4b2fa2561482596d1270a412bb655e832d134d2ba663982ea840b0ea41024add8cda11c254bc09102190c2e0d1830b06e1205e40b82be82b7056c6c347518ea21192050c5e7014128f67af82ea905b196441649ed828a126a416c6610cd220b2141ce4f050609c4737466d8cc219a4336882c930f444c7a087528f5f0ba4016463b8f5e28f2184cfe91e820efa16ac9ed15ba0b9c16a40818aca0c2404085a485a31a3431d400985a20022193c327152e266a4aac9af083e26a2475c95511d50b4616882e30592261a546c8d3013226f2456ca8f151a107c45649c993922ba419e899e93930ccc19889c895731a3462743e187c2008a4edc81500ad19ae2f39064810f021c33549a3843a364a43ec2ff056d18be43e862e9317251c47f892111be1a1404e89da93072c1c465841f163d2376184898a91b725a404c88929083223c44c8b77113d0c46188884085a7026446d898311ba0b4c4d148b5916a2b0a549c18b02d122ee21f8f368eb712a43ad488395aa2b4423e89208b97172c2e884fa90fb21f417088ba90fb21f4171888285ab27b4491419f85aa279c4ea82d913fd013e1d9819f009e26561ea86e28df31be40cf429d932a0a72544c691125529164a2887f084224f2513c8910132259a4c5c5650c4d23964728d40849b4edc12641179316045c03189f5814e100a4e7d0bf0491271603189998d2241624c5c11721a60922485c05f196523de2a887048dc304147e093b503dd16c644889f5083e27ea08bc131022d1466293800485ab0b5456382dd1489082e105823a89af444c03143c5883202c482b43ad8a2a3faa126d23b075a397c29782bc822f093408b851904da38dc2a888f700c608a41e280b713150f167928cdb1c22135c3709210849b0f1448585150a9e14947f584b10c92055c32681171c6e1c9c8018c151eca16c412691111991242e1e281170a3209b471b8551049202dc485898b844a142c64793191a0d242e66d8e111f623bda47bc3c504911d4e2c48752878b045c1e288a38aa238da32fc65f03fa2a221e2c117078a13bc7b24753816608ea317c877113a0b9444743c5822e3d945f283c9022e14647b285b100021f0c2ce859b0a9615241e284b11c6e1c9c03187970f6619cc25a905d20150f162a4854b0b36167428c81171eca00043e183c100c61e5c91d84b51f3608ec7e183f11981045e08b83c50d6e32842a88bdc878b0f14451862f17ba1d4a317c22f0c5e1722451c11719420f143a9ca93263d0f1608b88a3078a18bc1178bdd0ea5)) (q (ReplayFast.packedGroup 6 0x323c5fa8431259a2742090c1211ab24c8a090c121131a1a54788412184de3912029d3bd00020ebc03880eb00d601940738025038204bc22680ff020a040c029908d052a45cc12d85d313a5014e0818105022205c41208015102a014c1ed83f280a7040c0b8810501fe044422284ed15b605cc090805282e727440b982bb18390906991824113a225841cb419b833637b2218c98d02590ebe073811682e730dc13e817281cf0ebc03580e700ca10c221ec23f034510c64a684278dfe0c3a1d7c7d301cd0d6e8ab8fc3042a188424c42c598ee4bea14ec61f09f509c641f80ca832f257c1898356825b4dac71d40e781ce083a075c5150259039e0358129004a070422680e705d203ac3e281970876028c411829722ea1f848b94197804a113414b8195a2ea09c2075c00100e2039c2aa82e9004a113421682c103820a2c07584370876245c9de819525361ef411f806b0146208c0e08001031a3d320cac29d00e210a4088819703290a7600a87e50ff21ffc4258806832f2dec5ff8bbb0862319a0cac06b014601940e086431e9903ae073800105d200942268129277a065494d823f01d6072c0e488ec81d703ac0cb4241a646372478f8f5b1cc5065e03580650382031c03184610346208c222808b09da07bc37e419581ce0004038855505d20094226806b00ca09041ad8b7b12524c8c16283af0852065421e843f230e274c880819715e90906073828b00e2009409482410ab60054213424180e2044414e82c504810a766e48e631e4600cc4e391ce848301ac03286430f16018a029c05309ba0e5a073c2410f8a0094226812905820bac8d1829b0872039c14e443980e201ac0e0843b0146208c7a6866702963cec5ad841718910a76012844d0f8a03ac0388271277a10a414e439793a226347938dcb12ba3992120c34d004a1134035812905820bac8d1829b01ce10e421d82410a5a2b643c581c91046052c1a342418382073413482ff1041039e0e090990c522f7c012844d00e20004138829d048226340908f271b96039c732424184e201c400089d1183a0b1427a80eb04810a765ef800100a604849918dd109ea4aec40f8c1684e3073407591d6831b022c47640eb838210fc3d68822804b03ac62680010a2e03ac0988071025a1f048638447031a00942ea851702621f04098806b038204bc3e28815029a040c038842914e63a041108d3e804b04c403581c1025e1f1440a814d218e040c08280ff00e2000496e8025053a2cdc1388c590577090427a419b83e2384a0c6c0010a2e03ac0988071025a431c223818d0baa0704097813100d6145c3e0807103360aec0818a731ec90aee08282c50852053440a419b838204bc081813100e229cc536418d838204bc081810501fe066c0c8813100e2161c088800125ba00941a6807d0c6e18d45da8173031a0a764c681211d5906360008b37173625cc2c9938282e7391c7598da71bda3d6a096c39710d903ae09690f3025a03ac16085bd0382019403590c720d605bc4848291100200543fa88070ffe476c3fc415982961bb2096d3bd025a0a443e28001031a155417485cf051a03ac22385170d26083c8b7812902e60a740ac932308520aec1d7cb7b03ea319a15dc0c722de000434981c10346031c03287c500020fcc0468823028e0aec60a84971b7a47e45da88ec82b3111c8be8158853b1f14494815908523b741108d8082e73ee461a83af15b905660e087ad02e6208a096c0eb0a2e1764302818d218e000428b900f0a9a17642d584f916c629ac2de81c10d260bac5f2835902062f2c36b812d03264d44414858902b2048499184291ba213d495d8541164a2c5c4d991f30ecd0566214805281d7063422381c10baa426407581c105d628f4081812d02b20b144344159a14e21a2075c29d01d6070484c85d5031a111c000855502b20bac51e8103025a019403584ff058a048427a87cd1ba113fe17580010fb2014a27ad32309e32c6c2a08b1c80a71554029898d1e3d0566000818d053a03ac0e090990baa111c28b82eb147a040c096916f00ca01ac0ac82c5264613c43e682eb024200042aa8b990c6a13d41a3415985d616f400081590fb200042aa8b1b114249342c9887489eb01ac032810306b20704063806303460fcc5d290f509e905662aa898d14b229bc4ec897f1492372c0ac82f889e34e1458e43af8bd247f402583d50ca50a760e09099031a111c28b8001016e45f430c807d093206440c98fb7105245bc0e584f1061e0f4c11491fd0b1630d400a82c50e9238ba075c1c1213217540c68447075e0e34075424189fe203a075c1c102220004493812900ca2f7c1758a3d0536202414e898d0242372c78e8e65048203ac7d480d2853b0b042a280531ba24c8c95d829d103f15042c987b5158d202617587d9839a1f3615282a9018e0d6440445458b7a203c27f924d1716207c9c289f689ff11dc4d584a516110ebe28b81c122de1f320c6c0711f6e410c45881c100e23edc1c48447031a3e3c8ab849b075e0a443e28bd1011e1f621d7c5170bb106369de88b1031a0e0c0008f4509fe0a447d189c91dcd0a766e982731cd906360388fb7208622c41d78383088e15148ab84c100e23edc0c6910116660a4414e8b3b9dce08946a8454591620ebc1c184c11e8a0b042de8ad516822d345df85449667) (ReplayFast.packedGroup 6 0x36439086ff024200041128d411a72209c2c98a3a81b31c8437f812101b2350469c8d4319f634cc2c983fc81b31bfc04887210242068c06c850900620e0439186dd044a048475c8df103ea2e6c62b41a38dfe1c8409081db0062089475c8df10ce22d4a048c6ff0192031c033806d01221e2c62240d99d163a4c2c98e9081231c1c37f872100ce01b419b84d9039a001406380c9047e0364011821107e2016400081a3076a03c40c884ed0122081c1b88c6119660c641478201224e1fa219bc06d039a019c00280c701921bfc11f870704221c8491d839f03460cdc2d982fd196516ce11f80c9018e1fc42e14207840e018a0d1c1cd034624cc2d9923b181e0af22d9c5c322e613b42d9847107691c1e38387210dfe0324063806700da048405b87670e5234e23b3c0c701921e2c96d8121044a3a647528e9d07f21d9c1f98a028f1707348c3808f13251ca60e68d411a6a2e0c6a18cfb0b2603643948023011e34da3b3c827044a44b23a4c27914b11d1e2c986708e4300047a98707988a1bfe00286eda0663302372d03314191b7e36f82e105ce2a8a36fc91d05c6246236bc4fb103a02aa367c005139d07ae330865903aa07aa0bac68505c605d235ec15f17651a4e416846c8ccf067459c82e315d5194e46488c108ee2312324c01d0022081c37e461f800a0bca2e9c2c1022d034e13980d28b770a6c176407580960ee403a45ab84da0baa2d3ce75044a34ba2d1c121049101e60f888f480ef01dc00280788b17031c35e45898cb22ba21d3c645123e0e9a163c2c706c9161e1798fd105e115b634285fc8ab71f0c0098019121114b630d92548a572074122417f870615f41cf83bf08264a142a5854917dd05960bf80b902c9066e6f681fd033509060c98143048111a602985f4809f00043e1859d0a2a0edc293857109f6157c23483b3009e461225cc52b0a590a7625c829c81db00141244029805214042d180cf01d9153617083648a8b06c423d85df05ca466a296c39f079a438c20c452b873e196c334925285430a8423144ff8a6e0f1a25fcb1b17662b121b3c22326c9094e129868724e1094e51186811449084e12983c882af084c1cd412182ae0eec09041db98ca34ca0abc4ff000a055c0168f6482af076c28980010aaa01b4326815709fe15e406480c7000a00b40318cb3188a08048938b591f82042454b820704d6073c14a8c788403411c8418aa883b715e40008feb2532031c27f855500da14b44768063000a00b42a7852502ae192460a823f00ce23a4064853700b232cc18c852b1fee411c8418677069a0d2c136820705fa008c322846111aa2f1462a8a47097e0d7c2b983670a220dec38790210e321c8437282250ada1bac1008d3b03b6348a295ccb30632080c00086490c9a0014274912726f2220c985874709421c2c103870118c214ac5b6452d80023fac94c84ff0af200144748001005a23b47578e9f1a7a3a3c74a8bf512e914ae0028001139611f443144ff8af2001466044f9a206256a25fce8f1c82379c74484bf1d1913d6672821d19e913c6002802c89d313a456881b1128513a60dc890089bb1754408449980f6045a21cc43710763d44330926a84cb0e6c154826483b7169c06981db0d9d09de13b91f48863004c00c807687bf0ea423943db87522b9a0f5c2ad03d50f3e2a88520875f10dc7a243ab8cb216ea1cbd20b15f90aee4ac82bb1321084e2b28212870b0e1489a88f8870b36c46a7815d1db90d5e705931919a90ce619892ca86372b0c19889ae85ff2b144d88b150f522c8a161cf1b044a35fa153c2a70116068a15dc41d0576263c18d899c85770c941988a9c800700a4001429d86e20afa137c4bb11ba0e6a12dc2251c150906609823a841f14ac1d9400980121ed20f1ca4312dd070658b85411629065e5768a4c832b259c4d98541136106364d0898682e7072402a802282b3261c031414b843a38ca09fc28f175503a601d8706814708dc5d8408b81160c1c8e28370800b0014626820f025200140e080c7047e068c03180a3027d01c61d58fc080cb1b7c14e405386720e12002d3bd029601c403280e900a600140e08001018e08fc03187951e9a068c11480ff061e208c0b9815915dd05ce647808f130d05661f8808f14e631120a5c053022d051e27889fa81d3014c0c880e8814708a4187406b96522b2c4258b3080a7014c3e2806b05d20d641078129018e20a41ac80050382112c21c886e80d708fc175820f00a601ac3e285d70b9e083c031881d0252031c41481c103460014000844b10de11840a3406b8f8a01ac094800503820a5c22787f125b209ac0ca9175014605647a64147922e06344114053841e01ac09481c1028e0ba41ac80c700c6068c87a8052828f0014175812f8522114a052c01701490486000855481d7413411d87532271039e1ef8b0e80a70d1c181814702960bfc0f19396804b0b0c1ab400581ce31341d7807100a600140738025052a45bc27384e3000207047d6812f1faa03fc13585d300c623b44c3865b1fee22548384005875e031c038805322de13a4273800101d601ac0738025038208fc1e7801d000a42647a8834d0cae09e40978a590322040c2fa8267032d001607381c1075e0194035807100a645bc27483cf09ce138c00080eb004a00740978191020a040c00282670242))) (q (q (ReplayFast.packedGroup 6 0x73429585af051e099c11b82fd07360acc1c6873c846f099414782fd0a2e16bc91986370c6a073411b82b1048a0dd43a9873509f615a4223865c8563145c31b85af039a2064180885b04d33e7408b42658a2e099411bc2a505660ac411b42658b5e145c31a863700c60dd400f41ed92aa22220eac1d503d905ae0b58345068618dc31a826904ca09242d781cd129509a60b583430b5e0d141348013003207343838fd9022d08de2d781cd07360af440c823682d71744124868d0a5a05ac9c4916c82d70924346852d02d63ce42d781cd2152185447c837103760bcc40448f9851a202640482bc903b00043e188188e6b08a4187881c8d9708cc9574479832605a20d0c735124a11e40d0417b82f61b2a366c17b0d9906160bd81848d3f05ec34f465582f619523bac17b0ee90e6e31b8635073523d67f48c2091db040c3f848e98cae1a3486d47f38a26151c27d44398872196432b882082f705ec11287f28017046400548e58d2210e246ec005121d2316833841891834e347b641d3837600142ad4175836a05d2060c1b501810506612814103a510360d4840c917304147b448b18b7a27823f0c38311610e6634283990fc111fe23f8704916314542a985550af6149434684bd073618d482e870491430bf41324237846e091231cc639000d0b4e169887a912b089427a48879b9a08946784639868e186c31c48838afa422243ec9f10fc62892437c87d1bd1209e437882690fb07c40fe8e0890eb07c40fe8e1490df07c40fe8d0890db222c4db8421137d08fe11f8b708b8708fc2e14571847e15c2027c23f009d021e11f80868b1708fc2c5429d847e0a72349c23f0d2513e611f84f884cb08fc132420f847e083a153c23f054d022e11f808a84df08fc13740a3847e028a180c23f06010c2e11f830a810308fc0404371847e0dc228cc23f0a31157e11f855e90d308fc437483f847e24e241dc23f176920ce11f8b8085b708fc16d45c7847e171a2e2c23f0b89169611f85a48b4308fc2d04547847e151a26fc23f09bd136e11f84da897708fc25d4461847e1182228c23f08a110d611f8434873708fc1cd482d846e4d42211c423260120a609d8832904708fc346861909bd20868848437269d207e11f80010f863db421a85ca901f02644d8480983ca018a403c1b1126114c66608a9b13bd079e29881e689fb13f44f34801924201744f447ff912a00049df47f9988e336a0d9c1b3034e26f23fac24b10c906ae0d481ab1242001445b40fb81f624123f8c23f03762daa3f7c0f90d1611e494947bd80721ef23f5cc4118f5059e0dd8166827f04fc1a54091a226285c04843c58afa444c1e24747920e282238ec4571669055e11f8fa7045e005c0f581568df336d41128ce88d371a6c11082251ddd1a6e6c782231aad140e2be86f918510dae3f383d323810d8e0c8887c826b143c143800a81070dac041869a824b27bc489894e8063048409a8de9104e1fac2818031024202dc89687470e3a0d8c1fb84c102491fae09088e48fd31a243f747ad8f5a4c4a0afc8bf070623320adc15b02be05746a9415b82b63b923f2c18d00c51f860d591968fb3003403947d389e209223e6c02d02563d423e0c4b108a511fe7e18a1708fe2e9a3dec04b077201da3d6c22314951e8620e92248f17268c6e2476985ce44f20e0c1c113f10d661ac85ed08690da601c83688c2b185431f4767854a255a044c089015a0f9a36bc6f30259153614791f6801700cc532916900161b6a00fc01f0dad10ce0d8854c82ff10cc0bf47298026247a347c01b0e51020632b80808bd3003484540c5801a03120bbc68f102101d601c8074809b01340bb43df8bd20f7a396c8b90982248a2c1c12100f502ae2c180aa8c4706e426088e3000a221a25bc623096d12d62bf84b48e53003c4c446f98a4e1be2040c663010119f60a29085208a0f4c86885611646198c4f68b1b0e5219f43f3842d086e2a4c4638b0d083606dc1ca816903761da449b4729828a1a5445f90450cc62a4c79f469584fe031c1268f3f0cc64112238c3cb20910ec652a8a4f0d2a107c3f542e195f6128c579424d800a00b4092c2e1001a04941268fc0824b00340908059000247cc002925f157e1e5c57281b106ca1c3c36083b101ee0494918931f0a8223921d8c9dd150e2a144098a7e872f11c4237852f07610b860068001157e00040068397000a497c1708a9e872f00340028001157e016492f81b1072e44ac82a86c10e1e31fc80d8b1a8e43482457e47078376242237fc3f31e89052e0a58f1a8d431a84341868515851a8658e868b158d093e1278dda8ce33e3c1b745b38c3e09222b8cbf90c99105613682f286d3012403b4337807201da127c22519ed018628f806084730ecc20c421183262a4a075d04d0ea64e54075410b82160ada103cb4b20e9080612480630afe08ea0f0c1bb000a1f0c03780691211074e0dd80050f8630948598ca71f6d068e118806281b31e845044091882608e420a406d847e15c2033c117001b13c40064043808608941118cfc808737ec1108d0a801b024439086ff000a0324063806700da048406c82110346392c74c83691be2010c7528c111a863ae46228cb3225a141401782011d3a020c903872d0d421b7400681e1049e074a100c1cb011e159c50b80232206444c2308a908347) (ReplayFast.packedGroup 6 0x1f145ef87bd00ee1d3402380490cb63f5c2c09291099e1d240b784288e933b744bd93228c7b00e45b480768beb3b3c3d085f489570a6425545f59da63b0473e85f504f600cc93245f59da607f473e44ab8bea1d221bec63d1da50c1e1ea833a83e31c14064800500ee48a42288215060e0a5c016890a80f307c41de8d47006e14446aa837d0e461b7410e8d0f095634c467e80790df107c60f8819f1a6107c61368bdf1a8e34c49a581f100c633f411787048f47239c11189808603012c18047a19cfa17ec769479d82362e123ccc7d900ed150e2a18fe306f51e36034806f12651cfe3a992c28e7b40bc59047358c4636744cf47338e7608bc4c3472d800a24b237fc0190dfd01460288f070dff3e9c62246df8b06045a35fc921128a21fc3cc893c8cdf1d9440d83e526da2d7c21e41c383864562336c105213514ee29d816e89eb225427a821b1b2919a6152828b02e11976825849c8c9f195c7a846478afa4e3a30acaeb1852302a2f7d10b15c1138e8b784e307a111a613c829908d229622f5c11919dd170e8fc86fe861f001417841e980c608a418781e8884323545238421177916d65d5834a8a5700042a74027985e009a27fc52509b512de28a8fee86a30d4c1a7835114e112d60f88de31bfe36447c58e0c88671eec3e7440587e206ca200c5f323550c566d5822519cd0a8e1a68fbd16fa354c1518fbd069a2df44f9807b022210c43c481fd0092322c6988c5d1a8e1be435c8d2485470d345be8fbd1aa6100464241d783ae1e7432782a2841b13cc0c88199021a170c1068314824b107c09242d580021f0c2e785d71031068616084050866167402f879724760004317826d0f86406439687b300c6126408b854900b20eec5ef84b522260b540d086b70e660c7434586df1eb240c460642d58f6612dc16a841f03e2381a25bc7b314b6107c4f544338002152c24c44058582000424c859d0f2e018c2a880010c5e174c1dd90191f8238dc33987a520e10be63b7805e85932fb49ac831e8367270416482f90002222c20288df035e06cc4dc847b12d2017482a86c10e1e465c4cd440585f2270420281b313720004445899b086626f416487e3083e26dc80d870f0e9e4bb42de80630ce6117e1ca81d908bd10ce94082f8880b0be40d989b9138211dc25b42f9836626e44e082f908f611dc46f93bd13790be64e0896917aa26fc16481b31372177c60187a30e2a266c164910718fe14ac44542c9933619bc4e041b3934e27040d9888b05f226f44cd82c911be0b9423e84630f1e1044387841f137e1e6c4db8405130a3f2c29b8432880b0e7c7c68199080910ce0d9888b05f226f44cd89c10592237c3c7841f136e0e7c231870f0d822e3402c83c6880b17b47b542e785ce17845c680f703ae1afa17cd0d505f106ce00084050366196c55a8bf321060be627f89c2836725a420280011fee2fcc55a86631382001446f89bd08fa06cc4df8681133610cc8f182f8880b270400089bf0d02001446f85b5137a48943b88715080a25a22dac5b5000226fc25c9083136e270c2b98be68b6b001446f8001137e27043c6871525aa266a295c00511bd146e2b785ea89ff13fc86989be89ff12e44db899b0ade0ccc43390c7111510ce0d882e526161c4c3b689bd08fa1e842648ee904a2269c4db89b9073e10dc39f44058866266a164c99b000a222c2028059059225a44c29359136e14ac17189c0880b27044cd866f0d0a001444581b506ca1c4c39b84ff072a0e7c20289b717b226fa27fc685000a222c0da83650e261db4387879b277a26f408290f717d2146c4df8fab1e8a13fc2ed88b10bf90b26002888b0f8601640378969059214ac4db90e5073e19a40848c528a374a044de813120ce3edc160899b0b6a146c3da45b5800a222c082841f207626da28dd2811ff204143f6909b0b6a3d12202c9c10d0a001444581b506ca1c4c39b876d277a26f41ca839f136e14ac202864700b20f2c7db85ef0a363d122f7c05902623fe43f685b58b1617542e5835905d5162e3468453070e2c2a295c09f0a563f9c4e0452b87ee02dc436841f096f4a044de4443830e31aa20dc0050f862b9c293855c87d73ee4944437582de0a4422643719926088c642436f85161f2a180c04508350ad604f82ca856300043e18bd684cf4a8c301426589e616d212fc88b172e234a0e6c61d093a110c1b7413381ca0cb437c40d5839a035400288e081ab073414780d5026622420e6c25f022d04ce12f85d102660a3c2d781cd05520bcc1cd8005103203540bc425f851e04cc00680d511224b9c12f82fd0ba218dc31a85af039a018c1ba87350b960e6c18082b3206a1bf44a8805f188904ce2d7828f02664814919889101aa00141768266826704cc1cd82b5055216bc147923304ca0354133c58b022d099614792e705fa04cc1cd82a9033e3112099c063039a209206ac28f01aa05ac1a340d58a2e16bc0e6813304be035440c885b137608de5ef811681ab08dc1cd85af051e48cc09980dd00fa097c06a8019003a004c17e8517039a4354132839304ce0424336839f096d099e62185ef09d60fa4209815f20e109960e683f32066099462185ef09d621e41f542658cda0f541cb42378b5e145c0e6852a826716bc14782670a2e18dc31a81cd046e099440c859f09be04ca132c5af0a2e)) (q (ReplayFast.packedGroup 6 0x251c06c9129127d02263ea8073125a434c4a1892101ae2ecc80d87130eda000443f868b254e24f4890848708a605147c790c507120e1c9c68b9f17c622ec1ee80890d4d035e86989431242406c389876d125a1a2c039800110fe06d489380d701b2132c6a28b5681b31f5424390e1086e0e948ab80d901f60e1c2eb844881af1f542d4885b00e7434c49089430d1623c4000887f0faa251c66086110e1e1c4c3cd876d125a15242a58073127a107c95387b5224e036434680d681b3121c0f8912081af152c2a48537106a2c2c40f85bd0bb617f2039c92111e2000443f8943128e1844387879b198214dc3ea85490a96035c06c84f700e616f458540d9928e250c47885371242449c1648eb105e2244447f811700b21e0a06bc9470d1a01cc1e6912680e7250c49087d504ce2ecc2ef9121090e24fc0a281cc805700ac039815525022f846608bc51ec900ae08b8bdf00e61a44015859f20b24d44437407384d2035c0158155007e4e3442d8073141a282461f85f721ee111c50280d908ee3c3a039c155007e00ac34e800110de322c01c804900e643dc1c380d710b608345208f6514be25cc5358a98841b00ac34e8039000221bc02480731846163442b80d710b64e341068551052623b44ef937a852700040248073007e0d2c11689df18c10836221820d05320a4c223849d02de3d141938ea104aa277a06bc02b0b36035c34e80d70056166c2bf857b20be21ba06bc02b0b3628342fb82d501ae25cc4eb40d99412283c06c84a91e6e06ca015c26900022a2401f8323000200ac15e8131063e197a191c15506460af44f943238d224a047a88cc103123d942398bc4857b055415e430d8a62290215ec001046e0a5601583c682ab000414a402b807200ac5aa86470ffd00ae3cf80390056302c57585c71f1900ae3cf80390f860c3401f82bd00d243dc1ad827b06da06745a18b351656027c3338c23062a05540818a8f06a600ac595938d15062cf462681b302ba04ec5a48f450cf218341aa8e9682bb16a442d402ba71a00e4223802b2276230464d8b9f169218ac7a5832282ab06743cf803900b21f0c59c834f0d0a06d45ae83650e261fc40d9815d02aa061422e8e9686db308c7c6435b80721e7c01f82bd0f863d943df882d0cce277c520913318a50af63e18aaf0f3219140238049224e0af44b18f64861b23343cf880c852b1e7c08b427b919e235a110c0390f3108661b882250442332a109c2190446389a0efc50f0a163c6a0eac6350c6e20ec05181d483a7362410d8e38834b15243fd413f8b4a0a52080c59b0fe502b601b802f1ab502360568023011a1b8a06dc053069a056a06bc5170b5e207205acb1f17662b22052c5db007e14dc1cc408d811a10f2015c7ff000a02d400288cd0ffe475c0158ffd02020ee4034877f0cce02947b2852908a60a442c4402b800a1ffc8eb83c7077e111c06b8667000a23343ff802b0b3e2304037938d0f86018c117813f01b61c1209fc29511d24e0206bc005119a1ffc1df844711822bac8eb80d7052a066c0e78c9e814b001446687ff1ffa029408083b900d246943bf84ed0cee06743468445000a114c46781d30b7a2d0c2028a8d13922cf42068b48820300143ff83c90262035e05a88cd088e23041c4938d23ae1f0c57580d7189e162406d829681af148457080d7224e3d1427681d30889036e031802d025201a409587070c8623cc5f840d7878e148457083b5224e3d140808f7e816b23343e1854b0a9202d41c48447046e0c342c582c1027e2ce40ce88cd0a6e475c3e1859b00c61674036844509f6007c06d80d703be06940c59197206a1c3c41f879b057e176c1ad826683bf1f0c2ad843d17a23d14118912703bd04fe911830d23ae1f0c09f8f7f1f6e018c11785b50e0904fe89388a2816b233405a811707762c3c13d86670dfd02d62a4854b23ae1f0c22985ad161e206427d801d0032036c1f28213005a08fc0e980b5046229a42b48705068e18d409f435b833a10b489388cf1efe2d0c518427ba3ae43fc22088cd0f860efc2a585490cce30c427d8c450aca136a052c3e3014a0f920f8c61d1eb905860b089fb10b228020b0c05d06d9056e0f8830d041a1be40b784f102c2322c3a6930f145a16c44bd84c3135e056c0ae878882c305bc1c1827b02c206ca13dc20d06fa09ec0f884f102de111c186815f271a430c38285c506b6170c59d437d841a13c410681f1061a0e5c645837d04f616c46fe9357070a44321bec6f90c76320c1be4397870608340f8830d04f628b4294869b033a0e162f988e684f71f3434887d2841b1ef410681f1061a00e413d83930a2e12aa13dc6f903e20c3400685f5261e12ac223816f04f62f8486993bd084109ee00681f1061a00e43e288cd04f64e3403490c315063d143338e8084f72334893803f08d9083601c81f1061a12ac28b84470706083403b804700920f0c13d9323218e3f8403d427b8df23b847b28ed9070a142c13d420d8f8a294c00b87c5225e0e5c2368693031219848548b63041a0a4a3a6d3bd218e01ea2e3c1930316308c2e341f183e20ee426b427b84f649e231ec18b277107c631e84e50a2e0e2c3a687a103e23b541128d4c83e300e40f88b548f4318f428b80390a2a12ac016800509a6196c9c7474d80721d2600086468c7b00e41c9863d07a6) (ReplayFast.packedGroup 6 0x3db426080a9000a4a6c3f3925f157e01cc172901b0e1e1d3c8f2865910421c840ec9148815318643e188bf21de4a74844902d0b0101ce94d87e723e501c60398005249601cc00084c100e2032c05489a7157a2bdc39686190ffe131426187e90e1e1d3c072929b0baa1d8c1ca844d085a10dc99a8af081cb29340cb921501ca12bc02c8af101e310dc32e40cb8152254c4d340a980e241ac039c07109821ffc5aa80730c3215f48748f6d07ba1f0c2e5882302b901ce26087ff16aa1f0c03884c5098e130c57d84a9036601cc57880a901960e5416084c1157a0d9438786c10e9e41e453e80f105d2116a078c2c1000e4eb482a40cb89ae1ffa054c7ff16aa05142be80a915261062054c7c300e6413408b8059028a39640b7904317b60c640038a7d04c22af2039c57d086e3d743308657085e0ea430e8475089901c617084c10ffe131426384c315e612940d980a916aa018c889873b0e664134038810f05823da417c40719eca27cc55e80cb0d1a15f445e807100e60ba4439889b149a10c49c785a1001e00e462c89d102d211e443481d5053d01c61b2870f0d8220f402e939f20aa03c4578807106b24a441ef89090b9613ec1c88452819722f457984c1031606ec5ba82f9000e0b1c1e591b5273e1c4c7e2817d01ee03e43848aa714fa2bc43098f5f085a1242054c7ff015206f400282f91eca00b406540d9800a1f0c3c6806f192a0c5a05cc0991149022605c8089144a036486a816a81b302248238a24817302248698a248113022406c89f102d6283404484c101b230f4515896f017207bc50f40d981f6130406c8253145202244b781ad02aa078c81e8a0d0e5640fc1e58a15083a05fc44e80050d6e13340dc877082ff02645b786ab216d055606c8a29011225bc2608155065205fa0aac4c101b2094c514808912de06b400281b90ee22e440aa84c883731c548a689f081f72834044896f13ca0c9406c8a29035a13044f8910f03721c4c44e870913fe00341c181f1219e285420e85730ba603ea0f8c0890982287c0f1848f07960fba0dcc4c101b228a40449077221e078c50680b71452101c12390411429036606c8a0c82ff21744f840d980022274044896f0132036450f882913e10366000889d011225bc04c80d9142a42dc35887110d1a186431f8319221e27c206cc001113a02244b7809913e2018c4149041143d022640280d91452000444e8089083e28344ff8a15218a15f40bf8a2b0d1a216c031852d1962136c2a581f082ff03645148001113a022420f8a1513fe28344f881b90982082c389826702fe15843b686b7143e128c304408981b228a4000889d04d227c40dc80891456082c199871320561acc50684a3143e045c2b0829281b3163412489f10982001406c829914560ccc98086e5263d0a6606c800501121dbc17940fb800a27c443e8599263e14dc2f440d9800228a420e89ff01f62852044c9f109820a6412480d910624c044f28319011103662608063053222744f8811700b2099c34584c105f24c7c35b912301b10a6600282f910fa019c98f429380b23d6450a4269941a099c4ff82f3173a413a133c9ff100a0836879806f00d21c1a0f8c18d0ce6309c20b40b9800222743d4833520563f6c20f80b913fe2854165817f143507be5128001113a07bc515833520563f6c20f89ff142a15f41e990170826064c1cf86b712a20dca0f7c001113a18648618883063238a450a416b8492431c5148a2b13e225bc19a8a25187a41f444e80051fb640ac0aad31f0d6e10740628a1481b33ac450a400780e62514003894901b2250c49084e902aa06cc890907d20a60cd443f870d0e2240ac3c8878710be24b4006856f0c66146c88a88f1022e246c303864b12824bfc0a7853707920f1c24f83a307424ccc03186f303de0e244d2848882ab03644a1800702aa06f40b58f93090d05ae0aa81bd03e20364490894300e625142cb893d015205aa0f8c073128a001c2b78948839b11443cc416b81960034496415580e6092206cccc1128e411c0d9892d000e252403989450faa248482987130e12431c06c893d0972133c268865b030e062c371841907960e8482489410ce20e1c0aa854111e105564908947127e177c1cc85bd08a503661fb81ab1242001c4a48073128a1f5c43f8a45013e15cc33d834f20a6448c8ef8ca921ce0304389870b0a7a14e42b580970e6e10248c586a30d4a1dcc27085dd0ee9035e82381b2800f24b486a80d700e62514490894301b221fc6158007131606cc198809908461afc758912681b3250c06b8073128a248434480d903664534389876d02d6449c0aa886315be21444a0416b81b206cc4a1892100e60cc427480d72602217c0b582df039a055449f41cd924201cc4a280d903660cc44a385df1a2223c20b5c92100e6251406c81b3229a1c3c3a7894701ae4a6c55a876308be24fa0aacbd31569001e4908073210e250c17c887f128a251c34082c708221c2c89387011e8625040038319068a0d0c482891b21f63e0c3fa891081af175406b40d99242421c4a380d901f706f40068f9e81b3250c0398945127a204c47840d7920a073c4784089a19a00040b5879280e7330449090d312861a2c039800110fe406c389876d01ae4a9c49e857d10b6434c4a1892120361a2c06b8bb30e1e1e6c49680890b7a)))) (q (q (q (ReplayFast.packedGroup 6 0x144c06f859d0b3615247c685470fe6156403c8adb275e3e9c37087f101da008c03f8101040e06ac486815d086a2ebc30e90150512475c13686f90f5a084c01a80d11d92060c76141019f4e158c08040ed8b3600143e1859d0fe6151c02884430a2600740768a07020306a4105847e81db00143e180510a26081c0d58257086a176203cc59b000a1f0c2ce87f30a8e0144098851301da29ec0808aff004604241f8883f21fe2b8c083815d064e290403c8e791cfa39ec73b872f1d09040600f806281db014461180050401037e02885a30261014602880ed055240cc0c581e302020a4406f8b7d261d037e02892810a26062c9d9841b2646154c29288811fde078c15481010522001426d8b7d01be112c1f68493088a10a42188cc681bf0144940851303164ecc20d93230aa6149c7f781e305520404146829117be111c1c68fb720ce331c06f814d0851037e00287c313b6205406f42a982020a440b780512502040414885130552154c293806322261ffc51642a982020144940818b05d20a3414880050f860b042de85370b9e069403187ab031a0a245168705167206742b2874309b61c3c2ed879b0ad9078e02881010522144c0a085530a464ecc17481bb11ea018c1208c248317175408041798ada2adc8cb410180a200143e1851305d604042d782a516f20aa440e8435097a06944bb92e700261f841c9410180a20bac08180050f86144c528854902f22d8c080417980a20bac081818b1efe3edc0bc851314a2152400287c30b96018c1a382090da1062e02882eb0a26040c5288549000a1f0c41a881f055a172c0bf85a90d1a01a41de83bb025601bc225818b05b6068c5af81e3206619bc339806283172e8c21f83e082f3014428982eb0206294400287c3031620d4861405191c214a41798051065223843e2851302f23fac17882ad0b9e06942b8906882f305e40288329070613ac17980511f2200b4275828d065200041e0806305e22b647cd86f7040105e61798051065223843e28513005a0e0c2e781a502f1062e5b1900f0645014619480510a4e0eec00388e103163e445e28001177a017410c418b80a2149c289818b21a6153a0c5c05106520e7c0c583bb000e2384516821916ae1d1a0c5c0510a4e144c295405180a217540c590d5224d062e7e082ee80a30ca40288447067101465bc832503660ca447087c50582144c29b844b1f3a0e240c580cd08da11bc2508661032201442c2831316b20cf4663418ba1a631cc86384d1099e235462a8bbd0316196c8ef8419148d0ce601683c086530ca414685130aa6149c2c188e10aaa000410c847f07e64eb2194c3290a26154c29388e105de4b4429443298a26154c86a900e864b2e7417943238f8a0402159c1930316193c24e41a98ac6167426d82b303510c06293800100c61cfc10042f99e762ba2176c6c10e9e1e6c020c0952442010433f834f274e11942a285df0a02463c28e85bf0ef61a6434b877309c21df42ba8654841b083455d8485211d01866c180611a0d0b9e5be8ca305cb259c4fc89e71402289c3d442e1910a2264254889e85ab1e3411f42c991562a12012c0250c36014a080c59d02010b1e2d08b8f003a440c100409381261f42162c03f08e50af639e88c885430a342dc41ab8e822d2c618416198463052091ca0b206627f204ac1b10ea2465a014c12311962c7c564878f163e00045918afb15920b9423e80b504a22c440148429086e0252091cb1f08fa2b2417284111646058457d8123005226d20b0c78f1591048e58f847d0d06048c58c87dd0ee21c542318ac882472c7c00088cb083e2c1c2be904107a628e42098395140201745a782e716224384545409580020dac5b9403389f23112014c02902222c7c23e8ac905ca3d9417693930a762c7c564847d05ca2ecc3c78071109a232c0d582a1083e2c445838f5f0afa1ff421d911717ad00a60a98b1f08fa2b2417284630e1e1e6c37d86c10d0609b409180331516201c2ff87db005249a2019cf6504da054c42787af140209fc465805d273e060407980f500662d7404a919282472c7c5d9811102463004638805901ee2c4413f8a8b21c2058446542b1a5564c8a14fc22519550a6650b92bf06010a4e002874d04d3218432385b084cf0ce45f9426196420b945624253800a00045f542478fd63052001c2e501ee1f6c2ff8807227e000c60040b9817206ca052c5bd0149083e7ec8aaf00720124011420da0a63274824420b862e465436841f185d21de2050c64d014107be2d881cf0761078e5a5881683b3219417641d3a7663fbc539866b09dd06f62fd8088837300143e1820c835b074c10e82251a3506ae56488cb163e108c59141a989e630c42af4197a27629dc7b241878afe1bf2093c12710b505fe7fc835915ce172c1c3845282fb15f4158416b83fa2d820b2c3b909c5057606a8c2c82ab069c0d5408b8326022a010c0210e51006600c868e82930b1440140e9825203a2092d36d1425043e43a912c81f706a40b240658f8a0192045c187011503e643d81251229039612a82b681974a9c59340a987a6202a039c7c3117e0f4c06583d302924a7463e838d07d9006e039807101520f4c877929d0fce0dac5c481490cc610dc107800f003631f4065c38b07d902a600084c1049a2dcc254827f108501ce30c80710baa) (ReplayFast.packedGroup 6 0x4741c18377030601d45ef8001007a236c82390f3187d047603a811b8066114a03ac03d00ea016406f803d17fa00f464480e3011217ec1b04075822e26640049071045e430404483c9145a322403a85f303ca0b0a03aca2d06320b041c189788013002403a81168013002408d808900ea4ecc000803d0eee01ec08e89e911b641c45fe82d90376275488f8214823b15e4004411b8002002408d877703060ddc03a93b3006600f48388a2d17fa08bc10a82fd0969046e03a8c51194901d603a803d20e2037c11780ef80b2089499e4075800200f403a90bf144d01d600482c1276600cc2bf8001007a16748388a2d035215441188189063230e41448a2713aa20cc1b740098afe266442d80e3001227ec01e82c101be01644f387e3263e43cc4754009945a045c01f899901c641c42a8800100f641942bf885b271a00f400481bb05620d82004d0710632000401e88db06962aa4181800905c2082c1fa8447013212744b5400980ea02644b2800912d9038e01e90710aa221bc98e80de80eb223c8158898807b01d46bf80ad006635ec83885511a0a16341fe803c80eb35f464385bd007a03bc69c8bad00ea34a414580e30c52063c6ba871720e1038e077818b1af901d601e8cef00ea038a077c27d0582074c01e40ad80c600f41bb80ad00ea03bc6b1837b0e461aa408d8135191a04748c54135826a1f4c69c4135823633bc01e8b6103fa08b208dc03d19de0dec39186dd1afe299408d87d318a221c208dc11b1919047602c81fb0642014469c40ef81de045c0778d39007a168c6bd816b19dd03be3e9803d0a2201d46469071095a341412480ef000a105208dc03d175a4d2c83881f30aa2341203acd7700ea34e408d8cee80eb04442f5802d191900f66ad81831aee33bc01e8d7f0a1e299436a8699023a044408d81191a7232345ef80751af610046b1411d9aee33bc01e8d7f0306356c08e85f31af62f7c09a8c8c823b35f4677803d1afe060c5328bad0db21e1408e862b1af100f6677803d19de09cc1408d291a9a05746ad403d807a079c6ad403d9ab631bc0c18233022208e46468d77023634e402880751afa35ec5b38d63259e4994369847b0d2e00f211cc183046604646bb4233a2d21414116c0331af500f66bd81831ab600e46bb879d1a7201d46b1851d073a00f43cc407589e201d20f3c0d1088e35d20c5c0631a2e28b469c85511a0a079c136828b19de34a4067822d269607cc0c5802d02220dfa116c0cf0452356c0c18a650da61b6c7a486bb2396358c3de8c8d0f6e35da0f3c349069a47b417a81531a5233bc13b86f10dde1aec36c875d030629920f2c063046600cc14881e510b616ca0f2c29106920d340a1904311c1074e9a588710aa241c20cfc145033e376484d419fa5ea411c895417d80264b5a076c4ef000a004c124408b81661d4c045879481cb0cfc4294013833e163442382c10026074c28a82da80270004009800f09de29cc0cf92870b1a211c160803f20ca018c4cc81e5116a105c55e83d524c213ea009ca7309de067c1609071020600042a8906501ca00fc9d982150eee045a007ca7305820b542778005033e0af4116910d0afa2be4009800f271e045a009c005221a15f40768013003a10c4083825703ce1e9c7b3823881db0014886857d02fa0b8c076904d076614bc83242e3a50e00143e1923b10160f5441b83a909f60e3c16dc5d708a508b616a84ef000a0af4539819f250e0b0417189fb0b6227cc1168f6724761ff412b817d106e202c1ea80050f860ea427d838f07e908b61168f29022d08b611689e3222630a44e683d305f627e2116c103045a49d4072803f209a0f1215ec2bd05c6218216ad3bd09dd0b3e08b8533154a3f52163cd3507f234da15bc1bb10661462154c38b15cd0a269918bb8839b00e40e6426f80e23f6a105c483270e1d6c2528970840f189c1378305052d078e0ff8d8a8397089463a8551265906ae37c8529023208620d4cc1f20e1068e7a283830851062e06f8c8c8307018c0a6818318a22f7c3e482250c61057628b815c8307018c6288182831312ec14582fd058e22820c1d33d044a2c120bcc1cb2006085416a802c829b3bd41128d5a81bf41c451680790fa600b40d18001047e0c0c60f8fc309ca037c495811597be0406028845281bf1a341a5834903c20a441f982ce80f3089466a40678c0a0f6c2c08994806b133c31e84d0802f159c81a4011802e00443cc403380ce00d40288513000216742cd87c30a8e01e40d280df022e0eec01984cf060e0fc42b38c450f2e18bc3d98fc11c6e0c748384033829a16742cd854700021f0c289807900a2045c1dd833b006a14dc08090d310d6000455781150bb600cc65941158b7a3d94003800118c20c540ce8b57022a05e4568410180f2014408b83bb006a144c7e0810119823d948938cb309aa05742a88189056d053600087c30b3a166c2a38079034a159c080c051006a311471b84f50236001a06fc051046d01e6000803500a21262033c05100f2019c1244079806a014436f40358a2601e401a85270aa501e60288117006a144c0028bdf00f21f0c9d985550aba4a0406f40ed9846106206fc3f5259a1c9a03cc0510a2601e45ef8a33184610642aa928107ea1ffa03cc051022d00d6028813100de0eec1de80690886308c00287c30222)) (q (ReplayFast.packedGroup 6 0x2c8433c8937035e2124562817d0c022f1c387871500ba0bb2007cac5001e0c640018b1b00e62c843c7893710aa2e1a007c003163601cc980800f00f22c8c57b83d3237610dc95d4079801e000c58d81b70d163cf4389876d00e642544d8867d15ed003e0018b1b036e1a2c79e87130eda01cc980800f164642540cf89b0801f000c58d81b70d163cf438986b300e62c0c7ac80592602003c8798f432255003e58d8003036e1a2c79e87130d662c0c40790b68007231c56280031646420c007401b87a62a043f34003918e001449b800b001a09fc001400f80162c6c1298ac500f2003c25f807100361a5452b832d136101e6562825300162c6c7ed826f00361a5452b89b1000a24dc30c800d0fde03c45864073816e01cc636405b9362069c253813b0cfe000c19a905301be1c4c46386b3013e2d947ac81130965010600180df118e06c433f8629176e3cf438986b313621c243b6909516362bdc03c80c300b6010404b86c707ee434458a9049041a129c0b180e1010501e604f809d160628dc868841708e22c52020c0030cfe18a45db80df118e2bdc83980c7013e2c0a001c1b10cfe18a45db8f3d0e261db44d88079136202143d4862905fe06c433f8bb71e7a1c2c380870f0f361bec3a786c10e2a212421c8b0d164209845e380410e06452423d805d085a000c8ab874b21922ab2042c1b10cfe18a45db8f3d0e261c244d88085162a41241e583f315ed021606481b10cfe18a45db8f3d15ee02b45818085118e02ec5908629176e2f1c21c8b0c810b120c260870b0dce1c4c39b870f0e9e02dc006840313ea10ac04d82b3146e2c8439c842d0aee428c36186970e4a45240428f75081503260d8867f0c522edc79e87130eda01e44d840ad815a031a03cc0791635031e0d8867f0c522edc79e87130d8e26c417f90d1163612a409c903f155902b61fb81b10cfe18a45db8f3d0e261c244d880ad163610948688739162a1c9482491af041902b60d8867f0c522edc79e87130eda26c403cc7df164101d600b804b861e23dc0069111209605b4002829b179a012c0068271038a002c00080b70e0a1b2c7e187c705761e8c10c8ca302460d9c6fd925701dd012e0068271038a001488888f716fe412c5e6816d0016000438286cb1f861f1c02583f110c6099c0d5404b8c9a1f1428a84fb17ee03342944047895a1c12017c1e31925002e0068001015a005c03c90710aa2096c0058c890a0a07fc112802f000a02dc07180ef04da16ea005c017001a000402380ad06ee060c02881df06c201e416182251b8a0a1c0054047829a00dc00b800d00a2077c00083810e461b74056821b044a38c42a880748063187c00bc117001b13c400b83f5001a27cc002800d0242000457b800715f21da43329083001a03b47b28005002e0034000931f14ce00c200bc017001a03b200bc37700b2005c025810a802f018c0029083019200e43cc8451018e0034316812100b20004023811d021e199480c865b07e6005c120411d96fa056c1a5830325f208ea025c7bd0096444c126410b8306042a025c00500721e64008824d05323112023c005001a042c08e813f008e012c477808900c6279c5e3911313ee3064126413f800a088208ec00d063205bc984410b827e047400684f1019200e4090800526ee18b43cc81cd145a052c46e810b06c602242a685f6823b045c64c8005023a33140ae88e119ad057608e8cc519aa037c0028a650db21e142b78507178632da069c29b01a5052e0008bfd015904fe0a68ccd027e001402f82f3197904fe00684f1145a00144ea937705ae2a644b981f726f504761118cd481df47fc88240e3816e0d5a06fc0df0002001409186f503060014071937b05e6084c148811c81c7018c11780e303060ddc0188ca481c7018c117818306ee00043e987312181037e000800509ca048c37a80ad20e2038c5fe88fb01de037a08ec00504264dec0a582f3061e0a2c3c5829b023a3d8a067c1ed02ba3d9409f80cf031232ec5ac415d827e033c16f413fa0660572093cb4916624a9c46c410d9d62018a083c345024d03960db90bd1eb1033e0d481e701ca48ec00087c31172033c2a583bb0342018c7ec859d0066166c6228265034a082409f40cf80021f0c07288b9155e3f640f3923b0f2e033c3cc810d00960b12067c31504da054c01c932b03b63114659833f16a2085406784f304d6392c1128d2281cb06a40dc81a9031203940d08f65006623f2072c1a92066062489381a903ce3d941198f7b0cb2087443580e5020e0ae4294854d0056114a10ec0010f86087482783830742229c62d4233835240cc7b28189045b00043338008843b024471b41e783ce07b60dc81a883cf05742a886ed1889074e5ba818e828b05141fa818e828b0f1405982b7028a40720d4c013035231120c3c18700c506a6000855103a606a40f3815d03120024048803f0b62209c0f680991eca43dc32941d38af206a40e941fb9f1a063a0f3cc4d02b9079637b8c4483a706240c78091188906a60ae8c4d02ba00046228cb30aa23aec03187bd062a04440c481a9031e3ef469986b91a460bf40c641a98f7a0fd20c7c7ff0011062e4cb846883131a44627803308a600ac1c1813482bb000403d413580024a0403d411d8e321bac33a8e19043a397203acf1b267a32b2004c0630012) (ReplayFast.packedGroup 6 0x4218419d80021262074c42701d1065600088ce830b109c65841838002097a0c0c00114c105f62138b9e82eb00044544171884e15720b6c00116a905ae2138bd682c70004430415d80023ef20a6c0011081052e0008a8c829300042d84147800220aa0a2c001033904fe0008aea827b00049d6413980023f7a099c0011205048e2138740824300047ec411d884e1d5208cc00116ad044e00087768217000459c4105884e1fda078c427169503be213864281db109c2f340e380023672070c4270c39037e000897c81a700042e640d18002402a064c4270c89031e00088c2818b00042ab40c3884e205205bc001049102d600082448047109c01140a78002225a052c00111250286000888e80eb109c27d40418002234a018c00111ad009e00088768037000445240178002223200ac0011165003600088b68017000446c400591a20006020800080072cf409e8ab08003000481980028003002c00b8001001a000c031801b218e0b0400293371d62009a006c031002a029428a8017001a4444002800105e60bc4050828b00e9029600b81010063003400b803100ea0a2c00d904b014a07242a88003078e14cc1a59263175502960018017006201d4002836f0036431c16085e9004e00340028b2c80fb01e40ff87a2803701f400b80a50aa2006c1a382910516029a058d333044a30ea053c00d2222005c00289e1057e0bc2052c01700c6006c1a38291014e2f24863823b08a6029400180c5000a02b60668e36814b000422983ad218e02942f48002814b002c00089cb010b38dc09685f300cd006e006904b002e00142c340038002006c001407d80ea00c200dd0c70035012e1488b628037005c160800b000a000400d925f157e06c498587130eda012c20e807d15fa09448f9407d801600040428b73008226a455f800d000a24bc8a18149086e412c03e40858002002c00b8abf000a0b0402089a9125e3fea025c01b009600c400587ff07e60034002800124be4e241a08fc318ea13d408c8e368097006c5808573002e0b04000800b157e001492f81b126161c443c387130e121a2411585950a6e00040058abf16e60ccc002925f03620104421820d1626002c000804110862afc002925f009629541a681328097005c006804b134a021404dc5512665006e00b82c1001a00148258bcf11c6029456189af26161c4c384831b01362c7c115820d1626006c57a409b806202940068bcf00024a6c3e3814701350296343800d179e005c00280010062012c18c8063082e0f2c187809b032a301427e903720821c4c0e0876d0e12129424587dd085a318a04dc001002e155402582c1000a04b436b808f0ace08541b7809b06822f0204dc001002e1554006800506de2cba04bc20b14421d6c50e40858016000454f4083851a29aa03dc00d00f501262aa859d05d622042c1812b15b20c2c031403780f2020c37c80370f46056c75f816b1d0900de3d1815b001a141475f803707021c6438d8f490d3201246fd93630a3e0bdc9a5858d04da09cc1218e53045207740b8404982b63afc00682a10092394c35c8111155e46e438240838df21e8c03c815b1db6020c2828ebf006e0e0438c871b0dd61a643d18505010a37ec9b182f70b1a1f4a042c15b1d7e00340428ec7077e150c21887671ca502167cc8f4101a6394a041c6f90f463b6c0688e850a0a07f43ce4079990a089466540258ba2175430d8661004a43dc7dc8bfb05f1009631a816f0c3201e402885d5004a1e8c90785f10bf2001416086630cae181c13d8aa103660d3c3a180990e1635543ba858f0b3e2d1203cc0510c6a17540b780250c2e1f142e585d10cc201e477387a30cc6195c768859f0b262d1203cc7c521ee0f6c7fc87ff1da101ce019803e80cf0a7c66e40558d1a2042014c0291195004e3468013007e167c9c6857b103d004e940834f036a004c1b287130e161c3c3cd805500ce4ecc0c7841b0a2a0fd2033c53700121a340009153221a00cc4088f6d1186181c30d850d027a478438485df0eea180c23b8b01013e0fec0c284590921016e34684d31ef600cc9d9863900c606ec20b80b322260a742db84b1028901563468f7b0066018c3e09112805306d400983650e1e1b0457d8055164a004c50081b500522c4402d928112760174910405b801200044c1901707a602c42818c2921de1dfa014c00900b62394014405b80024a044c19017032619b202acafb036a004c1b287130e122c942c6884700022c648698b1f0052015405a87b5050a260c08287fd00b626d403c857d118a419c0338b75071601ca03cc0011c460fc4039c3cb091610b47dc80a5089d016e02d8f7e80ab434c0148afb08520154328805b8002002488b86471305015686980290b1a211c57d8b1f036a004c1b287130d661c3c3a78b251402000458882850bbe1f8c0ba89830a6e445c2be938f00aa016c0ff80bc80b7026c0c0919080ab15f488b81bb20860fcc87e87070286314c02a8fc3105e087c9994029964a00a449d400f867e085c0d6400384922b140078b1b000601049c18b8704a63f6a020c00d04fd003e0078ac5208e000c58a8041277a24da020c05b00822c0a007d0d51645000e007807900e62c8c5db800280e743540074003a77a000c007843900e62c3203cc003001e10e458690870d9e2c8c0df831900e7))) (q (q (ReplayFast.packedGroup 6 0x301c0b3846b05a21f4a01ac02d02560cdc02282a5054e06aa014c95f04f209b401a80dd1e7600b4094812b23ae45040a7808708a200a419b8452806b09b44af85e50f7a114a019c5ab04f100460ed81170066004401a403d875208ca008c03d0056016c008803d07061ef45ef803f019e062401c83690226085c29a819b15720e2c3a4842907b2110c082403d80b6004401e87bd17be057c611911308324d44039838307160f4c626816302c2066c8378428807b4ef4008c7bd1eca00e403d820f0022048402780b5222640cc01e404f97be013a02dcf6517be016c044804f831200fc027408984422da40af822116d21ef47b283f317c207f202dd3bd00b61ef45ef83f300e7082c0b6405b87e600aa027c7bd0072004406480cc807b3d2c96286fd016900d6112803c8067045c7528bdf1eca1ef4019804f041e043c75a84c30706282401580350265013e08b8ea500662f7c02781971d4a4ef41c180c500320512027cea5006601a43de8f6517be3ad49de804f0986043c37083831d323d94223871d1d51013e7b28ea51d6a4ef42618ac0806700e45ef807b06d2043c149400d80662b4c027800d2502001a019c58d016d00360198acd001a27a4027805b15aa1ee485f8ad280b7044466081b3001a016c565809f13d201743d8800d00662b344f4805d035e1abc360922115a9016e0068033159a27a455e801915a61ee456a40338066013c7af842d00b606cc006843921aa2b3c6488ad702762aec3af86c92751016e823804e8067013c21c808900661ab4362904715ae2b3c039800c8067013c06b805b000e27a4435800d14ea03dc0278439006606bc5678095145e0264046409586a6027482381b302761b340bd86e90df6075a046c00d017a027c3998aca8113435402740738366324409d93a880b727a40278ad50386016455e804f0d9e06cc0aa800d250212e456986b51595013e0068abd15a2013c53c801902e9013e00480b68067200400640278b36013a011c4e703d9003e0dc80b7000305bc00780011572008a000c6cf0001003e367800f00030d14000400f80a2003c36781bb069222041758f6d13c2040c02d8169092e0fcc0c7400f83762cfa000c009004e05bc0dd816902860d2435082e925ea00cc00081bf031a003a000c16f063204dc160835f00021c4c3848fdd085a0dd2019c7e5018d009e0b781bb02d2050c1a486a105d20d4418c92f504220b040e3835f00021c2c004802700e2128c1f980c71f860562013c701163a28d45558b13150a15fc0c6860f1a321784580877504060ffc11d8f411269008e0dd816f167e0d2200bc0e30c46005c100401d803a152c00c8009046e045c0c483bb0b3a166c7e081ed034a03e408b80cf031200247b281e5036604645958041188a02647a582c6803b152c11b811700d20eec37090f702e201cc03180ab143200a200cc01d021a006200ec57d10b6061426d803313c10066013801d003204c4011801d0032009c94083c7007e00242c680630112419c7db81bb10e61e5488f818c81133cc429482c1069a08f41368f410111008e00e8019004e008c02890670f823e32011c131004d0066013802300320eec1b64019804e008c03186731eca02cc01f857d019e01bc00c8529059e0d2c1a6830d0c920252011c02700de15f400c8063016608fc0778528803b009c2be8019014201bc011816b01fe00746c281c4803b135c2be80a100460234013801900de05ac00e83b907e2114c1ea827502f21c12046c57d0032009c037816b003a016461180cf1f1a0ee41dd808d25b2062a046cc23012a0d34029803719661e8c0de82410785008e01380a1014e02346118b750046039c0144023803a0284013808d18463e341dd80630afa167c01f8ba916ea110c067806f003202b40f892630046261a056c34d148232ca046c0a1014e15f4013806f003204ac094808d1b0a118422540a782ca135a050c0a707060282053c11b07910286013813120ce3e34258938d0afa00645ba80a11f6e2ea41c483870b3e008c5f887048047023c7e191b514f6008c0618263087e20e41d540a18712419c97a81cd236a3d040d540958886097493181c08113148403080950299009e0138243007e15f442d8089079202845ca8f65019e163471b85290aa22aa41a6937d051e09b415c81dd00c1028612193cb1a8a449c04483f4812303ec3d84089848635149e58089077202440564089822e009e121802d078e0e541e482c127963514004858d05e609b47988383004e12b46344027a24e14840448061004e025605d822519b5009e01380a1012a029a121c03300c61f043394241a3724da200bc1b5002d00a62138ca6800300040144239800222b2093c001024d08ce21382a88457109c1d3422380020b2210fc001130505862138160843b0004173421b80020b920f7c00103dd03e600080f8842f0004134417f884e05fa10ac42713b5083e0008427041d084e000910c834b109c0d2420d800209ea105c00105290236213808c8403000439a41fd8002108205cc001017107de000861483db109c13241e780020a8a0f1c0010e8d077e213858a83bb000416941cd884e23b20e4c00111b5071621387f08383109c12341bf800222d20dbc0010ccd057e000815e8363000455941ab800208020d3c0010ca506862138816833f) (ReplayFast.packedGroup 6 0x18fa015c141003600443c080da8037018c017806503c20014017812b00ca01640068023002a004400d802b01720cac01b8275068e18d406a80d88057006c0028033022200446c58d5f19ea07d435c8d0b181234b200dc005005e019494080170366006402c800d00660b04112802b06620d7438986b3017e073c00d402b839e00aa017c03300460014008802700c601040179333045e03a43828f7f04ea05747ff81d48083018c0208033002207fc0f98225025a08bc68440418066004463a81cb013500ce4f98029814a001400682c100324a0409f8a031412027c34580e50182016487981c880474a040048023000a0044160802710e600a420b804a80530044002818f027e0f1c015802900662ddc7cc8c1c806700140ff8c9703ea3e6465740298056051409f81b300520032015ca5d003500a600a85f300220cb460e807d23d204b2011c005002a0044160802700ca04a400c928108a61ef4004803f03ee042c23982eb028a1a140ca8a5f036a2d0c014919716562cd4387879b004617cc1438dbf07f236e2011c5df0582093c2fe802307f230cc0fa82a51c05008e77e81f504e6115c70285a70cd23c2200ac015005606e4002801505824a0401181b100222ae40c14023802a0014160800d00560064940804100ae282401981b5232e1c4c3b68685002200fc9c683eb085a008c09381b90366212c4108b3c804700141608015001a00ac00c92810082015c5048033002206d48cb870b0dce1a3482c817f0045015e00282c1002a003401580192502010400887e3176604fc01f803307d606e455c83ae80832d1c0a287e28067001400a800d036a00ac940801905821a148cb87130eda00cc0658b348067001400a800d036a0b048cb87130eda1c3c3cd868500564a0400c85df0c0614fc0198127006b1a3400e4033800a005400681b50582465c387879b0d0a177c301802b25de00cc0dc81b280671c2c37387130d661c3c37d801500564a0400c8005001a0b042c68ffb1656298c04f82e900462a3c11485e30c821ec2015c887000a005400682c1000206cc019801f15e9008e0208a09147e2a3c2c88b2b00322bd200fc6910039005600f8015217e06ca00fc0150366001c00880050582009c006801f027a078c00c87e31766034402e938d20a2060408382f2803f001401687f8803b0044627401582a60044002858d005a0bcc1368e370aa20f3c79881c900c10046008859d099d00460048015003204fc08d83b70a9200442ce859b000a01441c4801d003e01b40d281df004603340038c810056060402e87f88057167400280270c42127c0be84db0322064c02b8c31014607aa011c015003e00142a48051023614540ef842d003a006400880090582009c7db800f021604740d181b300d632040a2820d16862cd459e82b51691007e002805108990076002801502360edc084859b0b3a008c1c485490a2a0044013801d20ce43dc091815700c6007c10a401d800a005408d83b70ed50056013808680230454002400b8016424c00a4005806a00640048027005600341a7811700b206240678405002e007400280071982004428481450d0a465c0338b2b0082027c08f8b5d01ea03cc049406782323d92002c01d007e045c0c480cf002e009c0158405001a00d400c800900de01a40db81450022465c284870f0e261d3c37d8709077e0e547b283790e321c7c39287450eb200147fe820d25be2d0c832885b16562cd411c8a951692027c07e90f1059646742334005822200fc0068019001211547dc822b24fe1204216807f0986019c20f800510962ae40054067965204ec246401d806a006408b8189045a003400481450d0a033c02c802b003a3d941068b43004e1014595809f22a1012e00c93cb001227cc2be806515ea01c49a4831f0bde231201ac065022d009e0338027006a023c7a58fc30de602bc00c89f3194230ec99982271946470c2c4833f02b900d601380670e0a31d4096804b00323dec4f98bdd03f2018c2199113130e3e64474829105d200d409c404b804e019c004804b17ba271409f404b804e1c14627868d0096269403992f511c101ce0048063133202140a2404b804e1c14031812d001226640a28c4f0d1a012c1f1402780e6014403b8705004e02240c7808327660f8a044c089004e01dc039870500c6166c2ce80670a96152417882eb0eca003c26d90671f6e08ec5f88b9309ba2842044c02700ee01cc38280630b3616740288067024a020c0c7854b0a92038426d80a31c6e17b411d9067224d020e85f81771349009e03b807300c6261c00c911301d601447af802708a501de03980511e962fd400c85272046114a039c11700cf019c5ef811a80cf019400c8f4b0e0a00240968067005a04ac03181292502313c2db868d028a0f9c025c04b0069019e0328019001231140c481b680671af401940658352019c03980390226067c03d8135031e15f4044808d081e08fc229805110b6019403b83e880cb13ac27283dd0ace012c5b1808300ca0542046c0730072040403d8067026a063c2be82c110b600fc16690f72599022609a808789b2063a03bc495089501ce03b804501a604d40fd406780f60004067405b80020bca027cc49189500d603385f31c6d00ce13793008053257c13c826d005a00cc014844f17be056c01c803500d2)) (q (ReplayFast.packedGroup 5 0x4134299929107ae0f54010807502e60e2c01d4007800e0bcc0ce4007801e0004175800b055a001c031857f1359003e0d481168017002c0d481170017001c86982eb001600440078019068e005430d84da8033003c1a640158d1a002c17593b30cc240b4076400d89fe408a005c00700b62ae41a6400780060054005857d10b6434c003800d002205bc01f8103057e4194031808b208204ac10e401185e648ec0084015a1a607bc004401180be317a006c00b0006004400c82d107ea0034054801b002a05bc1884015802a275200dc00b05a2434c71f828305e60004214400d80160b4400490d300190066008800b000e000c3c0900f16c6013400c857d083241347b381d904660fd200cc00b0f02002486980030762052410f81bf065e0fd400ac36900f900460058009000e434c15280110b5e005410983b102920b746594015800615f442d87610bb10046023801121a6002426b83b08023001c15282788017002c023800b0a4e001c008807b07a247f45d08ebb02060122008c00b0962045c008800307e216742cd800706024e4c1798fc300f2003c60d821b03e6010a008c003001612c41f8859b215212f47e18300801b0ec48698213043e170434d400b8012434c031911303dd001e17581a905d6045a002c1490011000e00e80070006019483380270d22074a001c003003e0054008800b000a00242618ae0800b007c0018011000a002c61d80072502003c0a5400b800a001c00d800305d200448654003800a006c00382e900060c240028007001a006c174800322ca08d40f081b3047e0cc4034806f02b600d40774003800a001c006834f2502006400f801b05d2005400882c1004e002c3de8009007e4e340a2823921ee14d41068b43166a06d49318b2b01fa465c04f870f0e161a7c37d86e7026e43c40eb823f023a092c0a38231062e000a005c007000a006c005812f0281002e02c8035000a006c00382e9250200640048239028a00449c6806900de04ac006801f0582009c00b81b3232e1c4c38586c70d661b9c380844b02fa10b47a2806b04b2051c19881ad012225ec1018231174a002a00fc9f30052001e00a8023003e001a011c01100c6266400d8005005a31d42a88219002a0dbc8934007800e078c23e8b5900ba00c200dc01b05e6001200dc063004a00ac00d81b90699006e01580250afe008c00d8517000a009c1cd82eb03720ab415780f10c160d1a015c0250036008c00280150002111c13a8a3d22a64b32012c005002200ac0009281004a079a015c023003600440139281028200ac7db802500a6111c03e849b0392025c6a840258046001400a868d004a) (q (ReplayFast.packedGroup 4 0x4e9c48006800b002438280630462000c80b88f70432434c02181f30009002600582f10002001c148801300aa0d2c4d2800b0b92004c00182f120ce405c00890d30c4a00240a4800d0161004e00c938d0012001c00983410632018c869800b05e2000400b82c11f6e2fc4104801b003a087c0df81490426031c2e1860d0eae17cc1e7401d8016172400182f1002200741028232803b002c17880010022434c00e81a315c1007600582f10002434c04b93231901006e00980630006002c1788001000e0d0400c938d1f6e2fc410485c90012004486981d1003602c40a4803d2645006e001911323f20fca00cc00700260d0414880630afe002c17880112766220425b90230b3a149426f820720ce06aa009c31900c615fc869800b05e2000400b801106961a34004859f031a06fc1098537276614543428223002622bc20d81a6802b2e941a5400b800e1ebc001800b04ae0a9412a8015071a41740c3401580060fc401d8fc3030d002e00183f5002a1544005800705d2434c9688e36802b000c1c6838b002a06840f48a51007d0056001838b000e0ba4869800b25a200243d79009029214845288199002a023c0d5401587e6000a005c003009e002c008838d096200fc15f81a103320f5c5ba401187ea000a005c0070f5e000c15582ad108a) (ReplayFast.packedGroup 2 0x16e000c819800f00160bc40008011000e018c0028113033e0da40958337007201140d580df00120a4400a8ba500aa0542004c00b05e20014000801100262df40ad400580160bc40008007001223dc0028013001a0a5c028821c801b002400980050e0a23dc00582f100020044040800d0439)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29086 : (runProg 6 (evenMask 217) (s29086,get4 s29086 0) p29086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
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
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h70 h74 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s29086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4238 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z995 u24 24),(R (R Z5276 u36 36) u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1984,(R Z6436 u110 110),Z1984,Z1984⟩,⟨Z3095,(R Z7368 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z200 1),Z4747,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1305 18),(R Z5611 u36 36),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6718 u70 70),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3269 63),(R Z7639 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4968 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1480,(R Z5764 u36 36),Z1480,Z1480⟩,⟨(R u49 Z2543 49),(R Z6923 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3589,(R (R Z7789 u108 108) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z735 15),Z5114,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6052 u70 70),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2846 127),(R (R (R Z7027 u70 70) u108 108) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4454,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5306 u84 84),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2040,Z6536,Z2040,Z2040⟩,⟨(R u127 Z3164 127),(R Z7432 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4804 u38 38),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R Z5660 u96 96),Z1364,Z1364⟩,⟨Z2347,Z6767,Z2347,Z2347⟩,⟨Z3328,(R (R Z7669 u104 104) u110 110),Z3328,Z3328⟩⟩,⟨⟨Z588,(R (R Z5003 u38 38) u96 96),Z588,Z588⟩,⟨(R u22 Z1505 22),(R (R Z5786 u36 36) u124 124),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2610 49),(R Z6945 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3639,(R (R (R Z7844 u108 108) u110 110) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z755 79),(R Z5145 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1797,(R Z6091 u70 70),Z1797,Z1797⟩,⟨(R u49 Z2920 49),(R Z7106 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4566 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5510 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2119 106),Z6608,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z3228 u110 110) u118 118),Z7568,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4862 u36 36),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1394,(R (R Z5712 u36 36) u96 96),Z1394,Z1394⟩,⟨Z2454,Z6826,Z2454,Z2454⟩,⟨Z3434,(R Z7698 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z646 79),(R Z5024 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1533,(R (R Z5809 u38 38) u124 124),Z1533,Z1533⟩,⟨Z2665,(R Z6979 u70 70),Z2665,Z2665⟩,Z3694⟩,⟨⟨(R u79 Z789 79),(R (R Z5163 u38 38) u124 124),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6164 u74 74) u118 118),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2978,(R (R (R Z7153 u74 74) u104 104) u108 108),Z2978,Z2978⟩,Z3998⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4642 u124 124),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1274,(R Z5554 u38 38),Z1274,Z1274⟩,⟨Z2211,(R (R Z6684 u108 108) u118 118),Z2211,Z2211⟩,⟨(R u127 Z3253 127),(R Z7618 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z460,Z4916,Z460,Z460⟩,⟨Z1411,(R Z5739 u96 96),Z1411,Z1411⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6882,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3500,(R (R Z7725 u108 108) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z691,(R Z5059 u84 84),Z691,Z691⟩,⟨Z1629,Z5853,Z1629,Z1629⟩,⟨(R u113 Z2739 113),(R Z7001 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3745⟩,⟨⟨(R Z941 u17 17),(R (R Z5245 u84 84) u124 124),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1917,(R Z6287 u118 118),Z1917,Z1917⟩,⟨(R u63 Z3025 63),(R Z7305 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4330 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1064,(R (R Z5281 u38 38) u84 84),Z1064,Z1064⟩,⟨Z2002,Z6460,Z2002,Z2002⟩,⟨(R u63 Z3125 63),(R Z7380 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4758 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1311,(R (R Z5615 u36 36) u124 124),Z1311,Z1311⟩,⟨Z2314,(R Z6722 u70 70),Z2314,Z2314⟩,⟨(R u63 Z3273 63),Z7643,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4973,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R Z5774 u36 36),Z1491,Z1491⟩,⟨(R u49 Z2547 49),(R Z6929 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,Z7807,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z743 79),(R Z5127 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1753 106),(R Z6063 u70 70),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u127 Z2852 127),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4474 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R (R Z5310 u84 84) u124 124),Z1129,Z1129⟩,⟨(R (R Z2053 u36 36) u38 38),Z6567,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3177,(R Z7442 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z335 79),(R Z4827 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,(R Z5664 u36 36),Z1371,Z1371⟩,⟨Z2364,(R Z6775 u110 110),Z2364,Z2364⟩,⟨Z3359,(R Z7676 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z599,(R Z5009 u96 96),Z599,Z599⟩,⟨Z1510,(R Z5791 u38 38),Z1510,Z1510⟩,⟨(R u113 Z2624 113),(R (R Z6964 u70 70) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3645,(R (R Z7848 u108 108) u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z760 15),(R Z5149 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z6099 u70 70),Z1808,Z1808⟩,⟨(R u113 Z2940 113),(R Z7115 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4579 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5538 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6632 u104 104),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u63 Z3235 63),Z7575,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4866 u36 36) u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1399,(R (R Z5716 u36 36) u96 96),Z1399,Z1399⟩,⟨Z2477,Z6836,Z2477,Z2477⟩,⟨Z3458,Z7706,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z657 79),(R Z5028 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5813 u38 38),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2679,(R Z6983 u70 70),Z2679,Z2679⟩,Z3703⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5189,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6244,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2991 u42 42),(R (R (R Z7163 u74 74) u108 108) u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4026⟩⟩,⟨⟨⟨Z176,(R Z4686 u124 124),Z176,Z176⟩,⟨Z1286,Z5572,Z1286,Z1286⟩,⟨Z2229,(R Z6691 u110 110),Z2229,Z2229⟩,⟨(R u127 Z3257 127),(R Z7626 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4923 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1423,(R Z5749 u96 96),Z1423,Z1423⟩,⟨(R u113 Z2529 113),(R (R Z6890 u70 70) u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3540,(R Z7729 u110 110),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R (R Z5064 u38 38) u84 84),(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5871 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2750 u118 118),(R (R Z7007 u70 70) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3760⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5259 u38 38) u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1922,Z6316,Z1922,Z1922⟩,⟨(R u127 Z3061 127),(R Z7336 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4390,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1071 u86 86),(R Z5288 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2019,(R Z6486 u118 118),Z2019,Z2019⟩,⟨(R u63 Z3138 63),(R (R Z7390 u108 108) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4774 u36 36) u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1327,(R (R Z5623 u38 38) u124 124),Z1327,Z1327⟩,⟨Z2321,(R Z6728 u70 70),Z2321,Z2321⟩,⟨(R u127 Z3298 127),Z7649,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z565,(R Z4982 u38 38),Z565,Z565⟩,⟨Z1495,(R Z5778 u36 36),Z1495,Z1495⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6936 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3617,(R (R Z7824 u104 104) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z747 79),Z5134,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1758 106),(R (R Z6075 u70 70) u104 104),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2865,(R (R Z7061 u74 74) u104 104),Z2865,Z2865⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4514 u36 36) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1158 88),(R (R Z5464 u36 36) u38 38),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2105 u42 42),(R Z6584 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3200,(R (R Z7472 u104 104) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z344 79),(R Z4839 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R Z5676 u38 38),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6781,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R Z7681 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5015 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u22 Z1514 22),(R Z5795 u38 38),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2635 113),(R Z6971 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3663⟩,⟨⟨(R u15 Z764 15),(R Z5154 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1814,(R Z6128 u74 74),Z1814,Z1814⟩,⟨(R u113 Z2952 113),(R (R Z7123 u74 74) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4590 u38 38),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1259 u17 17),(R Z5545 u36 36),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z6663,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u63 Z3242 63),Z7585,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4871 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R (R Z5721 u38 38) u96 96),Z1403,Z1403⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z6861 u118 118),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3465,(R (R Z7714 u104 104) u110 110),Z3465,Z3465⟩⟩,⟨⟨Z669,Z5042,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5824,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2696 u84 84),(R (R Z6988 u70 70) u110 110),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3722⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z5222 u84 84),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨(R Z1896 u38 38),Z6260,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u106 Z3008 106),(R (R Z7167 u74 74) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4070⟩⟩,⟨⟨⟨Z185,(R Z4714 u124 124),Z185,Z185⟩,⟨(R u18 Z1293 18),(R Z5587 u96 96),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2238 u108 108),(R Z6703 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7630 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z512,(R (R Z4928 u38 38) u84 84),Z512,Z512⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5755 u36 36) u38 38),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2533 113),(R (R (R Z6896 u70 70) u74 74) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3560,(R Z7739 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),(R Z5072 u84 84),(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6012 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),(R (R Z7014 u70 70) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3764⟩,⟨⟨(R u18 Z972 18),(R (R (R Z5266 u84 84) u96 96) u124 124),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6344 u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z3079,(R Z7341 u118 118),Z3079,Z3079⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4430 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5299 u84 84),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R Z2028 u104 104),(R Z6508 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3153 127),(R Z7416 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4780 u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R Z5653 u36 36) u96 96),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R Z2342 u110 110),(R (R Z6741 u74 74) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3320,(R Z7658 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z580,(R Z4991 u96 96),Z580,Z580⟩,⟨Z1500,(R Z5782 u36 36),Z1500,Z1500⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6941 u70 70) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3632,(R Z7831 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5138 u36 36) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),(R (R Z6082 u70 70) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2884 u24 24),(R Z7098 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4546 u96 96) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1171,(R Z5472 u36 36),Z1171,Z1171⟩,⟨(R u106 Z2112 106),(R Z6596 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7484 u110 110) u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z357,(R Z4855 u96 96),Z357,Z357⟩,⟨Z1389,Z5704,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6816 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R Z7685 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5019 u36 36) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1518 22),(R (R Z5805 u38 38) u124 124),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2652,(R (R Z6975 u70 70) u104 104),Z2652,Z2652⟩,Z3689⟩,⟨⟨(R u15 Z768 15),(R Z5159 u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1848,(R (R Z6152 u74 74) u108 108),Z1848,Z1848⟩,⟨(R u113 Z2958 113),(R Z7142 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3886⟩⟩,⟨⟨⟨Z141,(R (R Z4614 u38 38) u124 124),Z141,Z141⟩,⟨Z1265,(R (R Z5549 u36 36) u124 124),Z1265,Z1265⟩,⟨Z2193,(R (R Z6676 u108 108) u110 110),Z2193,Z2193⟩,⟨(R u127 Z3249 127),Z7604,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4875 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,(R Z5726 u96 96),Z1407,Z1407⟩,⟨(R u49 Z2511 49),(R Z6875 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3493,(R Z7718 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z684,Z5050,Z684,Z684⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5828,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,(R Z6992 u70 70),Z2700,Z2700⟩,Z3729⟩,⟨⟨Z925,(R Z5231 u84 84),Z925,Z925⟩,⟨Z1905,(R Z6280 u110 110),Z1905,Z1905⟩,⟨(R Z3013 u124 124),(R Z7171 u74 74),(R Z3013 u124 124),(R Z3013 u124 124)⟩,Z4090⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4737,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u18 Z1299 18),(R Z5604 u96 96),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2249,(R Z6712 u118 118),Z2249,Z2249⟩,⟨(R u63 Z3265 63),Z7634,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4934 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R (R (R Z5759 u36 36) u38 38) u124 124),Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R Z6917 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3574,(R Z7766 u118 118),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z729 15),(R Z5105 u36 36),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z6032 u70 70) u74 74),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2834 127),(R (R (R Z7018 u70 70) u104 104) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3774⟩,⟨⟨Z980,(R (R Z5272 u36 36) u84 84),Z980,Z980⟩,⟨Z1978,(R Z6424 u104 104),Z1978,Z1978⟩,⟨Z3088,Z7350,Z3088,Z3088⟩,(R (R Z4210 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4242 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z5277 u38 38) u84 84),Z1023,Z1023⟩,⟨Z1990,(R Z6444 u118 118),Z1990,Z1990⟩,⟨Z3096,Z7369,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z201 1),(R Z4749 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1306 18),(R Z5612 u36 36),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2295,(R Z6719 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3270 63),Z7640,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4969 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1481,(R Z5765 u36 36),Z1481,Z1481⟩,⟨(R u49 Z2544 49),(R Z6924 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3591,(R Z7794 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z737 15),(R Z5116 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1749 106),(R Z6054 u70 70),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u127 Z2847 127),(R (R Z7028 u70 70) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4462 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5307 u84 84),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2050,(R Z6552 u108 108),Z2050,Z2050⟩,⟨(R u127 Z3165 127),Z7433,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4816 u36 36),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R (R Z5661 u96 96) u124 124),Z1366,Z1366⟩,⟨Z2351,Z6768,Z2351,Z2351⟩,⟨Z3351,(R Z7670 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z589,(R Z5004 u96 96),Z589,Z589⟩,⟨Z1507,(R Z5787 u36 36),Z1507,Z1507⟩,⟨(R u113 Z2621 113),(R Z6959 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3641,(R (R Z7845 u108 108) u110 110),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5146 u96 96) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,(R Z6092 u70 70),Z1798,Z1798⟩,⟨(R u49 Z2921 49),(R Z7107 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4570 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5521 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2121,(R Z6612 u108 108),Z2121,Z2121⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7571 u104 104),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4863 u36 36),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1395,(R (R Z5713 u36 36) u96 96),Z1395,Z1395⟩,⟨Z2465,(R Z6827 u118 118),Z2465,Z2465⟩,⟨Z3437,Z7699,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z647 79),(R Z5025 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,(R Z5810 u38 38),Z1536,Z1536⟩,⟨(R Z2668 u36 36),(R (R Z6980 u70 70) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3696⟩,⟨⟨(R u79 Z791 79),(R Z5164 u38 38),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1867 u104 104),(R Z6167 u74 74),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2988 u42 42),(R (R (R Z7154 u74 74) u104 104) u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4674,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1280,(R Z5555 u38 38),Z1280,Z1280⟩,⟨Z2212,(R Z6687 u108 108),Z2212,Z2212⟩,⟨(R u127 Z3254 127),(R (R Z7623 u108 108) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z465,Z4917,Z465,Z465⟩,⟨Z1412,(R (R Z5741 u96 96) u124 124),Z1412,Z1412⟩,⟨(R u113 Z2525 113),(R Z6883 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3506,(R Z7726 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z694,(R Z5060 u84 84),Z694,Z694⟩,⟨(R Z1630 u24 24),Z5854,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2743 113),(R (R Z7002 u70 70) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3746⟩,⟨⟨Z960,(R (R Z5248 u36 36) u84 84),Z960,Z960⟩,⟨Z1918,(R Z6288 u118 118),Z1918,Z1918⟩,⟨(R u63 Z3037 63),(R Z7325 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4334 u38 38),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1065,(R (R Z5282 u38 38) u84 84),Z1065,Z1065⟩,⟨Z2003,Z6472,Z2003,Z2003⟩,⟨(R u63 Z3126 63),(R (R Z7381 u104 104) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4759 u38 38),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1315,(R Z5616 u36 36),Z1315,Z1315⟩,⟨Z2317,(R Z6723 u70 70),Z2317,Z2317⟩,⟨(R u63 Z3274 63),(R Z7645 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4975,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,(R Z5775 u36 36),Z1492,Z1492⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6930 u70 70) u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3614,(R (R Z7810 u108 108) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z744 79),(R Z5128 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1755 106),(R Z6064 u70 70),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2855,(R (R Z7034 u70 70) u118 118),Z2855,Z2855⟩,Z3831⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4478 u38 38),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1153 u24 24),(R (R Z5312 u84 84) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6568,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3194,(R Z7451 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z340 79),(R Z4828 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,(R Z5668 u36 36),Z1375,Z1375⟩,⟨(R (R Z2369 u38 38) u42 42),Z6776,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3392,(R (R Z7678 u108 108) u110 110),Z3392,Z3392⟩⟩,⟨⟨Z608,(R (R Z5010 u96 96) u124 124),Z608,Z608⟩,⟨(R u22 Z1511 22),(R Z5792 u38 38),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2632 113),(R Z6968 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3647,(R (R Z7851 u110 110) u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z761 15),(R Z5151 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R Z6100 u70 70),Z1809,Z1809⟩,⟨(R u113 Z2943 113),(R (R Z7116 u74 74) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4582 u36 36) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R Z5541 u96 96),Z1235,Z1235⟩,⟨(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R Z6636 u104 104) u108 108),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110)⟩,⟨(R u63 Z3238 63),(R Z7576 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4867 u36 36),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1400,(R (R Z5717 u38 38) u96 96),Z1400,Z1400⟩,⟨Z2478,(R Z6837 u118 118),Z2478,Z2478⟩,⟨Z3460,(R Z7707 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z658 79),Z5030,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5814 u38 38) u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2685,(R Z6984 u70 70),Z2685,Z2685⟩,Z3704⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5192 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨(R u106 Z2997 106),(R (R Z7164 u74 74) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4034⟩⟩,⟨⟨⟨Z178,Z4691,Z178,Z178⟩,⟨Z1287,Z5573,Z1287,Z1287⟩,⟨Z2231,(R (R Z6695 u110 110) u118 118),Z2231,Z2231⟩,⟨(R u127 Z3258 127),(R Z7627 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4924 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5750 u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2530 113),(R (R Z6891 u70 70) u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,(R Z7730 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z5068 u84 84),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5968,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,(R Z7008 u70 70),Z2755,Z2755⟩,Z3761⟩,⟨⟨(R Z965 u84 84),(R (R Z5260 u84 84) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1923,Z6320,Z1923,Z1923⟩,⟨(R u127 Z3062 127),(R Z7338 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4146 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4406,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u86 86),(R Z5289 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2024 u104 104),Z6492,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3140 63),(R Z7392 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z249,(R (R Z4775 u38 38) u84 84),Z249,Z249⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z5630 u124 124),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2338,(R (R Z6729 u70 70) u118 118),Z2338,Z2338⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7650 u118 118),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z567,Z4983,Z567,Z567⟩,⟨Z1496,(R Z5779 u36 36),Z1496,Z1496⟩,⟨(R u113 Z2569 113),(R Z6937 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3618,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z748 79),Z5135,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1761,(R (R Z6076 u70 70) u104 104),Z1761,Z1761⟩,⟨Z2871,(R (R Z7075 u74 74) u104 104),Z2871,Z2871⟩,Z3848⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4522 u96 96),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 Z1159 88),(R Z5467 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2107 u42 42),(R Z6588 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3201,(R Z7473 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z346 79),(R Z4840 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,(R Z5679 u38 38),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6790,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R Z7682 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R Z616 u108 108),(R Z5016 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u22 Z1515 22),(R Z5802 u38 38),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2636 113),(R Z6972 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3665⟩,⟨⟨(R u15 Z765 15),(R (R Z5155 u36 36) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1815,(R Z6136 u74 74),Z1815,Z1815⟩,⟨(R u113 Z2953 113),(R Z7125 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4598 u38 38),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1260 u17 17),(R Z5546 u36 36),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R Z6668 u118 118),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110)⟩,⟨(R u63 Z3244 63),(R Z7586 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4872 u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R (R Z5722 u38 38) u96 96),Z1404,Z1404⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6866 u104 104),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3488,(R Z7715 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z671,(R Z5045 u124 124),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5825,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6989 u70 70),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3725⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z5224 u84 84) u96 96),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1899,(R Z6268 u104 104),Z1899,Z1899⟩,⟨Z3009,(R (R (R Z7168 u74 74) u110 110) u118 118),Z3009,Z3009⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4718,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u18 Z1296 18),(R (R Z5598 u36 36) u96 96),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2240 u108 108),(R Z6704 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3262 127),Z7631,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4929 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R Z5756 u36 36) u38 38),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2534 113),(R (R Z6898 u70 70) u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3561,(R (R Z7749 u104 104) u108 108),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z726 15),(R Z5093 u38 38),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6019,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7015 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3765⟩,⟨⟨(R u18 Z973 18),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R (R (R Z1974 u70 70) u104 104) u110 110) u118 118),Z6404,(R (R (R (R Z1974 u70 70) u104 104) u110 110) u118 118),(R (R (R (R Z1974 u70 70) u104 104) u110 110) u118 118)⟩,⟨Z3085,(R Z7346 u104 104),Z3085,Z3085⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4438,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R (R Z5301 u84 84) u124 124),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2029,Z6512,Z2029,Z2029⟩,⟨(R u127 Z3154 127),(R Z7421 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z300,(R Z4781 u84 84),Z300,Z300⟩,⟨Z1341,(R (R Z5654 u38 38) u96 96),Z1341,Z1341⟩,⟨(R Z2343 u110 110),(R (R Z6746 u74 74) u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3321,(R Z7662 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z581,(R Z4993 u38 38),Z581,Z581⟩,⟨(R u22 Z1502 22),(R Z5783 u36 36),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2594,(R (R Z6942 u70 70) u110 110),Z2594,Z2594⟩,⟨Z3633,(R (R Z7832 u104 104) u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5139 u38 38) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R (R Z6083 u70 70) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u88 Z2892 88),(R (R Z7100 u74 74) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3860⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),(R Z4550 u96 96),(R (R (R Z87 u70 70) u74 74) u82 82),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨Z1181,(R Z5473 u38 38),Z1181,Z1181⟩,⟨(R u106 Z2113 106),Z6599,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3225 u118 118),(R Z7486 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z366,(R (R Z4857 u96 96) u124 124),Z366,Z366⟩,⟨Z1390,(R Z5707 u124 124),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6817,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R Z7687 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z622 15),(R Z5020 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R Z5806 u38 38),Z1519,Z1519⟩,⟨Z2654,(R Z6976 u70 70),Z2654,Z2654⟩,Z3690⟩,⟨⟨(R u79 Z785 79),(R Z5160 u38 38),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1854,(R (R Z6154 u74 74) u110 110),Z1854,Z1854⟩,⟨Z2961,(R (R Z7143 u74 74) u118 118),Z2961,Z2961⟩,Z3974⟩⟩,⟨⟨⟨Z146,Z4626,Z146,Z146⟩,⟨Z1268,(R Z5550 u36 36),Z1268,Z1268⟩,⟨Z2197,(R Z6679 u108 108),Z2197,Z2197⟩,⟨(R u127 Z3250 127),(R (R Z7613 u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4908,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1408,(R Z5727 u96 96),Z1408,Z1408⟩,⟨(R u49 Z2515 49),(R (R Z6876 u108 108) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R Z7721 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z688,(R Z5052 u124 124),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5829,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R (R Z6994 u70 70) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3735⟩,⟨⟨Z926,(R (R Z5236 u84 84) u96 96),Z926,Z926⟩,⟨Z1906,Z6283,Z1906,Z1906⟩,⟨Z3018,(R (R Z7172 u74 74) u118 118),Z3018,Z3018⟩,Z4098⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4738,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u18 Z1302 18),(R (R Z5606 u96 96) u124 124),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2252,(R (R Z6713 u70 70) u74 74),Z2252,Z2252⟩,⟨(R u63 Z3266 63),Z7635,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4935 u84 84) u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1471,(R (R Z5760 u36 36) u38 38),Z1471,Z1471⟩,⟨(R u113 Z2540 113),(R Z6920 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3575,(R Z7774 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z730 15),(R Z5106 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6038 u70 70),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2837 127),(R (R Z7019 u70 70) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3793⟩,⟨⟨(R u18 Z984 18),(R (R Z5273 u36 36) u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1980,Z6428,Z1980,Z1980⟩,⟨Z3091,(R Z7351 u118 118),Z3091,Z3091⟩,(R (R Z4214 u36 36) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4246 u84 84) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1025 22),(R (R Z5279 u38 38) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1999,Z6448,Z1999,Z1999⟩,⟨Z3097,Z7376,Z3097,Z3097⟩⟩,⟨⟨(R u1 Z213 1),(R Z4751 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1307,(R Z5613 u36 36),Z1307,Z1307⟩,⟨Z2300,(R Z6720 u70 70),Z2300,Z2300⟩,⟨(R u63 Z3271 63),(R Z7641 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4970 u38 38),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1482,(R (R Z5766 u36 36) u124 124),Z1482,Z1482⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6925 u70 70) u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3593,(R Z7796 u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z741 15),(R Z5118 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1750,(R Z6058 u70 70),Z1750,Z1750⟩,⟨(R u127 Z2849 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4466,Z35,Z35⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z5308 u84 84) u124 124),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6563 u118 118),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3166 127),Z7434,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4817 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R Z5662 u96 96),Z1369,Z1369⟩,⟨Z2352,(R Z6772 u104 104),Z2352,Z2352⟩,⟨Z3352,(R (R Z7671 u104 104) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z590,(R Z5006 u96 96),Z590,Z590⟩,⟨(R u22 Z1508 22),(R (R Z5788 u36 36) u124 124),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2622 113),(R Z6960 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3642,(R (R Z7846 u108 108) u118 118),Z3642,Z3642⟩⟩,⟨⟨Z758,(R Z5147 u96 96),Z758,Z758⟩,⟨Z1799,(R (R Z6095 u70 70) u118 118),Z1799,Z1799⟩,⟨(R u49 Z2929 49),(R (R Z7111 u74 74) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4574 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5532 u36 36) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2135,(R Z6623 u118 118),Z2135,Z2135⟩,⟨(R u63 Z3233 63),(R Z7573 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4864 u36 36),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1396,(R (R Z5714 u36 36) u96 96),Z1396,Z1396⟩,⟨Z2468,(R Z6832 u104 104),Z2468,Z2468⟩,⟨Z3452,(R Z7700 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z648 79),(R Z5026 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1545,(R Z5811 u38 38),Z1545,Z1545⟩,⟨(R Z2670 u36 36),(R Z6981 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3697⟩,⟨⟨(R u79 Z793 79),Z5167,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1868 u108 108),(R Z6168 u74 74),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2989 u42 42),(R (R (R Z7156 u74 74) u104 104) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4010 u36 36)⟩⟩,⟨⟨⟨Z172,Z4676,Z172,Z172⟩,⟨Z1283,(R (R Z5557 u38 38) u124 124),Z1283,Z1283⟩,⟨Z2214,(R Z6688 u108 108),Z2214,Z2214⟩,⟨(R u127 Z3255 127),(R Z7624 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z471,(R Z4919 u124 124),Z471,Z471⟩,⟨Z1413,(R Z5747 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2526 113),(R (R Z6886 u70 70) u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3510,(R Z7727 u110 110),Z3510,Z3510⟩⟩,⟨⟨Z695,(R (R Z5062 u84 84) u96 96),Z695,Z695⟩,⟨(R Z1631 u24 24),(R Z5855 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2744 113),(R (R Z7004 u70 70) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3756⟩,⟨⟨Z961,(R (R Z5256 u84 84) u124 124),Z961,Z961⟩,⟨Z1919,Z6291,Z1919,Z1919⟩,⟨(R u127 Z3056 127),Z7332,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4370,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1069,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1069,Z1069⟩,⟨Z2015,(R Z6474 u108 108),Z2015,Z2015⟩,⟨(R u63 Z3127 63),(R Z7382 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4764,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1318,(R Z5617 u38 38),Z1318,Z1318⟩,⟨Z2318,(R (R Z6724 u70 70) u104 104),Z2318,Z2318⟩,⟨(R u127 Z3292 127),Z7646,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4980 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1493,(R Z5776 u36 36),Z1493,Z1493⟩,⟨(R u49 Z2549 49),(R Z6934 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3615,(R Z7815 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z745 79),(R Z5129 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z1756 106),(R Z6068 u70 70),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2859,(R Z7035 u70 70),Z2859,Z2859⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4498,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R Z5422 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,Z6572,Z2083,Z2083⟩,⟨Z3196,(R Z7459 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z341 79),(R Z4829 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R Z5669 u36 36),Z1376,Z1376⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6777 u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3393,(R Z7679 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5012 u36 36) u38 38),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1512,(R Z5793 u38 38),Z1512,Z1512⟩,⟨(R u113 Z2633 113),(R (R Z6969 u70 70) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3651,(R Z7852 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z762 15),(R Z5152 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1812,(R Z6108 u74 74),Z1812,Z1812⟩,⟨(R u113 Z2946 113),(R Z7117 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4586 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R (R Z5542 u36 36) u38 38),Z1236,Z1236⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R Z6647 u104 104) u118 118),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110)⟩,⟨(R u63 Z3239 63),Z7577,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z406,(R Z4868 u38 38),Z406,Z406⟩,⟨Z1401,(R (R Z5719 u38 38) u96 96),Z1401,Z1401⟩,⟨Z2479,(R Z6846 u118 118),Z2479,Z2479⟩,⟨Z3463,(R Z7710 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z659 79),Z5031,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5816 u38 38) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2694 u124 124),(R (R Z6985 u70 70) u104 104),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5212 u36 36) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),Z6252,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2998,(R (R (R Z7165 u74 74) u108 108) u118 118),Z2998,Z2998⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨Z180,Z4694,Z180,Z180⟩,⟨Z1288,Z5577,Z1288,Z1288⟩,⟨(R Z2236 u108 108),(R (R Z6696 u110 110) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3259 127),(R (R Z7628 u110 110) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4926 u84 84) u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5752 u96 96) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u113 Z2531 113),(R (R Z6892 u70 70) u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3557,Z7731,Z3557,Z3557⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z5069 u84 84),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5996,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u22 Z2757 22),(R (R Z7011 u70 70) u108 108),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3762⟩,⟨⟨(R Z966 u84 84),(R (R Z5264 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z6332 u108 108),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u127 Z3063 127),(R Z7339 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4154 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u86 86),(R (R Z5290 u84 84) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2025 u104 104),Z6496,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3151 127),(R Z7395 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4776 u84 84),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R (R Z1338 u74 74) u82 82),Z5639,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2339,(R Z6730 u70 70),Z2339,Z2339⟩,⟨Z3317,(R Z7655 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z578,Z4987,Z578,Z578⟩,⟨Z1497,(R Z5780 u36 36),Z1497,Z1497⟩,⟨(R u113 Z2570 113),(R Z6938 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3619,(R (R Z7826 u104 104) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z749 79),(R Z5136 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R Z6079 u70 70),Z1765,Z1765⟩,⟨(R Z2881 u24 24),(R (R Z7080 u74 74) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4530 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1161 88),(R Z5469 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2108 u42 42),Z6591,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3210,(R (R Z7479 u108 108) u110 110),Z3210,Z3210⟩⟩,⟨⟨Z349,(R (R Z4849 u36 36) u96 96),Z349,Z349⟩,⟨Z1383,Z5693,Z1383,Z1383⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6791 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R (R Z7683 u110 110) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z5017 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1516,(R Z5803 u38 38),Z1516,Z1516⟩,⟨Z2645,(R Z6973 u70 70),Z2645,Z2645⟩,Z3680⟩,⟨⟨(R u15 Z766 15),(R Z5156 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,(R (R Z6144 u74 74) u104 104),Z1817,Z1817⟩,⟨(R u113 Z2955 113),(R (R Z7126 u74 74) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4606 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1262,(R Z5547 u36 36),Z1262,Z1262⟩,⟨Z2189,Z6672,Z2189,Z2189⟩,⟨(R u63 Z3247 63),Z7587,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4873 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1405,(R (R (R Z5723 u38 38) u96 96) u124 124),Z1405,Z1405⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6867 u104 104) u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3489,(R (R Z7716 u104 104) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z676,Z5047,Z676,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5826 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6990 u70 70) u118 118),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3726⟩,⟨⟨Z917,(R (R Z5225 u36 36) u84 84),Z917,Z917⟩,⟨Z1900,Z6272,Z1900,Z1900⟩,⟨(R u106 Z3010 106),(R (R Z7169 u74 74) u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4086 u38 38)⟩⟩,⟨⟨⟨Z189,Z4719,Z189,Z189⟩,⟨(R u18 Z1297 18),(R (R Z5599 u38 38) u96 96),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2241,Z6707,Z2241,Z2241⟩,⟨(R u127 Z3263 127),(R Z7632 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4931 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,(R (R Z5757 u36 36) u38 38),Z1447,Z1447⟩,⟨(R u113 Z2536 113),(R (R (R Z6899 u70 70) u74 74) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3563,(R (R Z7752 u104 104) u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z727 15),Z5103,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6023 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2820 63),(R (R Z7016 u70 70) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3767⟩,⟨⟨(R u18 Z974 18),(R (R Z5269 u36 36) u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R (R (R Z1976 u70 70) u104 104) u110 110) u118 118),Z6412,(R (R (R (R Z1976 u70 70) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u70 70) u104 104) u110 110) u118 118)⟩,⟨Z3086,(R Z7348 u108 108),Z3086,Z3086⟩,(R Z4198 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4446,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5303 u84 84),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2038,(R Z6516 u108 108),Z2038,Z2038⟩,⟨(R u127 Z3162 127),(R Z7427 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4782 u84 84) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,(R Z5655 u96 96),Z1343,Z1343⟩,⟨(R Z2344 u110 110),(R Z6747 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3324,(R Z7665 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z585,(R Z5000 u124 124),Z585,Z585⟩,⟨Z1503,(R (R Z5784 u36 36) u124 124),Z1503,Z1503⟩,⟨(R u49 Z2597 49),(R Z6943 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3635,(R Z7834 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z753 79),(R Z5140 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),(R (R Z6084 u70 70) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u88 Z2903 88),(R (R Z7102 u74 74) u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4554 u36 36) u38 38),Z88,Z88⟩,⟨(R u88 Z1218 88),(R Z5476 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2115 106),Z6600,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3226 u110 110),(R Z7488 u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4859 u36 36) u38 38),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6822 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R Z7692 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z634 15),(R Z5021 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1520 22),(R Z5807 u38 38),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2658,(R (R Z6977 u70 70) u108 108),Z2658,Z2658⟩,Z3691⟩,⟨⟨(R u79 Z786 79),(R Z5161 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1860,(R Z6159 u74 74),Z1860,Z1860⟩,⟨Z2965,(R Z7144 u74 74),Z2965,Z2965⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z158,Z4634,Z158,Z158⟩,⟨Z1271,(R Z5551 u38 38),Z1271,Z1271⟩,⟨Z2198,(R (R Z6682 u108 108) u118 118),Z2198,Z2198⟩,⟨(R u127 Z3251 127),(R (R Z7616 u104 104) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4910 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,(R (R Z5730 u96 96) u124 124),Z1409,Z1409⟩,⟨(R u49 Z2516 49),(R Z6878 u110 110),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3496,(R (R Z7723 u108 108) u110 110),Z3496,Z3496⟩⟩,⟨⟨Z689,Z5053,Z689,Z689⟩,⟨(R Z1627 u24 24),(R Z5830 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6998 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3739⟩,⟨⟨(R Z939 u17 17),(R (R Z5237 u36 36) u84 84),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1911,Z6284,Z1911,Z1911⟩,⟨(R u63 Z3019 63),Z7295,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4100⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z4740 u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u18 Z1303 18),(R (R Z5608 u36 36) u38 38),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2261,(R Z6715 u70 70),Z2261,Z2261⟩,⟨(R u63 Z3267 63),(R Z7636 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4936 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,(R Z5762 u36 36),Z1478,Z1478⟩,⟨Z2541,(R Z6921 u70 70),Z2541,Z2541⟩,⟨Z3578,Z7775,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z731 15),Z5110,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6040 u70 70),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3794⟩,⟨⟨(R u18 Z985 18),(R (R Z5274 u36 36) u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1981,(R Z6432 u108 108),Z1981,Z1981⟩,⟨Z3093,Z7352,Z3093,Z3093⟩,(R Z4222 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4250 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1063,(R (R Z5280 u38 38) u84 84),Z1063,Z1063⟩,⟨Z2001,Z6456,Z2001,Z2001⟩,⟨Z3124,(R (R Z7378 u104 104) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z232 65),(R Z4757 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1308 18),(R Z5614 u36 36),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2301,(R Z6721 u70 70),Z2301,Z2301⟩,⟨(R u63 Z3272 63),Z7642,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4971,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R Z5767 u36 36),Z1490,Z1490⟩,⟨(R u49 Z2546 49),(R (R Z6927 u70 70) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3596,(R (R Z7801 u104 104) u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z742 79),(R Z5125 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1752 106),(R Z6060 u70 70),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u127 Z2850 127),(R (R Z7031 u70 70) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4470 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1096 22),(R Z5309 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6564 u118 118),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3175,(R Z7437 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z334 79),Z4822,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R (R Z5663 u36 36) u38 38),Z1370,Z1370⟩,⟨Z2358,(R Z6774 u108 108),Z2358,Z2358⟩,⟨Z3357,(R Z7672 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z591,(R Z5008 u96 96),Z591,Z591⟩,⟨(R u22 Z1509 22),(R Z5790 u38 38),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2623 113),(R Z6962 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3644,(R Z7847 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5148 u36 36) u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1800,(R (R Z6096 u70 70) u118 118),Z1800,Z1800⟩,⟨(R u49 Z2932 49),(R (R Z7114 u74 74) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4578 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5533 u38 38) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2170 106),(R Z6624 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3234 63),(R Z7574 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4865 u36 36),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,(R (R (R Z5715 u36 36) u96 96) u124 124),Z1398,Z1398⟩,⟨Z2469,(R Z6835 u110 110),Z2469,Z2469⟩,⟨Z3456,(R Z7703 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5027 u38 38) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5812 u38 38) u124 124),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2671 u36 36),(R Z6982 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3699⟩,⟨⟨(R Z810 u96 96),Z5178,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6236,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2990 u42 42),(R (R Z7157 u74 74) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4014 u38 38)⟩⟩,⟨⟨⟨Z174,Z4678,Z174,Z174⟩,⟨Z1285,(R Z5558 u38 38),Z1285,Z1285⟩,⟨Z2215,(R Z6690 u110 110),Z2215,Z2215⟩,⟨(R u127 Z3256 127),(R (R Z7625 u108 108) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4920,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1414,(R (R Z5748 u96 96) u124 124),Z1414,Z1414⟩,⟨(R u113 Z2527 113),(R (R Z6889 u70 70) u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3536,(R (R Z7728 u110 110) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R (R Z5063 u36 36) u84 84),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5856,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R Z7006 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3759⟩,⟨⟨Z963,(R (R (R Z5258 u36 36) u84 84) u96 96),Z963,Z963⟩,⟨Z1920,Z6292,Z1920,Z1920⟩,⟨(R u127 Z3057 127),Z7333,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4378 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1070 u86 86),(R (R Z5284 u38 38) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2016,(R Z6476 u108 108),Z2016,Z2016⟩,⟨(R u63 Z3128 63),(R Z7389 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4773 u84 84) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,(R Z5621 u38 38),Z1321,Z1321⟩,⟨Z2319,(R (R Z6726 u70 70) u108 108),Z2319,Z2319⟩,⟨(R u127 Z3293 127),(R Z7647 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4981 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R (R Z5777 u36 36) u124 124),Z1494,Z1494⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6935 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3616,(R (R (R Z7823 u104 104) u108 108) u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z746 79),Z5130,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1757,(R Z6072 u70 70),Z1757,Z1757⟩,⟨Z2860,(R (R Z7036 u70 70) u118 118),Z2860,Z2860⟩,Z3842⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4510,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1156 88),(R (R Z5455 u38 38) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2104 u42 42),Z6580,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3199,(R (R Z7469 u104 104) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z343 79),(R Z4836 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1377,(R Z5671 u36 36),Z1377,Z1377⟩,⟨Z2401,Z6778,Z2401,Z2401⟩,⟨Z3394,(R (R Z7680 u108 108) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5013 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1513,(R (R Z5794 u38 38) u124 124),Z1513,Z1513⟩,⟨(R u113 Z2634 113),(R Z6970 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3661⟩,⟨⟨(R u15 Z763 15),(R Z5153 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1813,(R Z6120 u74 74),Z1813,Z1813⟩,⟨(R u113 Z2947 113),(R (R Z7121 u74 74) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4587 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1238,(R Z5543 u36 36),Z1238,Z1238⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6656 u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u63 Z3241 63),(R Z7584 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4870 u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,(R (R Z5720 u38 38) u96 96),Z1402,Z1402⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R Z6854 u118 118),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3464,(R (R Z7713 u104 104) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z660 79),(R Z5034 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5823,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6987 u70 70) u108 108),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3719⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R (R Z5213 u38 38) u84 84),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R Z1894 u38 38),Z6256,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u106 Z3001 106),(R (R Z7166 u74 74) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z4066⟩⟩,⟨⟨⟨Z182,Z4696,Z182,Z182⟩,⟨(R u18 Z1290 18),Z5581,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2237 u108 108),(R Z6699 u110 110),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7629 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4927 u36 36) u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1444 u84 84) u124 124),(R (R Z5753 u36 36) u38 38),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨(R u113 Z2532 113),(R (R (R Z6894 u70 70) u74 74) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3559,(R Z7732 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R (R Z5071 u84 84) u124 124),(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6000,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u22 Z2768 22),(R Z7013 u70 70),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3763⟩,⟨⟨(R Z967 u84 84),(R (R Z5265 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1972 u70 70) u104 104) u110 110),(R Z6343 u118 118),(R (R (R Z1972 u70 70) u104 104) u110 110),(R (R (R Z1972 u70 70) u104 104) u110 110)⟩,⟨(R Z3068 u124 124),Z7340,(R Z3068 u124 124),(R Z3068 u124 124)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4426 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,(R Z5298 u84 84),Z1075,Z1075⟩,⟨(R Z2027 u104 104),Z6500,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3152 127),Z7396,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z258,(R Z4778 u84 84),Z258,Z258⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5648 u124 124),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2341,(R Z6735 u74 74),Z2341,Z2341⟩,⟨Z3318,(R Z7656 u110 110),Z3318,Z3318⟩⟩,⟨⟨Z579,(R Z4989 u124 124),Z579,Z579⟩,⟨Z1499,(R (R Z5781 u36 36) u124 124),Z1499,Z1499⟩,⟨(R u113 Z2575 113),(R (R Z6939 u70 70) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3620,(R (R Z7830 u104 104) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z750 79),Z5137,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1786 u36 36),(R Z6080 u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2883 u24 24),(R Z7096 u74 74),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3854⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4538 u96 96),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 Z1162 88),(R Z5470 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2110 106),(R Z6595 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3216,(R (R Z7481 u108 108) u118 118),Z3216,Z3216⟩⟩,⟨⟨Z353,(R (R Z4850 u38 38) u96 96),Z353,Z353⟩,⟨Z1388,Z5701,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6811 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R Z7684 u110 110),Z3412,Z3412⟩⟩,⟨⟨Z618,(R Z5018 u36 36),Z618,Z618⟩,⟨(R u22 Z1517 22),(R Z5804 u38 38),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2647,(R Z6974 u70 70),Z2647,Z2647⟩,Z3686⟩,⟨⟨(R u15 Z767 15),(R Z5157 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1847,(R Z6148 u74 74),Z1847,Z1847⟩,⟨(R u113 Z2956 113),(R Z7127 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3883⟩⟩,⟨⟨⟨Z139,(R Z4610 u38 38),Z139,Z139⟩,⟨Z1264,(R Z5548 u36 36),Z1264,Z1264⟩,⟨Z2191,(R (R Z6675 u108 108) u110 110),Z2191,Z2191⟩,⟨(R u127 Z3248 127),(R Z7603 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4874 u38 38) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R (R Z5724 u38 38) u96 96),Z1406,Z1406⟩,⟨(R u49 Z2509 49),(R Z6868 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3491,(R Z7717 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z678,(R Z5049 u124 124),Z678,Z678⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5827,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6991 u70 70),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3727⟩,⟨⟨Z922,(R (R Z5226 u38 38) u84 84),Z922,Z922⟩,⟨Z1901,(R Z6276 u108 108),Z1901,Z1901⟩,⟨(R u106 Z3011 106),(R (R Z7170 u74 74) u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z4087 u38 38)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4734 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1298,(R Z5600 u96 96),Z1298,Z1298⟩,⟨Z2248,(R Z6711 u118 118),Z2248,Z2248⟩,⟨Z3264,Z7633,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z518 15),(R Z4933 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1469,(R (R Z5758 u36 36) u38 38),Z1469,Z1469⟩,⟨(R u113 Z2537 113),(R (R Z6900 u70 70) u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3572,(R (R Z7761 u108 108) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z728 15),(R Z5104 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,Z6027,Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R (R (R Z7017 u70 70) u104 104) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3773⟩,⟨⟨Z979,(R (R Z5271 u36 36) u84 84),Z979,Z979⟩,⟨Z1977,Z6416,Z1977,Z1977⟩,⟨Z3087,(R Z7349 u110 110),Z3087,Z3087⟩,(R Z4202 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4450,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1086 22),(R (R Z5305 u84 84) u124 124),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2039,(R Z6526 u118 118),Z2039,Z2039⟩,⟨(R u127 Z3163 127),(R Z7430 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4783 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1363,(R Z5659 u96 96),Z1363,Z1363⟩,⟨(R Z2345 u110 110),Z6764,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3327,(R (R Z7668 u104 104) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z586,(R (R Z5002 u36 36) u96 96),Z586,Z586⟩,⟨Z1504,(R Z5785 u36 36),Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R (R Z6944 u70 70) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3637,(R (R Z7843 u108 108) u110 110),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z754 79),(R Z5144 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1796,(R (R Z6088 u70 70) u110 110),Z1796,Z1796⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7104 u74 74),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4558 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5477 u38 38),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2116 106),(R Z6604 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z3227 u110 110) u118 118),Z7567,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4860 u36 36),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1393,(R (R Z5709 u36 36) u96 96),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6824 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R Z7695 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z645 79),(R Z5023 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1532,(R Z5808 u38 38),Z1532,Z1532⟩,⟨Z2662,(R (R Z6978 u70 70) u110 110),Z2662,Z2662⟩,Z3692⟩,⟨⟨(R u79 Z788 79),(R Z5162 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6163 u74 74) u118 118),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2966,(R Z7149 u74 74),Z2966,Z2966⟩,Z3994⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4636,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1273,(R Z5553 u38 38),Z1273,Z1273⟩,⟨Z2210,(R (R Z6683 u108 108) u118 118),Z2210,Z2210⟩,⟨(R u127 Z3252 127),(R Z7617 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4912 u38 38),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1410,(R Z5738 u96 96),Z1410,Z1410⟩,⟨(R u49 Z2518 49),(R Z6881 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,(R Z7724 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z690,(R Z5054 u124 124),Z690,Z690⟩,⟨(R Z1628 u24 24),Z5831,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2738 113),(R (R Z6999 u70 70) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3741⟩,⟨⟨(R Z940 u17 17),(R (R Z5238 u38 38) u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1912,(R Z6286 u118 118),Z1912,Z1912⟩,⟨(R u63 Z3024 63),Z7304,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4106⟩⟩,⟨⟨⟨Z194,(R Z4742 u38 38),Z194,Z194⟩,⟨Z1304,(R Z5609 u36 36),Z1304,Z1304⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6716 u70 70),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3268 63),(R Z7638 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4957 u38 38),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1479,(R Z5763 u36 36),Z1479,Z1479⟩,⟨(R u49 Z2542 49),(R Z6922 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3579,(R (R Z7780 u104 104) u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z732 15),Z5111,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6044 u70 70),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2841 127),(R (R Z7021 u70 70) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3799⟩,⟨⟨(R u18 Z986 18),(R (R (R Z5275 u36 36) u84 84) u124 124),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1983,(R Z6434 u110 110),Z1983,Z1983⟩,⟨Z3094,(R Z7355 u104 104),Z3094,Z3094⟩,(R Z4234 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29086 ok29086)
