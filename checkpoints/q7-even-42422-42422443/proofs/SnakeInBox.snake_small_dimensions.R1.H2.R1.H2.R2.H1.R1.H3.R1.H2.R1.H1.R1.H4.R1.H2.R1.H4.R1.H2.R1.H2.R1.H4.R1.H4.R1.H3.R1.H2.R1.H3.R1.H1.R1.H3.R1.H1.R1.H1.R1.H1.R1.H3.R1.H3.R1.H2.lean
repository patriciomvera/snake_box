import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32248 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 8117513229723985657876) (lf 57349)) (node (lf 1319055) (lf 8265069165716397735952) (lf 1319055) (lf 1319055)) (node (lf 44535120453641) (lf 981884780365381686) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250187) (lf 122610311200838) (lf 16846250187) (lf 16846250187))) (node (node (lf 900799099506311300) (lf 3375473) (lf 828760191998033970) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 113257751363608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396644407632502259728) (lf 119854821228628) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 112434528969722038816768052) (lf 7231754255613330292744) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10035389081661512728588) (lf 12080930868) (lf 9003056044246666379320) (lf 10035389081661512728588)) (node (lf 64325255864341) (lf 8265123215508996046876) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 1044912086343999500) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 1044909887320539144) (lf 1007735) (lf 1007735))) (node (node (lf 31337759285257) (lf 1008926174237950042) (lf 115454224498758) (lf 31337759285257)) (node (lf 138001260109995) (lf 14362001492) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 882810542271004722) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 909804095912099852) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335431) (lf 3211601) (lf 828753595599355942) (lf 1335431)) (node (lf 4362346525) (lf 900805692213133336) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 900825484228100160) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 14497079376) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3375485) (lf 990889780731052082) (lf 10403029131)) (node (lf 131403384938639) (lf 105563585773596) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 115461539487826) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 7231871349203642138632) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 1597524) (lf 118760812396604) (lf 5570453523)) (node (lf 31339772796967) (lf 100067638165556) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321755) (lf 81370236370964) (lf 6510321755) (lf 6510321755)) (node (lf 1958111) (lf 1044953869933412360) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 6862891436130552741904) (lf 945866977925791818) (lf 6107389979)) (node (lf 1564735) (lf 837765196256067630) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 122610043519032) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 9002758786880050085908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 1098969576328790054) (lf 9463472261)) (node (lf 1466531) (lf 983064) (lf 1466531) (lf 1466531)) (node (lf 14832722117) (lf 927851480038883400) (lf 14832722117) (lf 14832722117)) (node (lf 70926084153425) (lf 1004423677276291154) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1206980094371930116) (lf 810727102260609040) (lf 1098979471933276216) (lf 1206980094371930116)) (node (lf 11289920815357227335731) (lf 7896017197248293535772) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 64327672045589) (lf 118756383383560) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007731) (lf 9002812823478508863496) (lf 1007731) (lf 1007731))) (node (node (lf 46732801187861) (lf 107214463991860) (lf 909834881834991684) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 119858981978166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 105013293449236) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 8559955859918876213260) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537050976269) (lf 117657408552976) (lf 115455969345616) (lf 33537050976269)) (node (lf 17248559289) (lf 864790092555223092) (lf 17248559289) (lf 17248559289)) (node (lf 16040927463) (lf 127556167467068) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 8117396136133673811988) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 882798990822244394) (lf 11208302727)) (node (lf 1035923583015338118) (lf 864793387331960856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130856783569098) (lf 981897974504915022) (lf 130856783569098) (lf 130856783569098)) (node (lf 16577896691) (lf 134155385634932) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 119859854393368) (lf 118759604486200) (lf 5301739535)) (node (lf 1482805) (lf 900805693018800156) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 882810539720867852) (lf 123709622509769) (lf 123709622509769)) (node (lf 8658001981) (lf 945830694041911304) (lf 8658001981) (lf 8658001981))) (node (node (lf 1677910023) (lf 109964249694280) (lf 972892981386952772) (lf 1677910023)) (node (lf 106115288719541) (lf 123158187999296) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564942040) (lf 990896932522786854) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293449) (lf 828739304498331660) (lf 3293449) (lf 3293449))) (node (node (lf 8117288054694580748428) (lf 819734302656217104) (lf 9003056058540317540434) (lf 8117288054694580748428)) (node (lf 13490495621) (lf 8855401024664405458996) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404873) (lf 990899676537126980) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 8117450179329202356244) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 118757188796436) (lf 90119)) (node (lf 1269903) (lf 1008885487811330064) (lf 1269903) (lf 1269903)) (node (lf 57729259970569) (lf 8855446061760190873654) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194667) (lf 111063492853834) (lf 7584194667) (lf 7584194667))) (node (node (lf 109960827576452) (lf 3506545) (lf 882803388063383602) (lf 109960827576452)) (node (lf 25841409253391) (lf 8053751832) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 981902374564741206) (lf 1728595) (lf 1728595)) (node (lf 134706416615604) (lf 630578721870413832) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731940489) (lf 12482797626) (lf 945863679390810172) (lf 9731940489)) (node (lf 7852171285) (lf 98967723868206) (lf 7852171285) (lf 7852171285)) (node (lf 138003542139035) (lf 860278798225293332) (lf 138003542139035) (lf 138003542139035)) (node (lf 974943) (lf 972888579313844232) (lf 974943) (lf 974943))) (node (node (lf 10330428896601853558792) (lf 123156242038880) (lf 7248412742) (lf 10330428896601853558792)) (node (lf 1126004372998078634) (lf 983124) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892515) (lf 118760075051058) (lf 1892515) (lf 1892515)) (node (lf 3244315) (lf 118756651696140) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3342673) (lf 882796790993616934) (lf 1597587)) (node (lf 6509830169) (lf 11677319192) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 900825486644019264) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 120952655151184) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3506557) (lf 990910677223440434) (lf 13624270987)) (node (lf 1974447) (lf 117658213859356) (lf 1974447) (lf 1974447)) (node (lf 981902380672499858) (lf 860264503768612872) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 765686707470549000) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 15033720928) (lf 14496170044) (lf 14161191059)) (node (lf 30239992635415) (lf 113261777895476) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 105013293219860) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 990866692060708872) (lf 1056889) (lf 1056889))) (node (node (lf 12550643867) (lf 8043483056850111528976) (lf 1098989367538090058) (lf 12550643867)) (node (lf 516143) (lf 7084369478396991160372) (lf 516143) (lf 516143)) (node (lf 827461) (lf 107764957872188) (lf 827461) (lf 827461)) (node (lf 3309861) (lf 6789203541226405904404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 118758396756006) (lf 13221601413)) (node (lf 160535408967684) (lf 900818886352863256) (lf 160535408967684) (lf 160535408967684)) (node (lf 14765605060) (lf 927851482454802504) (lf 14765605060) (lf 14765605060)) (node (lf 13577380161132323209296) (lf 1098993765584617535) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1155211) (lf 963877532305375248) (lf 972885284000137272) (lf 1155211)) (node (lf 100617462112403) (lf 7084369465202851627036) (lf 100617462112403) (lf 100617462112403)) (node (lf 12544308438262509764628) (lf 1044909887320743944) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8255332411) (lf 7453313342881852227592) (lf 8255332411) (lf 8255332411))) (node (node (lf 83418980840616371454885892) (lf 107214598209590) (lf 107759387852868) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 1098959680724262932) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 7231925394598193938444) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 9664659472) (lf 14496399440) (lf 85835946946058649289785356)) (node (lf 581699) (lf 8265042163909842763828) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 134153237332028) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 882786895388966932) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3342691) (lf 93465736691754) (lf 1122313)) (node (lf 32438747488267) (lf 1008911876090232856) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998050958) (lf 8265105228598277226574) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 122610311331932) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 13087506460) (lf 1098979471933440056) (lf 13892722831)) (node (lf 64325255864371) (lf 927827290783072284) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159866687688) (lf 909832137485139980) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852499005) (lf 74774038937608) (lf 7852499005) (lf 7852499005))) (node (node (lf 5838921751) (lf 981897981551394894) (lf 9002956971651933814852) (lf 5838921751)) (node (lf 12416630964) (lf 13422461000) (lf 12416630964) (lf 12416630964)) (node (lf 1153045214564909216) (lf 860288695306485802) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244301) (lf 909804095509331980) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489035404) (lf 7379562399781945344016) (lf 1099005860212736104) (lf 990879889489035404)) (node (lf 56630687948871) (lf 7379562420672666271798) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110461640) (lf 107764958199876) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473729) (lf 81369229738004) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 9518817189505810874372) (lf 3293515) (lf 9003001981259928535060) (lf 9518817189505810874372)) (node (lf 1564823) (lf 8265123208911926280208) (lf 1564823) (lf 1564823)) (node (lf 119310502109321) (lf 7600923351756606799930) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211047) (lf 1004423676739420234) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 3375481) (lf 882803388868755506) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 1080983764853276696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 1080983765390327898) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147507) (lf 7453151213295266594824) (lf 8121147507) (lf 8121147507))) (node (node (lf 1204243) (lf 13087801408) (lf 107759387836476) (lf 1204243)) (node (lf 134702591025301) (lf 109962840309806) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407790235) (lf 1004400583371014164) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 9002920909869565952008) (lf 2105583) (lf 2105583))) (node (node (lf 1946378259) (lf 819734300642705424) (lf 120960775323718) (lf 1946378259)) (node (lf 35738222026781) (lf 14362280022) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 97863783407666) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 1098955282677628940) (lf 3473693) (lf 3473693)))) (node (node (node (lf 73733) (lf 3342675) (lf 972885282792177702) (lf 73733)) (node (lf 10805813393) (lf 12885426200) (lf 10805813393) (lf 10805813393)) (node (lf 14698537163) (lf 8265069192104676802624) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 12818677840) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 882806686598266936) (lf 7453250302387237781643)) (node (lf 1974417) (lf 10469965852) (lf 1974417) (lf 1974417)) (node (lf 51132995625029) (lf 105012487749640) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 8117333079141820743688) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 1335416) (lf 134148203872316) (lf 14161240211)) (node (lf 101717107957927) (lf 131953475846196) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 945837291984273428) (lf 6241820701) (lf 6241820701)) (node (lf 8658034801) (lf 6789068428839538032652) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 95667175669776) (lf 990910678834053194) (lf 12550627467)) (node (lf 1564847) (lf 819754096281436212) (lf 1564847) (lf 1564847)) (node (lf 134155989721284) (lf 12818448444) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227943) (lf 9002812830075578630164) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 7453313361573549899818) (lf 1006706695)) (node (lf 56628540203047) (lf 981883680853491736) (lf 56628540203047) (lf 56628540203047)) (node (lf 120959836651660) (lf 8265105225299742343240) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753663541480) (lf 122610312216668) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1187981) (lf 548888) (lf 9002893914660080746552) (lf 1187981)) (node (lf 102816619585683) (lf 837755298235498524) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415315) (lf 860268902083624972) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 8117396129536604045320) (lf 16846250203) (lf 16846250203))) (node (node (lf 810733704834072708) (lf 864793393975787578) (lf 8117477227315245695044) (lf 810733704834072708)) (node (lf 66524279136309) (lf 123157785346106) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 860288695038050342) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 9002812825677532119052) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 7379508356586416799760) (lf 1098999263142838352) (lf 86322065875085)) (node (lf 1663171) (lf 8043708256622689763380) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 107757508788287) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359031) (lf 118757188403220) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 118758664962090) (lf 9739988966106397196292)) (node (lf 1342130966160039946) (lf 981894675969933336) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 62128917192783) (lf 8855419053356566134862) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 127556167499880) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 927848736091652124) (lf 990910677626093624) (lf 13892706439)) (node (lf 3557187605) (lf 8855364982673246896156) (lf 3557187605) (lf 3557187605)) (node (lf 50033349713947) (lf 945860934504169484) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102023849557327932) (lf 882780299124572168) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 14429642887) (lf 119859854393428) (lf 1098997069488488516) (lf 14429642887)) (node (lf 33539064487979) (lf 131954818023496) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 105014769614890) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 1044912086343712780) (lf 3408145) (lf 3408145))) (node (node (lf 221199) (lf 864770301345923088) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 864791192066850870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 1098986069003329604) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 9002920916466635718676) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 7231925408891845099558) (lf 1335429)) (node (lf 8191210140627507527822) (lf 1008885489422041104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118760746287240) (lf 981886979388637242) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449960495) (lf 1098989367538212938) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885902347) (lf 3506553) (lf 1098976173398474802) (lf 2885902347)) (node (lf 11745419407) (lf 95667980976156) (lf 11745419407) (lf 11745419407)) (node (lf 102158438002440724053245970) (lf 105014769737770) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896983) (lf 8117233999950018412552) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570207763) (lf 13825761358) (lf 14496088124) (lf 5570207763)) (node (lf 1098979476296319124) (lf 119858445107246) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029609626) (lf 81370236289044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 74774039101448) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 79172890460176) (lf 120953527566406) (lf 3959644179)) (node (lf 4362575925) (lf 131956428636256) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 105015709057080) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 118756651925516) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 91264834388006) (lf 4630618117)) (node (lf 15101075617) (lf 14362001432) (lf 15101075617) (lf 15101075617)) (node (lf 14698504331) (lf 105561170018368) (lf 14698504331) (lf 14698504331)) (node (lf 62129856913489) (lf 118761350226002) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 118759604322360) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 7084360458003596869660) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 909832137216704520) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466164280) (lf 801715504489578504) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29139004497941) (lf 107214061338670) (lf 127557845188668) (lf 29139004497941)) (node (lf 135802102669479) (lf 109963377180726) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 990873288258060308) (lf 14832853149) (lf 14832853149)) (node (lf 8657969217) (lf 666609716033650700) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 105562780467216) (lf 1044946171472969802) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 7600923348458071916596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 14497079356) (lf 7047274535) (lf 7047274535)) (node (lf 3195179) (lf 7453313349478921994260) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 828755797172748330) (lf 4764852231)) (node (lf 127005875364007) (lf 864791188308672536) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 8855446071655795523656) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 14496399455) (lf 7852679219) (lf 7852679219))) (node (node (lf 1286285) (lf 113262784528408) (lf 101162318086200) (lf 1286285)) (node (lf 8929061901273753084066) (lf 7600923335263932383260) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999917878962176150) (lf 860280996711710732) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8255348845) (lf 882780298319200264) (lf 8255348845) (lf 8255348845))) (node (node (lf 810733704834072708) (lf 1008913531397734458) (lf 990899676335702084) (lf 810733704834072708)) (node (lf 35737953542169) (lf 113262583201856) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471084095471648) (lf 105014501097510) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 828739302619283468) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 8043591143241168617488) (lf 990910679370924114) (lf 121506840682645)) (node (lf 11953940559313576148996) (lf 981883680853753908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 118760410701892) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506491) (lf 1098959680723976212) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205143287027277828) (lf 3244397) (lf 990910676686569514) (lf 9740205143287027277828)) (node (lf 15772016811) (lf 963883575726948376) (lf 15772016811) (lf 15772016811)) (node (lf 53331750363153) (lf 1080977168320561230) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121131093) (lf 134148204101727) (lf 8121131093) (lf 8121131093))) (node (node (lf 9346855575561) (lf 1008913529384468508) (lf 8560280143281303289912) (lf 9346855575561)) (node (lf 33538930286613) (lf 1080949679992766492) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 122610043158540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 9002893888271801679880) (lf 1056891) (lf 1056891))) (node (node (lf 31337759301653) (lf 981902379597906006) (lf 1098986069003436100) (lf 31337759301653)) (node (lf 94905178124558541550665754) (lf 119860592590926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 1044940128319766570) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 9002893890470824935436) (lf 3522833) (lf 3522833))) (node (node (lf 778263) (lf 8265042144118633463824) (lf 778263) (lf 778263)) (node (lf 44535120453701) (lf 8855337975369133785142) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255266859) (lf 115455096930374) (lf 8255266859) (lf 8255266859)) (node (lf 3293509) (lf 1044916484390387732) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 8560235087493820203028) (lf 90117)) (node (lf 1564833) (lf 8855364976076177129488) (lf 1564833) (lf 1564833)) (node (lf 57729259986953) (lf 8043744286519220420662) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 127550328922182) (lf 16846250155) (lf 16846250155))) (node (node (lf 900799099506311300) (lf 3441009) (lf 828760193340211250) (lf 900799099506311300)) (node (lf 1400973) (lf 119852807913496) (lf 1400973) (lf 1400973)) (node (lf 12396716465226540187664) (lf 1080987063388209236) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16443654372) (lf 630578719991365640) (lf 16443654372) (lf 16443654372))) (node (node (lf 10035389081661512728584) (lf 12080144436) (lf 1098979471933669432) (lf 10035389081661512728584)) (node (lf 4094074901) (lf 981870488727535644) (lf 4094074901) (lf 4094074901)) (node (lf 121510733439131) (lf 105012756578316) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 74774039019528) (lf 1007727) (lf 1007727))) (node (node (lf 84626873552489231146975240) (lf 1008926176385433690) (lf 14496170054) (lf 84626873552489231146975240)) (node (lf 138001260109979) (lf 14630469716) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 105015306485810) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 972888579582279692) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3244369) (lf 828753596270444582) (lf 1597575)) (node (lf 6509830173) (lf 927827290380009496) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 8043681241621995257920) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 14496292944) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 3391869) (lf 1044932977064804402) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 109961632350236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 120959097626716) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 747672310303211528) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 14362001475) (lf 1044946171204288572) (lf 10134659219)) (node (lf 65424767508531) (lf 102266661453876) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555816989) (lf 122605479182356) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 118756383490056) (lf 1958079) (lf 1958079))) (node (node (lf 85232590957988797898440714) (lf 7084252365015470014480) (lf 118760812445770) (lf 85232590957988797898440714)) (node (lf 532543) (lf 95665565368366) (lf 532543) (lf 532543)) (node (lf 893029) (lf 1044940129259290680) (lf 893029) (lf 893029)) (node (lf 3195173) (lf 6789167512429386874900) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 9002956955159259398182) (lf 10000343173)) (node (lf 19596214276) (lf 819754091852234776) (lf 19596214276) (lf 19596214276)) (node (lf 13624713357) (lf 7896134315027861192776) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132323242088) (lf 1044950575089516626) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940491) (lf 878304191582781456) (lf 882806686732550200) (lf 9731940491)) (node (lf 11289920813158069854226) (lf 8264952078723155656732) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327135043605) (lf 122610043125768) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007723) (lf 828737102253850632) (lf 1007723) (lf 1007723))) (node (node (lf 83417800140907063963435012) (lf 963877534721294388) (lf 107757508804676) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 123157516910646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 81371108990996) (lf 778331) (lf 778331)) (node (lf 141303352131776) (lf 9002677717688710758412) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 51129237020685) (lf 119856431841296) (lf 1098993765584617552) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 7600959377255090946100) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 127550328922172) (lf 16577798375) (lf 16577798375)) (node (lf 3457327) (lf 8560117993903508357140) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 972885283060613162) (lf 11208351879)) (node (lf 1035927981061849222) (lf 927847081589604376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 122059683872910) (lf 1008919572671791182) (lf 122059683872910) (lf 122059683872910)) (node (lf 16846332147) (lf 1044956066809110620) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 123158389325848) (lf 990893079265935416) (lf 5301985295)) (node (lf 33538930286643) (lf 8043681221830785957916) (lf 33538930286643) (lf 33538930286643)) (node (lf 123159866687688) (lf 882782499154460684) (lf 123159866687688) (lf 123159866687688)) (node (lf 8657936445) (lf 118756383096840) (lf 8657936445) (lf 8657936445))) (node (node (lf 3691192343) (lf 1008916278633300040) (lf 8117513256112264724548) (lf 3691192343)) (node (lf 105565532897460) (lf 131954281152576) (lf 105565532897460) (lf 105565532897460)) (node (lf 1013431976714764448) (lf 1004423674323501094) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326217) (lf 9002839847275296391180) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084564) (lf 819734305072136208) (lf 1044956074325377116) (lf 990879889489084564)) (node (lf 125907571875973) (lf 8265123228703135580212) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789388489) (lf 1004423676336767044) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375425) (lf 8560172037099036901396) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 1098997066267262996) (lf 155655)) (node (lf 1564827) (lf 1080943082922999824) (lf 1564827) (lf 1564827)) (node (lf 57729796874249) (lf 1008906380142968886) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194661) (lf 111057050402890) (lf 7584194661) (lf 7584194661))) (node (node (lf 1138699) (lf 3539313) (lf 97861904072754) (lf 1138699)) (node (lf 61026049810471) (lf 981902372551442456) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618231379) (lf 8855446079352376918102) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706416615604) (lf 6789068426640514777096) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10805715085) (lf 13087752250) (lf 118760409694268) (lf 10805715085)) (node (lf 101716973740181) (lf 100067235512366) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 860280997248581652) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 8117477194329896861704) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345598984) (lf 702640708586242064) (lf 134148203872326) (lf 10330428900450345598984)) (node (lf 1126004372998078618) (lf 119861129461846) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990891) (lf 122610043469874) (lf 1990891) (lf 1990891)) (node (lf 3277083) (lf 990868890010124300) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 118758396362790) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 12080021528) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 927847081992372288) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 122610311200848) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3539325) (lf 9003001997752602951730) (lf 11476885643)) (node (lf 16174669969) (lf 119857237147676) (lf 16174669969) (lf 16174669969)) (node (lf 1089988771729391762) (lf 860268901815189512) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1112522164304265398) (lf 7231889363602151653384) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12013723795) (lf 15033172035) (lf 120952453726268) (lf 12013723795)) (node (lf 65424633258023) (lf 12080283700) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321749) (lf 81370236452884) (lf 6510321749) (lf 6510321749)) (node (lf 1056881) (lf 1044909887589253128) (lf 1056881) (lf 1056881))) (node (node (lf 14698127515) (lf 8264843985735028801552) (lf 8117513259410799607882) (lf 14698127515)) (node (lf 1581247) (lf 7379517383576880857140) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 107758515421244) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 801722101559345172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 9002812842170206535722) (lf 13221666949)) (node (lf 160535408967684) (lf 927840484519739416) (lf 160535408967684) (lf 160535408967684)) (node (lf 120959836651660) (lf 981894675970031688) (lf 120959836651660) (lf 120959836651660)) (node (lf 13577380161132188991568) (lf 1098993770618060882) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9731940485) (lf 981891930814890000) (lf 8117450199120411656248) (lf 9731940485)) (node (lf 133602945179827) (lf 8043600157037493141532) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 105012488142856) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 828737103596027912) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371656237060) (lf 963877534855512118) (lf 1098986069003124804) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 109963645616186) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1099000914557960212) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 7453286323483111211020) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 6715425569931664982032) (lf 134154915053648) (lf 85837127537679366701088780)) (node (lf 614467) (lf 8855337974269622157364) (lf 614467) (lf 614467)) (node (lf 1108016365787996326) (lf 134148203995196) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3227955) (lf 81368558567444) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 909820588586516522) (lf 13745036271623)) (node (lf 58827831894059) (lf 105561169854488) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412361) (lf 8855401038958056620110) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 1098999268176199772) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 878301993364799516) (lf 972892980581646392) (lf 11745222795)) (node (lf 4094074931) (lf 7896134290838605381660) (lf 4094074931) (lf 4094074931)) (node (lf 15034163400) (lf 76971183169548) (lf 15034163400) (lf 15034163400)) (node (lf 7315628093) (lf 1098953083654209544) (lf 7315628093) (lf 7315628093))) (node (node (lf 12282159251) (lf 1008919579315667022) (lf 990910678431400004) (lf 12282159251)) (node (lf 12886417590) (lf 117661166649416) (lf 12886417590) (lf 12886417590)) (node (lf 843877) (lf 105014769451050) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 76971183144972) (lf 3293453) (lf 3293453))) (node (node (lf 270359) (lf 7600923328666862616592) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 7600923349557583544374) (lf 47834057990151) (lf 47834057990151)) (node (lf 128108541542600) (lf 107759388057668) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506497) (lf 1098959680724058132) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 9003056024455457079316) (lf 1106053)) (node (lf 1826967) (lf 8855419019271705673744) (lf 1826967) (lf 1826967)) (node (lf 128106595131529) (lf 864793388674187322) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211023) (lf 1044946171204460618) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3408249) (lf 9002893911361545863218) (lf 5033271307)) (node (lf 11745452199) (lf 119854821228568) (lf 11745452199) (lf 11745452199)) (node (lf 63228026183699) (lf 1080987063925211232) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147495) (lf 666607517010395144) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 13423108168) (lf 1098986069003108412) (lf 1543675923)) (node (lf 101167217918100) (lf 113261375242286) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029675210) (lf 828743699524943892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 118756383260680) (lf 2105567) (lf 2105567))) (node (node (lf 1946378251) (lf 864770297587499024) (lf 127557845188678) (lf 1946378251)) (node (lf 4362575931) (lf 123159932829786) (lf 4362575931) (lf 4362575931)) (node (lf 8929278100447367282850) (lf 1098983324385181746) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 8560235083095773691916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 8560172046994641551398) (lf 4630585349)) (node (lf 12953329821) (lf 13422362648) (lf 12953329821) (lf 12953329821)) (node (lf 15772278987) (lf 8855365002464456196160) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 7248535632) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3441023) (lf 101159767867448) (lf 1155085)) (node (lf 16174817425) (lf 7084333436405832597532) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045651) (lf 882810539452432392) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515496) (lf 8560054936911655288840) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161436819) (lf 983107) (lf 118761349333052) (lf 14161436819)) (node (lf 101717107957911) (lf 12080578612) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839366271999406669852) (lf 1004418175557320724) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658034785) (lf 666609714691473420) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 98965710602256) (lf 118760812675146) (lf 14698111115)) (node (lf 1581121) (lf 837768492375031860) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 6375997500) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 828743699323617300) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 828755795293700138) (lf 1543577607)) (node (lf 1324114368627269638) (lf 1008905279020367896) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14765555852) (lf 8855401035659521736776) (lf 14765555852) (lf 14765555852)) (node (lf 1990771) (lf 127557845188703) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 107214597963800) (lf 101160439038008) (lf 10537246853)) (node (lf 133603213631667) (lf 8043618171436002656284) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748119) (lf 666609717040283660) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 8560117987306438590472) (lf 16846250171) (lf 16846250171))) (node (node (lf 85771907383428) (lf 927848738104918074) (lf 9002920942854914785348) (lf 85771907383428)) (node (lf 35737953558553) (lf 131953878499386) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695248) (lf 105014501015590) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 828739301277106188) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 7600869285471334072336) (lf 127550597431376) (lf 121506572230805)) (node (lf 1728707) (lf 8265069185507607035956) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 107764957970500) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 990873288056471572) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 1044928579018293290) (lf 79791760533807327459983364)) (node (lf 1342130966965346314) (lf 1008916274136809496) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 53331750412305) (lf 981897976518230094) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 127550597431391) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892968591) (lf 107212853379100) (lf 1044953873154637880) (lf 13892968591)) (node (lf 7852171315) (lf 927827293198991388) (lf 7852171315) (lf 7852171315)) (node (lf 67626072694811) (lf 945832893937762316) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102023849020457020) (lf 7748515291257270468616) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 14429905047) (lf 123156241842260) (lf 9003002007648207601732) (lf 14429905047)) (node (lf 33539064422427) (lf 13422755912) (lf 33539064422427) (lf 33539064422427)) (node (lf 942183) (lf 945860936517435434) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 882782498147827724) (lf 3440913) (lf 3440913))) (node (node (lf 516123) (lf 7600959357463881646096) (lf 516123) (lf 516123)) (node (lf 98531217821732469624815622) (lf 7600959378354602573878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 111063492804678) (lf 7449976939) (lf 7449976939)) (node (lf 3195205) (lf 945837291111841812) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 9002812839971183280166) (lf 1597573)) (node (lf 1318945) (lf 10469212184) (lf 1318945) (lf 1318945)) (node (lf 127556839309448) (lf 8265105217603160948794) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449927727) (lf 115461539381328) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033385995) (lf 3539321) (lf 909824986633027634) (lf 5033385995)) (node (lf 16040452263) (lf 98966515908636) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020455122562727954) (lf 105015306608690) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896951) (lf 8559955857719852957704) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570224147) (lf 13826023502) (lf 127550328717372) (lf 5570224147)) (node (lf 134152566751380) (lf 123156980039726) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956382669815962) (lf 882810540257738772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 1098953083654373384) (lf 2056415) (lf 2056415))) (node (node (lf 6107127827) (lf 85771570872336) (lf 127550597431366) (lf 6107127827)) (node (lf 4362575901) (lf 15033368672) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 105015709139000) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 1098997065730392076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 172037) (lf 3408215) (lf 118758396444710) (lf 172037)) (node (lf 1008911880453062800) (lf 14630469656) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15772246155) (lf 8043744292016778559552) (lf 15772246155) (lf 15772246155)) (node (lf 70926084186217) (lf 118761349439570) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1206973497100812292) (lf 1335363) (lf 990893079265771576) (lf 1206973497100812292)) (node (lf 63225878470707) (lf 7379508363183486566428) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 105012487913480) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259417144) (lf 7231925392399170682888) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46731190542357) (lf 1008913530592428078) (lf 14496399420) (lf 46731190542357)) (node (lf 135802102669463) (lf 113261912113206) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 1004423673115541524) (lf 15101304989) (lf 15101304989)) (node (lf 8657838145) (lf 7748299120674179547148) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537051025429) (lf 109960827043856) (lf 118761349333072) (lf 33537051025429)) (node (lf 11806492703664705601568) (lf 864790090139303988) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449927719) (lf 14967046204) (lf 7449927719) (lf 7449927719)) (node (lf 3244331) (lf 828743700665794580) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 93463186473002) (lf 4765048839)) (node (lf 127005875298439) (lf 981884780365135896) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644900102929465358) (lf 1008916275747618888) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896947) (lf 14967046252) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171471) (lf 13086916632) (lf 1098979471933358136) (lf 1171471)) (node (lf 8929043885775664726162) (lf 864776895999770652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 860285394758287372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255348829) (lf 74771488800776) (lf 8255348829) (lf 8255348829))) (node (node (lf 98966516703364) (lf 1080966176089964602) (lf 1044942872669454404) (lf 98966516703364)) (node (lf 66524816023605) (lf 12885590080) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450596896) (lf 909832139229970470) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178761) (lf 972878683977482252) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 8264952072126085890064) (lf 1098997070428012626) (lf 121506840682637)) (node (lf 97926681115941660810297348) (lf 1008905279020630068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 118760409915460) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522875) (lf 882786896194338836) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110510650499207) (lf 3309933) (lf 118758665191466) (lf 110510650499207)) (node (lf 12550758539) (lf 981897974504865816) (lf 12550758539) (lf 12550758539)) (node (lf 62127843385361) (lf 981902372551442516) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121131061) (lf 5460866824533992112136) (lf 8121131061) (lf 8121131061))) (node (node (lf 44531361882121) (lf 1080953531236483100) (lf 990893080339775544) (lf 44531361882121)) (node (lf 64325524332597) (lf 85769960718364) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 990868890211549196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 74772159971336) (lf 1056887) (lf 1056887))) (node (node (lf 31337759301641) (lf 1008923975214694486) (lf 111056043720774) (lf 31337759301641)) (node (lf 94905178124558541550600218) (lf 123159127523406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 93465736896554) (lf 1925349) (lf 1925349)) (node (lf 3195157) (lf 76971183226892) (lf 3195157) (lf 3195157))) (node (node (lf 86441664369572614215221262) (lf 8855337954478412857360) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 900819989085880374) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 14496292934) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 81371108868116) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 9002956945263654748180) (lf 155653)) (node (lf 1826977) (lf 927820696129224720) (lf 1826977) (lf 1826977)) (node (lf 57729796874309) (lf 8265123229802647207990) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 7248535622) (lf 15772246187) (lf 15772246187))) (node (node (lf 109960357789828) (lf 3457393) (lf 972878686527619122) (lf 109960357789828)) (node (lf 1392780) (lf 123151745450008) (lf 1392780) (lf 1392780)) (node (lf 12396716473473078771728) (lf 123153356161108) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 134706416615604) (lf 972854494452875272) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10035389081661512712200) (lf 12214362166) (lf 107756837699644) (lf 10035389081661512712200)) (node (lf 7852236853) (lf 8855446047466539712540) (lf 7852236853) (lf 7852236853)) (node (lf 138003542139083) (lf 76973062479884) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 1098953083654291464) (lf 1007711) (lf 1007711))) (node (node (lf 10330320810210796666888) (lf 1080983770423492698) (lf 120952453726278) (lf 10330320810210796666888)) (node (lf 138001260044443) (lf 15033172052) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 97862910869554) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 9002920912068589207564) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3260753) (lf 972878685722312742) (lf 1204363)) (node (lf 2214797329) (lf 1008892084880637976) (lf 2214797329) (lf 2214797329)) (node (lf 50033081278475) (lf 8265042170506912530496) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194287) (lf 14967046224) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3416479) (lf 97863783284786) (lf 13624254603)) (node (lf 1581231) (lf 113260167282716) (lf 1581231) (lf 1581231)) (node (lf 133605361344659) (lf 127556167467103) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 8560036922513145774088) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 14631067738) (lf 111057922768956) (lf 10403094675)) (node (lf 31339772698647) (lf 105565196386356) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869909) (lf 909832138022010900) (lf 6241869909) (lf 6241869909)) (node (lf 9445859000902036996286) (lf 1098997065461956616) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 7379400270195359711248) (lf 1044946171204337738) (lf 10537361555)) (node (lf 516155) (lf 981880384332185646) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 105015709368376) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 765693305882492948) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 990910676418134054) (lf 13221568645)) (node (lf 19596607540) (lf 837768490630152216) (lf 19596607540) (lf 19596607540)) (node (lf 14832722061) (lf 8265069196502723313736) (lf 14832722061) (lf 14832722061)) (node (lf 13577312605488510992464) (lf 1044950569250971730) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537246859) (lf 927831143100301328) (lf 882806687403638840) (lf 10537246859)) (node (lf 11289920815357093109778) (lf 8855247889082935050268) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12544308438262509879364) (lf 1004423672310235144) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007707) (lf 7231952413996934955016) (lf 1007707) (lf 1007707))) (node (node (lf 83418980840616371656237074) (lf 878307492667850806) (lf 118760409710660) (lf 83418980840616371656237074)) (node (lf 9076653869361651925142) (lf 131953610063926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 122605479493652) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 6789149493632830849036) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 123154966773776) (lf 120960775323728) (lf 51131384569877)) (node (lf 1597507) (lf 900818887158333492) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 12818677820) (lf 15638257831) (lf 15638257831)) (node (lf 3506479) (lf 828743702544842772) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3228003) (lf 8560172049193664806954) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 105558753935384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 1080977167783460942) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 120959097733212) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 10940022812) (lf 1044936275599687736) (lf 9731956875)) (node (lf 3825639475) (lf 8265042150715703230492) (lf 3825639475) (lf 3825639475)) (node (lf 15034163414) (lf 105012756267020) (lf 15034163414) (lf 15034163414)) (node (lf 7852630109) (lf 990866690986704904) (lf 7852630109) (lf 7852630109))) (node (node (lf 5838675991) (lf 113262784577614) (lf 8560235113882099269700) (lf 5838675991)) (node (lf 105565532897460) (lf 12885884992) (lf 105565532897460) (lf 105565532897460)) (node (lf 9445746397716005191840) (lf 105014501408806) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178765) (lf 882782497342455820) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084556) (lf 7084387473004291375120) (lf 120960775454812) (lf 990879889489084556)) (node (lf 1026930679425286276) (lf 8855446060660679245876) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110461640) (lf 1044942878508122180) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408193) (lf 882786898073387028) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 8560280123490093989908) (lf 155659)) (node (lf 1826971) (lf 8265105194513416765456) (lf 1826971) (lf 1826971)) (node (lf 12101532530700077006856) (lf 1080963974181027894) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1639371844329750628) (lf 118760813355082) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1006739467) (lf 3277173) (lf 118759201669170) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 1008923970718318616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026200147) (lf 1008923972329013334) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443539636) (lf 666607515668217864) (lf 16443539636) (lf 16443539636))) (node (node (lf 10805715081) (lf 12886237248) (lf 990899676335603772) (lf 10805715081)) (node (lf 134702591025331) (lf 102266258800686) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410684874907) (lf 1004396185324437524) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 8560199052099731406856) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345582600) (lf 9663873040) (lf 115455969345606) (lf 10330428900450345582600)) (node (lf 1126004372998013082) (lf 123159664394326) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925315) (lf 1004423675128807474) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 1044912086343876620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3277139) (lf 91266713354278) (lf 872488965)) (node (lf 6509830161) (lf 12214255640) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 7896134310629814681664) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 127550328922192) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3359103) (lf 9003056040948131495986) (lf 13624369291)) (node (lf 1581201) (lf 123155772080156) (lf 1581201) (lf 1581201)) (node (lf 1089990970752647314) (lf 666607518017028104) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393833) (lf 765686708812726280) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161207443) (lf 16107462768) (lf 127550328799292) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 117659824472116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 122605479264276) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056865) (lf 9003056017858387312648) (lf 1056865) (lf 1056865))) (node (node (lf 12550627475) (lf 8855139796094808195088) (lf 8560235117180634153034) (lf 12550627475)) (node (lf 1564859) (lf 8264961099116549947444) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 111063492804668) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 7231925398996240449556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 882786900221427845) (lf 3178845) (lf 828755793951522858) (lf 882786900221427845)) (node (lf 1368103) (lf 98961684070424) (lf 1368103) (lf 1368103)) (node (lf 13557596300) (lf 1008916274136907848) (lf 13557596300) (lf 13557596300)) (node (lf 16175194345) (lf 120960776134748) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537279629) (lf 1080943082922860560) (lf 8560172056890246201400) (lf 10537279629)) (node (lf 102816485367955) (lf 7084387479601361141788) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104422856248672278) (lf 74774039224328) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 7748461248061741924360) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626131) (lf 981891933365026870) (lf 909834882237677636) (lf 99516339626131)) (node (lf 35737953558581) (lf 117660227125306) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 860280998456541222) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 801717704855011340) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280084) (lf 6862999522521609830416) (lf 1044956066809086032) (lf 85837127663781805736280084)) (node (lf 680003) (lf 927840484922605620) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 107758515437636) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 909808493555843092) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13745036271621) (lf 3211625) (lf 972888581595545642) (lf 13745036271621)) (node (lf 1342104577880973322) (lf 927851479636181016) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 62127843434569) (lf 963883578008715342) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315731) (lf 1098999263142862940) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 837759151358033948) (lf 8117513249515194957880) (lf 13892706443)) (node (lf 33538661834773) (lf 8043708243428550230044) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 105012756348940) (lf 1794139) (lf 1794139)) (node (lf 14020102023849557459036) (lf 882780298453483528) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 14429642899) (lf 113260637388878) (lf 1044953873959944260) (lf 14429642899)) (node (lf 12886417588) (lf 119860189937736) (lf 12886417588) (lf 12886417588)) (node (lf 876645) (lf 882810541734133802) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 945832893065166860) (lf 3326221) (lf 3326221))) (node (node (lf 778273) (lf 864770298930003984) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 8043645207327418089526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131957033582792) (lf 1098986069003108415) (lf 131957033582792) (lf 131957033582792)) (node (lf 3522881) (lf 909808493958610964) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1098959680724369428) (lf 1138821)) (node (lf 1564815) (lf 981863891657768976) (lf 1564815) (lf 1564815)) (node (lf 128107668906121) (lf 8855301948771138011194) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584210991) (lf 111063493083210) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885804043) (lf 3424633) (lf 97861904154674) (lf 2885804043)) (node (lf 11745452175) (lf 1080987063388209176) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020456222141603906) (lf 105012756471820) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 7748299118475156291592) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 13422362691) (lf 111055641034812) (lf 1812111379)) (node (lf 134152768102578) (lf 11677630510) (lf 134152768102578) (lf 134152768102578)) (node (lf 8191345281055680184474) (lf 860288693830090772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 990866690986868744) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 79170474541072) (lf 14496399430) (lf 3959660571)) (node (lf 4094124085) (lf 131956025983066) (lf 4094124085) (lf 4094124085)) (node (lf 1876069) (lf 105015708975160) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 9002956940865608237068) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 882796793678037030) (lf 1409392645)) (node (lf 15100813469) (lf 13825064984) (lf 15100813469) (lf 15100813469)) (node (lf 13893197963) (lf 927847084408291392) (lf 13893197963) (lf 13893197963)) (node (lf 62129856946281) (lf 134153237332048) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559947) (lf 3473791) (lf 909828284765143096) (lf 15944059559947)) (node (lf 131954281660560) (lf 6715425576528734748700) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995624981) (lf 882780300131205128) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 765686710691774472) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1220629) (lf 1597560) (lf 1098993765584617532) (lf 1220629)) (node (lf 135802102669491) (lf 102266795671606) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 118760074805268) (lf 15101305051) (lf 15101305051)) (node (lf 8658034753) (lf 7231790286609372577804) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 100065222246416) (lf 8560280153176907939914) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 8855274923874838855732) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986815079) (lf 115461539381308) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 7231952420594004721684) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 972878685990748202) (lf 2617319431)) (node (lf 1324114369164140550) (lf 1080962874132037656) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1695823) (lf 8265123239698251857992) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 127558315868264) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537246853) (lf 107214866432024) (lf 118759604404280) (lf 10537246853)) (node (lf 133603213598867) (lf 8264979100320919928860) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415255) (lf 1004384090159480844) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846119099) (lf 828737105475076104) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966516703378) (lf 107214866645050) (lf 945863679390908484) (lf 98966516703378)) (node (lf 66524816023607) (lf 12483231802) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600452128) (lf 882810541465698342) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293443) (lf 7231952416195958210572) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 810727103401459728) (lf 1099005860212703312) (lf 121506572230797)) (node (lf 1613893) (lf 8855364995867386429492) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 107758515519556) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359035) (lf 1044916484390223892) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 3178861) (lf 93465736773674) (lf 9740205138888510980100)) (node (lf 12550791339) (lf 1080973869248479256) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434513) (lf 8855446074954330406990) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 1099005865245966440) (lf 2007157) (lf 2007157))) (node (node (lf 7600842263877932630150) (lf 963877533110681628) (lf 118759604715576) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 981870486714220572) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961290) (lf 118760074739724) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020074998952721350716) (lf 972885280778911752) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 963870385950048390) (lf 123158389325908) (lf 1044942872938086468) (lf 963870385950048390)) (node (lf 67624059232299) (lf 13825114190) (lf 67624059232299) (lf 67624059232299)) (node (lf 942187) (lf 118760074985514) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 7748515293456293724172) (lf 3457297) (lf 3457297))) (node (node (lf 778267) (lf 7896107262643771342864) (lf 778267) (lf 778267)) (node (lf 98531217821735768159698950) (lf 8043681236124437119030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 111057050353734) (lf 7315742795) (lf 7315742795)) (node (lf 3227973) (lf 118757188567060) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 828753594928267302) (lf 1138823)) (node (lf 2214830105) (lf 810733698323546136) (lf 2214830105) (lf 2214830105)) (node (lf 127557845983368) (lf 981886981401952314) (lf 127557845983368) (lf 127557845983368)) (node (lf 7449731119) (lf 115455096930384) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3187075) (lf 8560199075189475590194) (lf 5033517067)) (node (lf 96218744414351) (lf 100066027552796) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 105015709261880) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 666607518889443336) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 1335380) (lf 7248330812) (lf 3422773267)) (node (lf 134152768102548) (lf 131953073193006) (lf 134152768102548) (lf 134152768102548)) (node (lf 1810525) (lf 882786897200971796) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 9002956938666584981512) (lf 2023663) (lf 2023663))) (node (node (lf 3959644171) (lf 6641530507245635469328) (lf 1099005860212703302) (lf 3959644171)) (node (lf 4094074909) (lf 16107110512) (lf 4094074909) (lf 4094074909)) (node (lf 860261) (lf 945860937456959544) (lf 860261) (lf 860261)) (node (lf 3490079) (lf 1044912086612508684) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 118758396526630) (lf 4630683653)) (node (lf 1368227) (lf 15033171992) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 8855446067257749012544) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695761) (lf 990907379560972370) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1206980094371930122) (lf 878287698908119056) (lf 1044936275599523896) (lf 1206980094371930122)) (node (lf 63225878437907) (lf 7600869292068403839004) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327672045637) (lf 74773166686216) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710125199416) (lf 972875385174114312) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46730922074117) (lf 98966985932852) (lf 134154915053628) (lf 46730922074117)) (node (lf 100617327796375) (lf 12214501430) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160135155868) (lf 1044940126843371540) (lf 123160135155868) (lf 123160135155868)) (node (lf 17248952545) (lf 972858892767887372) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129237069837) (lf 113259361976336) (lf 990907372917112912) (lf 51129237069837)) (node (lf 11806492703664705568800) (lf 8265006135112823734324) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798631) (lf 120959097602108) (lf 7986798631) (lf 7986798631)) (node (lf 3309867) (lf 7748461254658811691028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 1044928579018129450) (lf 9597689991)) (node (lf 819750800901554310) (lf 1080963973643681816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100949364644900102929432590) (lf 1080973869785677896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332403) (lf 134154915668084) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973579) (lf 117658683621400) (lf 972888582535069752) (lf 1140973579)) (node (lf 8929061900174174208146) (lf 8265006121918684200988) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568621101206) (lf 860288693293219852) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8255348797) (lf 909801896486076424) (lf 8255348797) (lf 8255348797))) (node (node (lf 1237015) (lf 1080971125435793466) (lf 107759387934788) (lf 1237015)) (node (lf 66524279119897) (lf 117660629778496) (lf 66524279119897) (lf 66524279119897)) (node (lf 141302345474265) (lf 105014501179430) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 8117396131735627300876) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 8855247882485865283600) (lf 9003002015344788996178) (lf 121506572181645)) (node (lf 11953940565910645915652) (lf 1080962874132299828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044872) (lf 122610043617348) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3244349) (lf 7748515297854340235284) (lf 3244349) (lf 3244349)))) (node (node (node (lf 110510650499205) (lf 3342701) (lf 8560280135584721895466) (lf 110510650499205)) (node (lf 15772115115) (lf 1008919572671741976) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192721) (lf 1008923970718318676) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528305913909) (lf 6789032397843495747592) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44532435656713) (lf 11678277678) (lf 9003002001051137835064) (lf 44532435656713)) (node (lf 3825639445) (lf 8043744272225569259548) (lf 3825639445) (lf 3825639445)) (node (lf 104576584825607806998102042) (lf 1004423672578670604) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056879) (lf 118756383178760) (lf 1056879) (lf 1056879))) (node (node (lf 18143619751945) (lf 1008923977362178134) (lf 990902974870536262) (lf 18143619751945)) (node (lf 94905178124557991190806554) (lf 131955220676686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990885) (lf 1098983323848310826) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 118756651614220) (lf 3277077) (lf 3277077))) (node (node (lf 1319067) (lf 900799098364952592) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 8265069186607118663734) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 14967046214) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 1098959680724140052) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3539273) (lf 990910675210174484) (lf 548869)) (node (lf 1269911) (lf 981863889644453904) (lf 1269911) (lf 1269911)) (node (lf 44535120437257) (lf 981884782378696758) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126030764498567338) (lf 134148203995206) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 109960827576454) (lf 3482023) (lf 9002839868166017318962) (lf 109960827576454)) (node (lf 1433647) (lf 131948912214040) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078722576) (lf 8265123247394833252438) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16443654324) (lf 8559919828922833928200) (lf 16443654324) (lf 16443654324))) (node (node (lf 9731956873) (lf 12483584058) (lf 107757508788284) (lf 9731956873)) (node (lf 64325524299797) (lf 1008892086491807772) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733373595) (lf 1098983321835044876) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 909801896888844296) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598996) (lf 119854821228611) (lf 127550328799302) (lf 10330428900450345598996)) (node (lf 855786745484361882) (lf 16107044948) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892547) (lf 945860937054306354) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 945832893065330700) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3293521) (lf 828753598149492774) (lf 1335443)) (node (lf 4362346521) (lf 1080949679992307736) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 8855337980866691924032) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 120959097602128) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3441021) (lf 1098976173398556722) (lf 11476787339)) (node (lf 1433745) (lf 10469670940) (lf 1433745) (lf 1433745)) (node (lf 1089990970954113218) (lf 12818677855) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 6789167505832317108232) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 14631329882) (lf 115454224498748) (lf 12013707411)) (node (lf 65424767508519) (lf 109963242962996) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398294557) (lf 1004413777510744084) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 8560280116893024223240) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 702640712344371216) (lf 111057922818122) (lf 10537361547)) (node (lf 516151) (lf 6863008549512073887796) (lf 516151) (lf 516151)) (node (lf 958565) (lf 1098983324787834936) (lf 958565) (lf 958565)) (node (lf 3260709) (lf 9002776801278559600660) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 1044953871946678310) (lf 10000375941)) (node (lf 19596607492) (lf 864790088797028376) (lf 19596607492) (lf 19596607492)) (node (lf 14832672909) (lf 8855365006862502707272) (lf 14832672909) (lf 14832672909)) (node (lf 13577380161132323242064) (lf 115455969452114) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10537246859) (lf 107212048072720) (lf 7748515317645549535288) (lf 10537246859)) (node (lf 102816619602099) (lf 6863008536317934354460) (lf 102816619602099) (lf 102816619602099)) (node (lf 12544308438262509879316) (lf 1044940126038065160) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007675) (lf 828737102924939272) (lf 1007675) (lf 1007675))) (node (node (lf 83418980840614172431630340) (lf 927848737836482614) (lf 1044942872669372484) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 12214796342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 1098983322371915796) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 972868788372684812) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 131951059927056) (lf 127557845188688) (lf 51131384569869)) (node (lf 565315) (lf 8043681235024925491252) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 7248535612) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 9002839851673342902292) (lf 3522863) (lf 3522863)))) (node (node (node (lf 747680011046158471) (lf 3309923) (lf 990885382684459050) (lf 747680011046158471)) (node (lf 1400875) (lf 981890277923356696) (lf 1400875) (lf 1400875)) (node (lf 130856783569038) (lf 113257751412814) (lf 130856783569038) (lf 130856783569038)) (node (lf 16443662515) (lf 120953527591004) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 10469531676) (lf 101162318168120) (lf 9731956871)) (node (lf 31339638579221) (lf 8855337961075482624028) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564376776) (lf 76972189859852) (lf 14564376776) (lf 14564376776)) (node (lf 7852630077) (lf 1044909887320457224) (lf 7852630077) (lf 7852630077))) (node (node (lf 3691175955) (lf 963883583041880142) (lf 945863681135755332) (lf 3691175955)) (node (lf 105565532897460) (lf 113263120072776) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564941984) (lf 1098983323579875366) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195149) (lf 76970512056332) (lf 3195149) (lf 3195149))) (node (node (lf 990878240020267148) (lf 8043618164838932889616) (lf 1098999269853921372) (lf 990878240020267148)) (node (lf 47834058006599) (lf 7084387493895012302902) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033582820) (lf 1044942872669577284) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440961) (lf 9002893894868871446548) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548875) (lf 3260747) (lf 990873289130475540) (lf 548875)) (node (lf 1237135) (lf 963849493148254224) (lf 1237135) (lf 1237135)) (node (lf 128107668906181) (lf 7379562422871689527354) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 122610043666506) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 3252619) (lf 1098976173398392882) (lf 1812045835)) (node (lf 11142328850567594852366) (lf 1008926169741606936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 1008926171352268890) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 12885450816) (lf 1044942872669356092) (lf 720655664502898824)) (node (lf 134702322573461) (lf 105564793733166) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855771) (lf 860285395295158292) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 909801898767892488) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 810727101253746704) (lf 1098993765584617542) (lf 1269787)) (node (lf 9224227823600260169882) (lf 131955757547606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 1044940128856637490) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 76973062357004) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3293523) (lf 882796791798988838) (lf 1409359877)) (node (lf 6510092321) (lf 12482723864) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 8043708263219759530048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 7248412735) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3383707) (lf 1098976173398786098) (lf 13624500363)) (node (lf 1974465) (lf 131951865233436) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 860288693024784392) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295481) (lf 972870987127537672) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013756563) (lf 16107044931) (lf 7248412732) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 123157382692916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321693) (lf 945860935041040404) (lf 6510321693) (lf 6510321693)) (node (lf 1056833) (lf 1098953083654602760) (lf 1056833) (lf 1056833))) (node (node (lf 14698111123) (lf 702640714760290320) (lf 9002956974950468698186) (lf 14698111123)) (node (lf 1564855) (lf 8855256909476329340980) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 5369225276) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 801722102901522452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3277149) (lf 7231952432688632627242) (lf 1105927)) (node (lf 30239724199943) (lf 963869282075574296) (lf 30239724199943) (lf 30239724199943)) (node (lf 14765605004) (lf 109959216529480) (lf 14765605004) (lf 14765605004)) (node (lf 17248952553) (lf 120960775348316) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537279629) (lf 107212852920344) (lf 882806689282687032) (lf 10537279629)) (node (lf 133603213615283) (lf 7379535384781250838556) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248573974) (lf 1098953083654496264) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 972878683709046792) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 1008913531129298998) (lf 972888583340376132) (lf 99516339626117)) (node (lf 31339772813337) (lf 119859250413626) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827023) (lf 860285396503117862) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 8560090967907697573900) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 7084360451406527102992) (lf 120953527566416) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 7896134304032744914996) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 909834889686761540) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326259) (lf 81369229656084) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40133852274697) (lf 3228009) (lf 909820590465564714) (lf 40133852274697)) (node (lf 1342130966965370923) (lf 109956800512024) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535523123217) (lf 8265123242996786741326) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 1099000919389798492) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 864780749122306076) (lf 9002956965054864048184) (lf 11745222791)) (node (lf 64325524299827) (lf 8265069172313467502620) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 76972189941772) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102023849557459004) (lf 7453367386077380771848) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 12282159239) (lf 117660831105108) (lf 118760410021956) (lf 12282159239)) (node (lf 1531963) (lf 123158724870216) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 882798991828877354) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 118756651532300) (lf 3375377) (lf 3375377))) (node (node (lf 221207) (lf 8265006115321614434320) (lf 221207) (lf 221207)) (node (lf 98530627489893313900199942) (lf 8265006136212335362102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033566408) (lf 1098986074036666436) (lf 131957033566408) (lf 131957033566408)) (node (lf 3547567) (lf 7748542319452104507412) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 7231889380094826070054) (lf 1204357)) (node (lf 1826959) (lf 8855446040869469945872) (lf 1826959) (lf 1826959)) (node (lf 127557845983428) (lf 927843783457488954) (lf 127557845983428) (lf 127557845983428)) (node (lf 7449960527) (lf 111057922941002) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033287691) (lf 3449251) (lf 97863783202866) (lf 5033287691)) (node (lf 16040452267) (lf 131949449314328) (lf 16040452267) (lf 16040452267)) (node (lf 102157552558725185994768402) (lf 105013293342740) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 972858892499451912) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 13423370312) (lf 5369282620) (lf 3422724115)) (node (lf 1098979476296319124) (lf 117659421818926) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675162) (lf 105013293056020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 1044909887320621064) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 1008885487810838544) (lf 1044956066809086022) (lf 6107144219)) (node (lf 4094124061) (lf 14630715482) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 882810542673657912) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 1044953870201847820) (lf 3359007) (lf 3359007)))) (node (node (node (lf 106501) (lf 3490133) (lf 9002893904764476096550) (lf 106501)) (node (lf 15100813457) (lf 688152) (lf 15100813457) (lf 15100813457)) (node (lf 15772377291) (lf 981890277923520576) (lf 15772377291) (lf 15772377291)) (node (lf 62129856946257) (lf 134148203995216) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15944059559941) (lf 3506559) (lf 101160438956088) (lf 15944059559941)) (node (lf 1466419) (lf 6862999529118679597084) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 74773166604296) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 6789203534629336137736) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29138736029715) (lf 878301994572759086) (lf 120960775323708) (lf 29138736029715)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 990896931314827284) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 666609715362562060) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 102264245534736) (lf 9003002010946742485066) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 7379562419573154644020) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 115455096930364) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 828743699994705940) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 8117396148228301717546) (lf 4764803079)) (node (lf 100617059360903) (lf 98964099989528) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 981894677983346760) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 14497079404) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155205) (lf 107215269134360) (lf 1044936275599605816) (lf 1155205)) (node (lf 6863008549520194945170) (lf 7379562406379015110684) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568621101266) (lf 860278797688422412) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1130536563082215610) (lf 9002839845076273135624) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 98966046916740) (lf 963877535123947578) (lf 118760409792580) (lf 98966046916740)) (node (lf 66524279136281) (lf 109964048269376) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 882796792805621798) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 828739301948194828) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 7896017190651223769104) (lf 134148204101712) (lf 88521223348365)) (node (lf 11953940565910847266882) (lf 963869282075836468) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13282196226605860044900) (lf 945863686705791044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391803) (lf 81371108704276) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143286557491204) (lf 3195245) (lf 9002956957358282653738) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 113255335444504) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192777) (lf 1008919574282502222) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131123) (lf 1099005860212703327) (lf 8121131123) (lf 8121131123))) (node (node (lf 1187857) (lf 981891931620196380) (lf 1098997068683182136) (lf 1187857)) (node (lf 4094107701) (lf 1008892084881096732) (lf 4094107701) (lf 4094107701)) (node (lf 104575551798932480008470554) (lf 118756651819020) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102020550485573692) (lf 8560172030501967134728) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 13745439023113) (lf 131954482479188) (lf 9003056050843736145988) (lf 13745439023113)) (node (lf 67623924883483) (lf 117661569302606) (lf 67623924883483) (lf 67623924883483)) (node (lf 13060808272824844976194) (lf 1004423674591936554) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3490065) (lf 972885281047347212) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 8043681215233716191248) (lf 188431) (lf 188431)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 6375997510) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 990873288056635412) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 7231952430489609371686) (lf 1204359)) (node (lf 2214830097) (lf 864776894657298456) (lf 2214830097) (lf 2214830097)) (node (lf 1044953874296242312) (lf 7600959383852160712768) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175194347) (lf 14496170047) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3219847) (lf 9002920932959310135346) (lf 9597722763)) (node (lf 131403384971431) (lf 102265050841116) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 107764958093380) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 9002677715489687502856) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 688195) (lf 111056043720764) (lf 5570256915)) (node (lf 1499191) (lf 11677925422) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 1004410478975811604) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023615) (lf 990910674404868104) (lf 2023615) (lf 2023615))) (node (node (lf 6107127819) (lf 6715317483540607893520) (lf 134148204101702) (lf 6107127819)) (node (lf 11658630518499585720348) (lf 810743596075876398) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7852630117) (lf 118760075100216) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 6789149498030877360148) (lf 3522847) (lf 3522847)))) (node (node (node (lf 565253) (lf 3473751) (lf 91266713518118) (lf 565253)) (node (lf 1400995) (lf 16107044888) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 1008911877701107776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186193) (lf 990907373118521426) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1206980094170578948) (lf 10939924496) (lf 101162318004280) (lf 1206980094170578948)) (node (lf 11289668611578937106450) (lf 810733700471226396) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 51132995510293) (lf 945830694914506760) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 8560090965708674318344) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 98961684193332) (lf 127550597431356) (lf 46732801155093)) (node (lf 135801968418983) (lf 117659958689846) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 1044916484390510612) (lf 1826911) (lf 1826911)) (node (lf 17248952513) (lf 8117234002149041668108) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537319477261) (lf 9664364560) (lf 1044950569250865232) (lf 33537319477261)) (node (lf 12953526433) (lf 8855301945472603127860) (lf 12953526433) (lf 12953526433)) (node (lf 6912794663) (lf 120952655151164) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 972878684514353172) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 7453367404769078444074) (lf 10134560903)) (node (lf 1035927981531652258) (lf 100063611633688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405532717199) (lf 963883575726997582) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 134154915053663) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 117660831105048) (lf 909828287046959160) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 7600959364060951412764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 105012756185100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255283261) (lf 74772159889416) (lf 8255283261) (lf 8255283261))) (node (node (lf 1677910035) (lf 1080969474624847936) (lf 1098986069003206724) (lf 1677910035)) (node (lf 66524816023577) (lf 119859653066816) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890961569) (lf 91265841102886) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227913) (lf 8560117989505461846028) (lf 3227913) (lf 3227913))) (node (node (lf 720662262378037388) (lf 7084369458605781860368) (lf 1044950569519480914) (lf 720662262378037388)) (node (lf 15369576645) (lf 8043744285419708792884) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860028488) (lf 990899682979577924) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277117) (lf 972885281584218132) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79174032212100) (lf 3285391) (lf 1044928579286925354) (lf 79174032212100)) (node (lf 15771984011) (lf 1080977167783411736) (lf 15771984011) (lf 15771984011)) (node (lf 12396716473473078771784) (lf 1008926169741606996) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852433461) (lf 630578718649188360) (lf 7852433461) (lf 7852433461))) (node (node (lf 10035172900632860393480) (lf 13087653934) (lf 1044936275868319800) (lf 10035172900632860393480)) (node (lf 7852204085) (lf 8265105201110486532124) (lf 7852204085) (lf 7852204085)) (node (lf 121510733439179) (lf 1044940126306500620) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 990866690986786824) (lf 1056863) (lf 1056863))) (node (node (lf 31338296188949) (lf 1080981571400237142) (lf 111057922768966) (lf 31338296188949)) (node (lf 102816351084699) (lf 13825409102) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 105015306321970) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 1098955282677547020) (lf 3293461) (lf 3293461))) (node (node (lf 1319063) (lf 927820693713305616) (lf 1319063) (lf 1319063)) (node (lf 57729796874311) (lf 8855364996966898057270) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 120952655151174) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 972892978165727252) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p32248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14622b1c5490ac515862a485608acf15242b352bd87a64af291ec54d247949b6120926ca49f0ebc9275227847a489a97ec18725f7215c3c2c8970f094be62d585e70d0b1614342484190ba21023e9c8970fa54bde13a8386a5eb06a40ef42a18e4a0a8410c40eb81de03ac01543db878e0f6a979c5410e76155a978d2f1097612dc7ef52f19ffe130c8b052ef96ae28cc1a98b3889570f4c25552ed832a07328b1c4bb22c5459626184bb22c94bae0d980e504314ba6399854525d2122c4218845115e2294429883b0aae07ac26647958fde1e52967c22f259d4ba60d086cb091613e22adc5410ab50f9602283e4a5cf17142f552e58c42187c2c952e390ae225644b8894a5c31504111852d0aad4b7e96f8a3106aa28b296fc35f06ae2cda96ecee71d0e070474d52db8b8a179a96cc06125af010c03f52d5a02245cc25c91dc895719c425552c9a5922902969c1a7018a077a968c54d0d4a137289acfd9226a12e488944ab826612aa967c5410e76155c93a83baa59b065c24584f6a5970f44302859287170eb41c547bf8fc21efa964cb6506a62d1a963c12909594b1600d802300fd4b0e02181532583007c03f52bf8a9a152427252bd8a96153425352bb8b92171c39252b987a604a425552b787a612aa7c2c8710ec321443b04f7f9efe3e1422b8f90a56b452c8a9845722bd4ace11e85c504bd4ac606f82908b7b16f432d832b0eb315dc12a875910d10e361d6838ca55f06a40f252ad8e5219ec37852ab8c5a18a42c952a9812209ca2b4c73d0ad12f065e0916d080645125e0c40907fa464a5d8c7b70ec9290e52c8a4314ae2ea41af8bb094af0d4c1ab8bc09487296452b8a4306aa291a953c72b0de1484e1e585fb2426219604e82728ff316841ee47c190a21fe23ddc11900760c2425d923f246e051a3bfc8510efd1ec6327864d0e491dd62c185850dad0f0e1d5874104720f0a35fc7410acd059e23e822d0e6e150430a83a901be0dbc4298859115e221c3cb87c1115a1dd444292a50522040408186470c92099c2dc8055012200b42fb859704e61ef43dd8851111e1d5443287b1002215dc12a81670d3607ec385818f0d7e0e32952c6150752037c14752a38a821cdc23e8558a5430f1c2d083d8a53f167c0189252a53b024443c529b8b4617dc048925904e21edc3d052978e824a5a94cc09d04e11f2644e87c8a52f152411c8568a52b03a408752938b4e168c8bc52918b3e16848af528f826612ba196c3a706594a363ae87f2a4e70e8c939528b80660f62944c7e3250f22bc3e0528584060854087528390aa4a06452878ea4ff17f43184261847a098293ec3ab078549ee2d585e6a4f3065c27d44698a9e03cc23452778a8208bc939855924eb1fac42dc85d10b549ce11783bca4e31b2c0d08378a4df0eb4369861f0e4949b6338813305b507a6330868883cf079c0fe81e884931674124526b8b7e016c1f95269815616242c38583050206b40155267848e499603a92638f461d7644f875c8e9742e43a590f30b5643dc37390f4a4c31e843f8886b04920f6c33e85daa4bf17642b8860ca4bb49243d24879805a03ec05d474f8fea18f43a788790c19496e3a387f0a4b300dc12552578c7a49562fa860ca4a70c14125524b8bee18323a5d0b9249643dc2ca830521ea1d2c12252518fea492644788788e9743542ca874b07fe4382436c1b902a51d2e3d1874b10da43542db92490bb1492e92585af219200fc2ca82468eaf1fe43ab87a9048d492e3d487570ff216bc864803f078e16541ec85af24964322927c6a902e60d12925c5ab249643ca926d0d507f24382925c40521c12026404889d0fe1492631e90e0a48f202444e87a0a48b07740a952438b4a00f426183dca48312ec08c8148a47f169c184824aa47b1aa40b984daa477088c0fd85570f2e22bc4295239829248de3d3877d90fe1df291ac809113a1d92919c1c3018148c60b28695245f062c916c6bb24571e1c42e889882b7105404341558fa222bc448408982b6005c0aa40878112004c04352298a9215a2913c5c5066e01941314151a3fe0542912c3cf081e0f9290bc5710bb147fe0928123043111a631784688f6b090418791fe800f001c001921688cb153c23247598eb21ed2401c8511005488e3858649115a22bc44047fd913a20223a3c7470ff9488609381568f6f22743db521f8ffe202a82fc5f704e120b62fb85f520bd1d4e3a9882ca43b001c000921b8b6e0fc290cc74b10d91f363a987cc8fff1d2c3ff52178bea10aa90ac3cf07c9484e215881190221ef2908c72b0c911ebe44f87aea41f049c0ac48118eae2042906c7310d6d1eb644e87ac8f971f2c905c88f0f7548260948158a40f2164902c8870ee9480e0b68171005548060b7816b00552fc606f810294d71f5445788a087770e8c1dd4a5f814e0a54140468d8616049c16d46878d1a15f43434a5994be29ac1ae835114b129ae52f8bf1069e29aa52fc35b069a0d6452f51ff824e199c16d51fd83fe081c0f251fb840208240f251f9897a12c487751f587f6102477e51f3a3ea47e48f95083a1060bdc172908aa3f30bfc172908ea3eb0bdc8fa51f78e2a1c340d4838aa3e747cc8fac30505d6421a8f9d08105e643028f8d0bd0c7a42fa841d08305d642da8f7c04702b147b6018803b006e39ea8f5c22f0771) (ReplayFast.packedGroup 6 0x4e8e1dd81cf27431e4c3f5539f81c204029cec8af09f54e6e9ab83daa7331734034841aa72f12ec0c3536b832a4daa0d3c1a5034e00aa9b5c39726d54e560b1818a900f06ac0f247798ef2201a9c9c66525714e469028798a71f09341a34817908a205a9c6c55b25f606329c5c76d10f94e261408284a70f1a8439253858c3a116a9c1c6cf071619ae3358724a7031874147537f84664aba9bec5db26f748643d153798fd6216c2ad53778c060a029bac6d307194dce38b84daa6e31d143d0824aa67b0e6c99e4271872e09c29b7c0df02014db638e82a28aab14bc2aa536b8d8e0dea9b4c73d0acd4d9e2d79214a6cb1cbc9b1c3bb0de64d8643f87e4a6bf01bc081535d8eda1e72990c22f26414c5698a8646a6b7486443b53598842116a9abc7ab0ff504160378105240e156a9aad2870edd4d4e1dc9351a626062a9a7d201068d1a76071845c8c371b5428d40cb8276061a061c0cb018600aa138c6c7032a0e94297872d0446150442988550faa4a0443f837b06f207340e786f30de248cc04885f70cb2045c30688750f6e1f243cf827105861a7430d8860a69b11f4990531f8c264c7a9a5c3bb265204023cac79511554d260e7879102014d1e2e2934580c209829a1c6250ca14d062e28260a67f05940c5533d8e5e0eea99dc61308b54ce6104810ea66f065c29486c509f54c961119324a66b10c42345333846a14ec2b3533188621bf60da86d50a31192e09d81cc8c8b192c37e8644a65f0884996c73907754cae29b8566a6531ddc3f553278e760eea992d2a32506073a991c85b0f894c8639d83bb24ea156298fc0e108b54c762d585eaa6372214324488b8fda222a98cc2370acd4c5e9408782a62b22242ad53138f0e1faa988c1970d8a4c3e24584f8a61b1564444c85b11114c2e1568086a61318741484791a40a1e42983c7530fed4c1636284f8a5ef21fc42a52eba5464ba69038102a59b033c0f052c9846a48a23dfc7bf0f394ac6229844d086214f294cc86110a54a2e02e805f043149e6008879aa4ef07ec43352678c46119a930c6230ca1494e0708102a47f1cb429793008fb71f6c42f523b826619c416e41598026007c0ac52338de2167c3794167875a059a1ecc59707b1486e2d2926085430ec415052138a8248ea8f5c69525d12fc601892669173150c96645578e66155a45bc035246522d61d1927691670eb497b48b18a964baa457c09d242522961d492b091474b7c96446bf8a921afa3fcc3c70ff1227e1e3928a913b17ec94c48978a8649e2447c3c92435221e01d923e90bb169c92943bd87460ef2147c3a9051d10be1e5842e90a308ac5f845598a8215621f6c3c907d90fce1e483f2865f0e9c197429187520a42146c3a9051910ae1e5842a90930e8c8f543b987460ee21dbc3a3076d0ed61d183b48fdf0f1c1ec43d7878e0f5a1eec3c707b912661e6849887df0f241f743f187920fc21fac3c907e912561e68494893b0f3424e4497879a125a27bc54309ed13ee2a184fa88b7151c22d44f58a8613d23cbc7ef0f2d1fb63f787ec8fb71fbc3ed47c78fde1f1a3bcc7ef0ef107ee42e81fa906f217441b479390ba1e4a40ec85d10391f8642e88488eef21743bb478790ba1e1a3d5c7e10f551db63f0876c8ec71f843b147cf8fc21f3a008c8510021209e42888268ed721443b5482f90a220ba442c8871109206e443881a8f87221c3e14835912e20d241ec897107921fe45288a2908b22944224833914a20ca3ebc8a50fad218645788608f1322bc3c44843915e210a41cc8af1071205645788148fab22bc3ea47d1915e1f423aac87f0ea9223643f888c909f21fc42747df90fe1f7a0d1c88f0345208e4478822901b223c40647dd911e1f723b4c88f0ed1208644f88208f3f22743cf4745913a1d12415c89d10551c2e45a870a915b22e4385486991621c2a433c8b70e15218e459870a90c322b4385457790c615da3cfc8610aed1e7643485768f37219c2bb41fb8f3a07ea3ccc79b03f51e5e3cf81fa8f171e640fd47898f2e07ea0d1c78903451d563c581a280231d5400847518ea200423a6c74d00211d263a480108e8b1d14008478f844615042ac8855114a1e3c0ca81cd11461b1c3788853115e1f5417a8378a607167c929437d874a0df21bcc3a506f10dee1d2837a89fb150c27e44f98a8613e2266c5450999133e2a284ce88bb151c22e4429879610a2216c3cb0859109e1e5842689370f3424d53018a82155a2a9c5410aa515562a08554a5e708bc97943e5879e0f922b4c5490ad14b2e11f92caa58f0f4c96352a3845a4a8a939c73b24e521962fd8864a51f19c49475243878e490a97fc5a324b149c61d29270a4d70f2493552258b5a4892151c3b10545144e2a58512887f0f4421f468d84821a32231c54f08c511862a7846088cf153c2334343875e0d0a1a3c3af068d0d261d78348894f0f4c253438f875a0e3a1c4c3ad07110e1e1d6838684c708f4131425f847a097a132c23d04c9297e11f8a5e85af090416b42db84820b6a257c3d3095d12a61e984a884bb08f412e44df8a9a137a26ec54d09b9136e2a684da86830ebc1a04345875e0d1216fc24105bd0b6612082d885bb090416e4281847e0a02256c3d30959135e2a684d689b3153426c45658a92159228dc54b0a35145e2a585168a2b152c28a45198a96)) (q (ReplayFast.packedGroup 6 0xf72a62cdd3007e516c1d683af05c20c2416c86671c9612e4a31c24728c61ea26e9c2b7075a0ebc6e982e127d6513c1848d1aa98717dc6f44dd3848a33841d883ab0f4648646e98cb3298618cc08482b4a98737a41b185b9075a0ebc2ec83f7298637bc33382df003e52fe02081090101374e6f483630b721e843d6805504a6095401882b7297e102c6e954c38dce36a2a60c3b107560ad2a5fc7a324321ea43b0807500ee17642ed80df044a058c1ab863d0d2e040419687d30ee551cea39944aa977102c2db80570bb201d423a83f0a4bb4974306547980ae52ea1b1c3630e461c54a3c8651243f0ec41d5921ea97b16dc31e83ff0bb13e1603a8f850bb152ee22b83f0a43f034415a521d86e21f2a003c457000e487c90e54b98b6e17629adc5970b6e0ffc31e85d926b61832a5bd21f08550d8e1b19479286e1c8c38a94b587620eac942865105691ef63de876b2895498e9319428a967199495b54b18122024c6b694871b9d52be17f824aa95b00cc1ed928d00e952ae3b0949aa953102444f483f903620fa2ebd2190bad335e66b8872a94f04843a254a5875a0ebca51c12705bd52860b29409293f48ac0c3549d89fe129aa4dc05700ed526601d818128490d9e1d783ab14860d9c6cb54978026007c0ab5495a6f6175aa49c3ad075e0ec412e801f05be161412f548ba916091aa27c3ad075e37bca278d80a923028c140548f812202eaa46d2190bb11d5e3ab87eea917100c3d487c1113d52263d58246a90f0eb41d894858c0a02bc14054839082219a417c82f0931520601882f3049151fe32f9410a79b4f342ed547da6f61762a3dc5f70f3d51e66a98362a8ef0ebc1d588a2a8eb17ec21554739c4e070c69454718b3a4df4124546fa4c6091a6b2c54701c607ea6b0c7ff0e9135764c883551325356e3d08747111d20be41787a89ab300443d44d53875e0ec495943639aca0d8c6b086eb1aa535561ee8d510ff53536306887d19af1eac12243639aba0d8c1708d591aaa11042238d651ab6335c2d18d4d006e4bfc049946d8f421ea43d287fd0ed6492421580bb08ea18326accd5d06c60b842d4803f04961ea43e087ef07f23562a35c0930f521dac05f54698b6e0fb2a33c09d0bf610b2a32c093017d518e3e083dca8c3077c22381e2a8bf1994341545d875e0eac1b5545b875a0ebca24c1330ce20b7a912c04b244935362fb94491a991f2e001800504e61f2c16254598f52515e3b580baa8ab4bfc3d292490b461832a29c8810c9151463e388aca89f199c16c544da71602faa25c091017d51261d683b10be217d414080af1ab5511e1b894458bee4aa2a21c7690f4947be0ee91ee956f2ae41c98ab6a883100c2db805707e550e62d783e49acf010c09481569a9f16bc684c41107c90d8e1d783631ace353c6848b209acf0ebc1d58d6706c6354c1d783ab17520eb41c98ba694af104ca204363875e0eac1b18a569aa31eac1254a57a8720eac52b8d50a88316b41f2543f8cca4b1aa1ed2072829295e52b8a2aa8770ebc1d58362a87334246a783af0756359e17283631aa134261d683af05b24fac3338d090612359aa1bc3af076250d6030825ca867185432353ed87320ed29a5c3a50d8e21824fdc20104124fb24fcc73904564d2a4f9c9fb13e6311423a89f893e711f423889f293f727ec623847318b150c601f875707ad50be25184de8cd719bc335542d8d8e1bcaa15cfbb061243a2a14c03b04854e160719384a84f033c11881e4a84b01dc931824aa84706d436a8516a5ef1cb497b538d845201bc23c938ca8430394073802aa6534ca41de541f832a1b1c1bc46bf84721afaa0ec72d0a421562a0dc2372451506639d9414a82f08b4239939ea82b08b423c855aa827059434a84cca8231eac3ce540f856e19d418d540da40200ac164834498bb317423b847118912bc623b846b15e12b9e2388ae6865f0d5c0b18697065d502e0b984dea8131a5435b412d826204b410c54078d8a14949535405844e0e6439783590771500e0789266a80306a41c653ff835610dc28c539580de4e529fec473186931e629592ce98bb31742358c78a7cb18bc079846682d305a49f2532785c24fac8f94a198096055a3ebc7d70fc92816117932693fb27f450c8c7708de316a4fed3fd140a11ac4fe53fd88f211cc62453fb869a278a9fcc6670d1117be11592a50e724a1c3f183bc8bdb17b42bc85eea7ef481c0805391a72204029fac05504a94fce037818aa7af4f5c0e653f1808602029f7c81b10b14fb606c81dea7d7049c16b53e982e6137297bd30125ee1bc29f3c3d307a214529f2c69f06594f8e21c81b30a314f7621893dca7c319fc0a09010a7bf05a434f9276a7bb1c34388851927b70824232479182061e440e653d98f2a073a9ebc7930fb14f563c2878aa7a71e54378478f8a5e1e3a9e8c19709f14f3e1048518a79b48642bb53cb83320de29e4c0390fde4f1e05d93c58eda1fea9e1c27300aa00443de53c1a4321fca9ddc1e723f607949dd810ea77f08d49b453bd81b24aba9ddc04300f6069a9dcc04302ad4d469a883bca76f1b4c13e838ca7070eb49c153b580864a2c01553b3a51601fa9d8c7850fce0ef298bc21d0276063498b81caa75f47fc0ab53ad835614dc0f253ab8af6162c34453a98b561a229d3c84510a94e9611a853b26d1) (ReplayFast.packedGroup 6 0x15bc12287cd8f421edc3e489e68f970b043e587cd0f4e090a5d9c30f27f12e862d4803f048d2c8e3d787a295a70c44a1d4ac98cca2ace27f92c693cf0b0415f8575001a09ca3cec03f0b520f723aac5a9007e092a32dc7350772331c35b449b8b4e196412582c307b31f243d0432ba67a1e243f1425184424e8a08ec147023a35fc6d48d1719be00fc2d482f104961ea43e08dc50ff209441418d6a84a3345c2618dc9097236d43328dc5007e16a46bf82f104961e9492487a90f821e843db87ab078e0d8c1d785f70d0616ac1288dc11b5a16e4432879d07b2183415d85d3168d0ca66b2886684a312fc2228dbc823b051c101820b0652338466d8cd103be00fc2d482eb04961e843d487a70f4a1eac3bf87c124920cac189831b04a2340c3e48117058a194c2ba82bf0f6e0f1c64a8363075a0ec408e8cd90fde1834341857b0b560a0467f808b0ba61d141278ba084a3045c1e383af07620eac1b88cd9072e0e4c5598ac905760d8c1d683b104a10cae1b1849b064250ec66e425184a2093c3ce87450be2022c1404329828e0cac19481471b020bac1d68283164635b2194cd1b007636041758c9f062637a42d1824b0f421ea43d387b70f921dfc738811d8696045c1b183a106e217dc16282bf04de09cc37186df0cb60ca414582890132219c6bc81fb043a0472195c03f0b522ecc17083130636092c3d487c10656343c1ee84b91b0e199434185ab1b1e1fbc2028d82865700fc2d482e104961e9c3ef87a10f921edc3d58d47194a0cac1418d0a86570dc4195826f04da15d427ec00d05890cae1b883c71a8217dc1958273001a0afa195c3710eaa0e7c397836304a20cac194828905160dc44328d25192e0eb41d085f70dd61b7c139879d1a6e219c04c865f0fc207ec69784fd045613fc56980cd13cd1d561d683ab1a5104761b887df073e089c39783bd0fd61f8c0fd8861023a02643628754994b00fc2d482e104961e8c90c87a70fbe1ea43bf87a10f921edc33a834b06c60e8408b84bf1aaa0dc415f8865058a0ca419585750ae6194c1378273051202646b986830b561b8c6bc813b073e089c1de87e70fd61e1444a81fb03161adc65284090bb535e617083ad075634a40a14d739cca111470a4d55807e16a4170824b0f521f0414184b91ae6199434185a9007e16ac6bc94c90fdd351e1708d158b5200fc6aa4bb3875a34546be8d0f05d62ecc1b88d469afb0eb41d5830317662eec1c880d9157d345668a8d0f09861a1c6c94d159a2a351c26182830d0e35f26a3cd0b1c7a35042bd858b0dce1a2c6a34d1585d60eb45914cc78fda226a591c371164532ce16287cf0f39304e39a8be78d6e226c3f683bc97531cd41de4ba78f920b0a563c57b0b161a0a55ac3ad075e0eac5f3839b158d126e1d683af07562e9c5d48391156912661cb8c1287b71eb41294147828e16a42d18de8828f126c70d8dd3093234546e78147061200fc6ec4147a8b6390c25c8119007e0eb41d78e750cce32cc16f8da31b3a005c00f824b0f521dfc3e0814707b606041fb8081198d373ea2d8dcf0972130c6838e4a9bbf199c3414dcf807e51746e783091bb3092c3d487c12485373e01f8d9d1aa9369e2c2857d0bd536761d683af05c20bf416c86671b4d34f61fb80869a530e6c5a44d159a7a345c6838d470dce3502683c66719e316ac3414499a8ee126c01f8e1b1ba6516c68a8c9519e2334466e84991966341a68acd15007e516c1d683af28ba32746ce84b90932369c33382d905c2355224cc30909313456a2d8d2f1a2a32cc6a384b701ee0d8c0848cab1a52015420394ac99670eb41d78667061a0b6224dce1b1ba6516c15b8de5193e33846eb8d1b007637646e78ddf196612661258657097604641e6836307421e843d487a710561dfc4468499093649040a386810d2a05943628529032e087439486bb2462226402a87e103f61d1404b84fa996703dc01d8ce119660d8a6efc0f7056e376401d8363289e37bc1868d971967092c3d487611bbe04246594ddf80aa06040384dd985c20c24a274dcf9bd236a401d945b1bae0adc1d683af04961e843d487b70efe1b9ca278def0cce0c3416f8d97002e007c6ec81c51bbe11146e78e6b1ce30a0c6b64e6b872e21926ecc119028606046ec8cb3082a020270dcdd3075e1ed470d8da91bde1b9c6f44e35856217a270dc03f075e0eb49f582e1294a15f42c287b528b638d467f8cf11a0e12dc70d4e35875e0eb49f5830b05c252942be8585024e1ed4a2d8e351cd60ebc1d58e7111463652738c03f10ba1b9c3d487c107b60fdc2be85850bd639c2735c03f1cea386e12587a90f82386c1ed4e3d875a0ec4a484e35808e38d402384b7097a491471e4e359c9612c49228e6a9c370fdc2f54dd3a8b60eb41d78dd3007e486c3da94a527d6194c170830b04921ea43d387c1111a1fbc2028e1b1c6a366c25b86b10d01486e6e9803f28b60eb41d794c51a5e486c25b8d470cce0b6417082490f521f04a6387eea43700fc1d683af2436351c33382d905c2532a90dd45b1a5e00fc1e383630b720eb41d783b10cae533417082d705b200942c582811a16531c90d879f0bee3502a66c03f299709243d487c107b6531e2028d28a98b374ca6294c6a99310146b854c7807e0924a2d94c70f521f043f784051c35531e3d487c10972))) (q (q (ReplayFast.packedGroup 6 0x2712a95c06504c554a651f8b6306a62d129a9c22726a54a3602f84de987b06d41c74c33986611ac61e4079a51a01e2a89c0652a2548b634b922d2729543602a950caa4f089ca92c3b92a47331c35d4af18cf62bc42ad55218d2e35f28facf2123ea3bd2a8fcf051e5a0fec77c41a383461d32a8ec7290cf61adaa8dc015003a0212a8cc69702c649daa8bc06100be0d22a8ac7330452156a401c7b3100649aaa89c33704c5030611780c0aa23089c06043e787ce133a979c12705b5212697992751091030639d9379109102f606080030179543e18581deaa1b00cc03a928d113d542e0d4838a9ccb399435d5509912a220aa83c67b06b64302a82c7d129f534b66968074aa0708c40ef55018cb2045c1624d799af21fbaa7fc14929fb003405f54fb91221ada659c3cd196535362d18d4c8f97197c3e54105844a0412944c22b251153e601b8d2e89370bcc24d4d7d8e5235f2685c02d1a15526617e9498a72b08949ca53e18a624f823c7c3950f1d4fde11693f6a84b00eca1254f780720f72a5ec5972979495e2cb9256a6df08ac9b7534d845a4d32988c527262122e629388b88aaf15042ab49518b52254264ac03f192950be350942ea83f0e5ca0f532b846a4caa9ffc53927fd4cf6110933ca75b08d49d6455584461552424c73b109153d6074926692a300fc3f748ef8b6e16e481c48ed91de0e4c1cd88ec91df25441cb88eea953166ca54505f8122417aa79d20309b94eee11893baa9e310d40768462a7d31aa49f454ef8b56105497354ed8b82170c39254eb8cce0c343444d0f8b8a343a196c697065953a613a8d82940315649f7845c93e728044f954e78356145aa72c2350ac5280e3668a02942f285c20384012289285e77e83f91de9280e0d5849f0a72145a500ca03140211bc23d8c749403280c500846d142d538e2fe843e940711e423b846b1405538629c84aca9bf30c42378c24a5130ed494488a49e0308c407382189def538c77b94e10806537a77bd4e31e023bc41ff8ef6a9c75394a7094e329bd53967808eeca9c753842059142a9bf537c8ad54e1880e10241fe9186a9bf102c20091469e033c0478b83fb1df53c0620283f91e01537633582dca9b7153c074821891bf089c0c348dd91ba237c2c94c8d844208ac113898a957315042a28c8c94cb2ae4a6d8bbb02722992a6dc1410276291a55cca1f157204fc56d46278c4e164a9eec53508624f742b381fd0402146438c8464a7ef037c23e93f7254522d639d88b4a9b3038423a861308b9159611c87410ac9535e11880cf25295356119927ca9a7088c0e654d18cb20b0a69bc03b1a6d533e5ba8b8508e22e1aa66c8391121509617e824a98cb0104a124a0b98ca320c2398a0aa993009421f54a580624e02a37c3f724292ece2d78bb28d0312ec340542580c2347a922c04524894c6e08b82c29b1f16dc6a5d2bf1bf9351618592209a6751bc03b4d2d8f5a1d6a693c127008e055a68fc10900fd344602a94249a1b4afc6ee474f8e9e351266ac33105b11e6e01f87568e9f4af466a874f1a961e6c69384451a191e6e3a78d4b1caa4af466a879b294a347a686c6e51a751e6e3a78e550b3a4af466a8d2d1a1a4c6c6a58d11079615dc90c863d0baa1e6c68fc6e51a3e111c69d474fa57a335472a874f294a34cc2d78d1e8e9f1d3c686c5f50bee349c7218d0c9a670fdca528d1f1a47012490a474fa9924af466a8e550e421c4c2a5854f0e9e347c2238d3b0886349c27786511a5a18f463884571a451d3e2ce803f1a5a1d3c3f7479b8f361f0433c83d69a2315342a586570cb234cc6c78d10a997115c623547b8b2e51ea659c1210cbe32caa64cd9d1a65531e294852f18fd53161c68e70a95b01545f854a587f6348a95ed2bd1c8652460598284a90351f41235479860a3a02a27c12105894f1622b8e4aa7474f1405f4791843e1e4295ed21b257a024c01b93a30a92152c3d4876b289d51b602192c102ad4e8e9d18e550b2e518e01b8246a89f02fca05c1b90a794fe62dc805504a54f0632f832105854e8e95f8e5a800f0ffc00353818b3a091a9b1c22f0e760ef493a92f2a6734f143f744938e8a124c3cf531b8b6e348a95ed2bf1c1d4a3e021924580c2021291cc12705b948c6059844aa43702cc2274e818b3a496273ac37110c939c63338127061e0b72735c6b31ccb22544314c5398a211c46294e55a57e3952725c05b0b7e0fc2271c5490a9a104427147518ea61d4202cc0590e89390e2a5854f1c7b02bc302843e9c374d843774de58a9a152c6c74dd9807e518a6e9c0e32701373e1118db50ab137263b4875e9b8b36b41de4dbd8e6e11f49518db5911219226d6d31b0fd1368ea3780789b3b199495e4d93825212a26c7c3d3251d361e2908af49b071b540da838c9aff1cbc36293629afb150429586790aae2bc697186b695cf2bc45738ade9af34f042ec4d7383fa4ce26b5c05b04a5359604985f528d9355638e86509a6f48e41254d2f8b2e52f4694d37b048d3496328873d09c9343e14982609a1703ec0604cff812602ea66fc3cd023e023c3a2482f8cae048441794808857024c2154cdd8b6e100c02b83f0885717d42154cdb8b6e100ca3c4cd98b724fd2668c5b70806176a652c6a92815325601b80311d01279e13d81b1070d1f2e09082eb058a0f64125456f8f96) (ReplayFast.packedGroup 6 0xef2b17c12d095158a6aac85d31b69534e2e986489867400425b8fe09863065c29194d2984f30c46129629184d30c6619847718612fe639c83bc94fb16a43cd48d794fa0d7c46b4bf38e72191a444cbf908e22fca322c8890c8958b61138184981330241a98a94ac57049c0a95065880e4192b14c471183d4c5639b9314aa1354243215275845e1cec2ad92751409589e2188462ac4b07fc107810eabf70f3c20c4a25abda089c1108a2495ab0e4c1cd8ad49927034422646f38d8e065437947958d8a065c29484f88de71e543794c5d85be0c6a3edc5550fb64daa62dcc5d192631dc2368c5a95e31ccc57845ff8e461c842ff82812bf6029c10c432d865a07bc1bc56238cf214ac97b54058cf65874a02562193a611ac4e8561f88e6307ab0eccc70d71586e663951cac330e744e7523ba47632929aec05b04a948ae0b2922b281130561cc8c1493cb1a44349935c8c9714c432549a19342268c1cb89e4ac2f4b442c95615a516278a4d0c39307362682b09ccc7281158461818ffcac1f089c10e89a2a1033ecc1789080ac1b054c1894c15872a3052b05c87f0dd9554eaa9802aac1304cc25656079dae0ff48684999ac0e26644f8835d132526661ac835b1331581e59989cf06be263a9fdd15f23160ff478d4bafa7f62ebc4f853fba7f60d6c1aa89caa7f74fec59955d7858e575c1c5554daa7a48a26aec05b2a99278e020808093bf278c6ae835f06ae277a4f1c9f113320d4c4f1560587320e6c4ce54dfa9be27baaf4cf132bd24382b01cecf21c2100486a5601859619caa27c659289d57fe0a681deab0f1c6438e9586aa170feca5c4a7d91ae0d544694a7394fa542c5394a7d88ee11b453e55fd858e279aa87c1a92a1e0e2aaa9c7230e4204acaa955fb815657aa1dcc735077157e617590a6abef422c1799130abeb04a40a94acf87262b3aaf9c66705b557c60748462aa4b1cd4a9240e781ce019a79ec02d005e3cf2af7c5a32931549e39a9526a077015c02a903a9dfb57bcaf8840b07fe3bf2af8cf210802464aaf7cf132306100c8e355ed845e088c1148a1eabd717fc1404a17942e3c4c8ab83fd230557a60c08ff4abcf16ac2f255e58b5a1792af1c2ed210d564e8608fb305ea4202a79d59329e557862dc903aabbf29a410e8adcabbb00741404bfb86b62feaa83c3992a0d0286050809f0431576e4e2846b13795766512814114a5575e1038344abab00940a955d38cf619e455f55cb86ae572aae8c35f2b7156f6ade8780a55b19ec39992acab9f21043f5559982ca1a541ae9598ab9b1a540b2949fa93e1aeaae5c729043a04ecae4c6792b6d571e54d95c582762caa065c21d0195542e2388a6c928b104422442cf859e542a46bc8d706ae2512ae1c173194a18a4316871d07a65644955823d0691570609391eeab7f08841cd83b5198e567aadec1970f1156ee2c2858b0c6154ce10e9533077156e609d8227073614c41da95338fce1fac3c287932a6556de0b186972ae956d61ac8b32a6a70d141a1816f04c11e2e9a9878a974714c45d152fd82c64bf26bec2291af956ce09d9574ab6306a4ad7c2c7071556b611e8241068556ae97186b8aa6754cc0c352ada55a4c02ad4d34b0d8e0e5cad3c8a10de121a62a293110d8a211443455a58b82179a2f2c5c10bc9568e01892652949189e3158626ab430b3c1c5559f8e5219e435b559782e6565c652559d8a764c62acdc7230e4247fc0a95599827e19f4aba55978ce20d22acac04702a5564e1e984d6ab2309041e986710b25563e1ea844cab1b0b2c1a252fd845204ec97e92e08d7b1b2c0d084f88d731af437d86b8ab170e4c36386790de14ab642b8855112a21fc35b87012559557626e955d09ad56268e3915707f6460aac3c51b040e137aac2c13f154d560e33c867b14995606362819717471bc43cac79503992e7e5cf8ba32aff19fc599557d8cf619e45954b9f8cf619e45cf551186be5442abdc173116155e687290d307f6431269bc1191a6d55de0d585390a31224e44986b6aaeb527c35b5573858e493aab8d07308124182ab7c17306912be6ab78af9158955be09c813b17b92be609f8af8aadb058c0b28b3eaad708a411289c4aad31ccc5ce4d6b9d063e342048f729007200c6b555678e5a14ac9805565858e0c6aab1c48b09995586297839b1091557e27093e8aabb05b4256555b82c60cb23a4c75d0e91133e34a84ce912721fc44955598e6e156a8fac163030d2f065e091f4aaaf16dca38553faa7e3c62618c46d1861555634b83570d75368e0188da2a7ab4f540c35553825e0862915d22b0315554637586e721f9553e36c8860aa9b16fc1fa554b836a06b4256554980625294201805724c9551e0c5922b0d6d55160b9834687b70f6c3d04e89806200dc74455439e32474c2019188aa8327742378bd4aa7f45741fe91889ad716fc6b5553d83fe1372a9dc22107360ed2a9cc8450fc954de01b9247291d54d601b80bd248f510c12341eba48e10b20c6c03b048d06260c681eb031154ce0f781ccaa6312242634c0d861230329a9c7d3065930362618d148f1f1cb43c74baf93be0d444e74a978e6a4d4a4c8ca97175e263c1a88990975f0d5c1ae89ca952f278c599834f1331297652e8b33175e0d5c52a4a5d952e0d741a88a5c952f30341a78a96aa5f271c4de952d88e2)) (q (ReplayFast.packedGroup 6 0x37fa70cc4bd098637fcb1e8d209c0f4c1c24a4ccf8e8e0fba1f6ce19199e0fb473b4df18a8e150c2fa84269a9301d43b18828999f39e46f88e190a8e15046678801104611fc31985ed081e397a667cd49199e38642a385452da9352673c8df11a92295c73b4d499c32352440f874728dd372e2a3854528d1352673c8df11c32151c2a0848101ee352473b8413010d352670c83ed8a8e372c6a485451c0e16dc1f688050f5616740c64e799cbe38644a88e791c32151c2a287f10e8e51bc73b84152dad51be2a385452dc539e670c8e790f3716543cd4e799c32151c2a0946f0fe21fcc3a3882108fe18cc73c863d1cee381c2a3854507da16cc2f456cd812610a2a37cdcb1a92386401e92a11cf1386670c96cf1be1386670c8ccf0802381a70cca571cee0ffc70344978a86151408c84969b9739e4b668df12dc239dc6e58e190a8e150c2a285f5084e202c3ff946f14ae5b5aa37d6cd1be25b8473b85ad28dd5b8ea348e06a8df012ca3756e19b9638642a385431cf217d421396df8ffa21d492b4dcbad9a37c42208dcaadbb04a40154e6d8e8e51026e5ce791cda1bac6e556db8e7a1582b6cc73d24c15b5e66796d59c0e5b4e02b83eead9b5b4cb668cceada75b3c02185470a8225443f887f30e8e208424080f700fe151c2a2804f07de381ab68c65f09395b3e1fc8e06ad9b29f420584071cee37c49128e5e83331edc04c827303321d12161c65f05855b2e2fa842cad9300b403a56c7900a5b163d594a48f9b1104af8478b8e6e15620a5c0e30295045619087cd0485044e08a8113022e1e2ab61c0e90e22119ab60c73d0c46159c10084669f5b0c241798facad7f26cc0378a2aad7b160c2bd85eaa7af19ac16c4c4faafe2f1433d8c4ea6d706549eb936aaaff19e4abf56bb8cda19a439241378d421c9433684de80e301c409b9428ad7317141314a6b8e521b1c9b58a6b0de15ade41187f4ad6b198c3308724ac2708ac39a961307794c2636285250dd9368607193089b3f36846cf8218ad670ef40fb87e70f0a4fca9d8c22b06a64ec49ca46478c2611d4323532984564ca2875d0eb21ee12dc86456b18d2a1aeab57c4dd2d5b083c233523599fe48d42155329a652040ab55c1650d2a1cd41de87e70f0a20f444a88df282612ec35b44cf82ca133a9f9c22527e54c4e9898bf88df71bec1de455b8e6e156ab54c73108fa156c42b8859112a221435996a78e0e19222adc22d08fa156ab52c35f24e55a8e02496a18b5a485206ac14f01aa079ab43d68716d15a7633d969cad3f15ec21f5607ac0e436ab4ecb330cfe2e22b4dc5d31661550611e82a293a75504b4c89d108da274ab4cc47b08ea2f0aaa0d54117954db69b68348ad2f14eca7256958c2a534ab49c22b0775534e39894d2829718749c2814b052151462a383a90c3a51441485691912a1dcab47d329020148de01d824b246e050ab46c22b2c3947868f09176ad170c4c33382dead13020c02e846693f311d44fc56879712174c5c356858ba62e5aa91d523077957fe1008209019a540caff814f28415a0e38c870d0ca158a639884772c515a0639a9379845e4de4939567f86da0d12b3ecdd3270a052e40e87c4828b052c00281449ab335641214dcf8e6e373ab3dc393153d304656c8397182159e6550839716910a7e14f9664ac9b2e4c2948aacac6314b4b265579aaf258c486683f921ad47ae28f91eaacc309ecb30563d83ba58f2b07c2252c1d5636351958caab70d5caad55978d52565a34ec61d0d3959de0188248aceb168ca3142cf8d9e0b3aaa2c6a92a8950be0b6942ea7ff1b449ff4493879a124ab1bd6372ab159ce92883d6ace3005c00f8084930b08fc142497f92fe26142458976acdf00640108084acdb4d5c88546318b8218c2b35c0432b3559a61fc84052235599e0c59313076959960309640acc712ec7ba51e1a3c212e4809566183620e32b2fc52d0a4e2e4ab2ed36315414a5611b9294acb7171c12f47bf8bf61efc44e530d8e6e4c34323565996ae595e5b9835f1465595665284e4a0a317d42fb9050aca71674201805724c9594609d953297634a745d8905eac9f2d9c5b7847116e1222e445932ca33b2e745b1835f147d29d65398a7497e710241fe919c9117222c5f95475813a51d2b1dc0192c75593628f8aaa9a5b0154696564b80b649e29cdc7550b5200fc9cd5645ac8a0daa7decfb51f8e12dc7de53578eaa4d5c4a85649863a58ac18a5647863a5916198831aac8716748f451758b3a168c2d49174ac83171c13050ef8b8e0a6c1304f1dabea0c6274ace95098612e48774e95a1a212ec8634e8f9e3a3a3c74a84b71d3d3c76b2084c309723c72b20cef909763bcab1fc4df09c958f602395f4ac77009c120963582a60c6aab8c3912c692b5656a8b60a0cb4314765840921c93ab68328eab1d6610147565065aae2102c8325639ac723b9c76c84051dbd58e6b1c840b0812441ab1cd10f080e44b2b04c5970b4245b2932c03124ca092a03cc89f006601e2aa9c2412aa5577e3389608a293168c1255035a292392c81a54a99dd244fc888803329524d5c124503980ae015481c4a25944a577ab1bc7371b6936b639c8dad265d58d60ca8250ac6744648949139227653e47b75631aaf210141ff90c2ab6f0d5cadb55ed844e0d7c5fc55dfabda577ab0ec7352c3a) (q (ReplayFast.packedGroup 6 0x2a3c6408a83189630dc1af89e3197d306670183f91bcd30162a1854118fe150c2a08c8f180319e41f64be381d2119a57acd09244a32b42008d20951f398c25e84c11017379c69f87838096485233ec5450a86169633e83ec81530fb42a185450152169433ecc7b0cf232222d2c5470a8a150429a843118d104c662f867918d902a605484290a8e15142a08441088a379c671813107ee10546e68cb501f6015c2408ca707dd04c622080a9026210a42f68de6830b1eacb3a413181521104680880b07da150c4c08dcd080232d4a8d808729ea10fa054cd01101610a41fa83ed0a8630040548209015a10fc09884e113020fe42338af51c0504c66808c01015211141f685a50852151c2a185450a822a3c0988069080e227c6b98c550fe228443a3806b07de3062098c5430a8234045478c010152081c21483ed03da07e437f8783026231fc25684c3030a1e1c44c8c8f0cfa32fcaaa8be3069656346024cbf8e1207b40fc86ff245d31be38e84de980334041f685430a82157c65f40a99a02202c1f685470a8614fc2a0878309a6300421f8c6f18c20054054853b098657d464b82189803300410a872308cd3006680878309a60fb42a1853f0a820864a6d845f01e2300465fcc7f0cf2323a60cce0319ce105407d8cb69803150c29f84e10aba5aec2568017010226041fc8407196d2606625867918ad1e0e6698d0110160f4421483f507da151c2a18541088a1e0c25b8e4519e630044c08c6f105e10d426f92030086589465f80fb142130061e884e10a76213c013843f105e137c107846715eb188c2f24783826a1474384854303ea07b40fc86ff0a8231fc270853b18962a0c0448c8115ea101c0c287830f0e4a0444c81cd2aaa1aec1cb8c01069655cc60c4cd387da16942228d05096e12543a987f724860f7401c8cd29a0b34041f685430a8234c42618c7f09c2312c1fc8df89a030fb46828d009993101c6644d0589fe151c2a085350862318c25b8e470dce36da680c3ed0882359c6f54ccda9da164a013c019004e054a427c0152ba920be2e186a10b25202e21b83ed0a8e150c2198c61085f19e46394429885218f4217880b07da151c2a0847f103e1d1c6668e5e885f213c1f68429085e0fd4417480b909e0fb4214842f07ea202c417c3ff081637346848cb690170fb4214842f0c7a202c68084290c7a151c2a0882e909f213c2144d019b9a11046fa484f909e18f42a3854108fe207c3a38ccd1bf5213e1ff8dfa885f16642028d6f103e20843a387f3199a4a8401c8ce707ae12dc70c8df888530fb42cc842f1bd6101468084bd1c0a372c3a384290fe2385c3f78039109d34062cc8deb080a0f5c3f88747199a381267dc5430a8a31ea214c5470a8610a2666c3ff1b9510be72c83f51a1233342058cfb1a0a110c70b8e051b962004406842e99f70fd472c8d09199a102c2a3854101f61204981881e885f10bc68e4ca790462002427c4211a1d1756b5b87ee885f151c2a1809d0bf610ba1fac3ed07ea16b42ea884f1ce60ffc70249e38802380a427c5ad1b860ffc4278df52dbe37c2427c3ff0dca11046ff480b8a8e15046f8847f100b208440545d587da0fd468088050c7a17542a38541088611fc40f87470ffa372c6f88df4905f372c400882308fd20162ea8e59109e151c2a18541100a20bc6a184471cce13046268c4b27ba3102402c5950822333470280311b965224402482f8092111c73389e3199a1514afa81531c8e049c259882f1b21278e08489e310e3007c0a9484f994e175429f8e59260e213c6a181d103ae371c1829677199a04242089614909f0c24b3b8ccd0212209620880868bab175431e8d051c0a372c40287ab28f2371a2eac871037216542a385430a820f7c23f8e13105220943d5884f0baa341473385330cfe49622eac5d50dca33ea438c8711a0a18f42a3854108fe207c3a38dcb19cd21c62ca85d510e24c1e3d093038e8e372c70248718b2a17542ca925905c20c241798d43260636422eac5470a8218f423f88291042209c3d5887710e24bfc30685710cf61752680c3f507da4c1c68053038096483a680c5ad1ce616541ef8d012606384e2a185410a7214ec62a4d019a0200dc73994690882384c6b292ff110e0b840448d3ea8d34c0c739530787ea16b473983ed088e4c0e3728e629cf304440a94dc38dce370a1fac3f51bd6359c1f64e77802a01fa6bdc67f25fd35be2a385410c7a11fa214c8010e8e20343f8842900061fba6abc4e1252d1e6e2a385432d990fd61f683f50f3534761418d7a9a1f399c68284451c2d12562a185450cae12521fac3f51a1e10141fc8e029a1f0fd46f38ab387fe37321facab31bd60fdc2ca8dcd0802376c65a8d1d0f421ea43d287470ed649241fa8ce30212056a1fac401196a151c2a280371cee523c05d8d6f00120fd42df8d5700c2343a73bc5470a8a11ec306924b0ae235bc1fa804f00b6343c6ab4d1d9bd634746718037260636aa68ecdeb110e347473b86e51bc139de02081dd1c0f59c40a940a5814a00aa6b3c6e71b552ace20383f91c0a2acc65b47f98a8615143fc4ab38a86151401f8ab31bf21fe625b86571c0e1fe2559c03f0afa165473b8ce71ace1d5468a8d65097a130c6fa8dff156634826b3c2e10612359c6904e779c321fe43f887fd1be237d42228e5f8dca) (ReplayFast.packedGroup 6 0x2bfc60d839704722a32455c1b510631b541c5480b91561fb41dd47cf82622ae409885430a8a4f7464447cd8406159a21ec39b047104c621e8131151d1d462d58650826304c410080a90ace1d442d7844128be278a3a8c131040248a4270843d01d21d443e687cf07f2021c65b47cf810e32d23e6c407080237323a8c54316d910be2178cc91bcd17961de8cc70d69164643a924a887b10f424ec43108c110f638e8131041e137c25080a90cca0f4c22f80f101da0fd4341802b0b5e035c2264131ac4e04c2217c405081632d21fac5810b221a0a1f6d5470816549a11cc53127a6192a098c46307da150c2a0843d01520fd454181310a8612742f28c5714e210bc1a5835f0472308a217c54318ae02a433a870903da07e437f842e8bcb119c05486232bce129660c84051565127e0e98152893b13ac1f643f587da150c2a08463087a150437f81f903da150c38480a907ea199433386530a7e151424f898715261794b5a83b1075e0eb41b194871942326c64c84a5174a301c60e824f0242127409e82690ea117962a18541191e02a4332862318de579c64881ff0ace1104b428c18893f150437f81f903da150c38480a907ea199433a853f093e13ac25296b50c4631bcaf38ca503fe159c2f295751522174c2208c188bcb28ec1ab8b40894b199433386530a8615141d583af06c6328464d8c97024212745698831193a1f3c52c93c0893f150437f81f903da150c38480a907ea199c275849f0a8628ea24fc5430276127c1a5835f06ae493c5f694d51595127e05486750e12150c0f681f90dfe1adc44c878703164fcc034933313524c642229294887b13845c943f58cce19d462a8a7118ae0fd4217d57502764ccc57143f586960d5c9278bf487db02a4b13846707da19944b643ed8e3a5572098c3d10b5e485400c898081530fb421780a907ea04c41f680a90e1e10f4217853507d910f6a9e856288531c4438796ae82630fb4098842e87eb14d42b043ed92c60fb4054842f08520fd4405846108c61c7410784dd186d0fd61fa8963015215142a084a487eb258c21780a907ea15142a083d318fa127c4b9843c894b25b463e44298bca02a421484a50f9a104c72944a5815210bc4b1843108c2118c38e820f01da03c426e8963079e179421783f50a8a15044bd8627094a0f8401547cd815210bc4b184311802111c67b8963015215142a08cc10f9a03ec4b68a0c835f06bc01549638a82151c5bd480b9bb612dc25e8e3b09fe393a2f2c0a907ea151c2a085e5188a2c0c1f28dfb080233022f2c42f01520fd42a085e507a6202c24f8c1712c610f6313846108ce10f41079616982f1794217880b093e0f4c05483f51606485421880190c4e1182581cddb07f237ea405c42f0a8a150462884310a8a150460b45e5885e10c42a28541160610bc21483f507da31dc28d820908ca188c63e85e5101531de38c8460960702a44b6c4d909ae083c38e84668b4b0d5c916442f8a8a150c2d280a9151e10a41f692970a8e150c21781ff040208d426e871d08ce31846178c7314f62bb409d896c885f48a4387871109ba5ab42174a838c56119a217c5470a8610bc63049818866164a405ce45096e12ec40540a98a8202a44c08a8293c71184231871d1313083c26f40a981522c0c4c4846108c61c64104851a93132c0c05484611606278c4c083f507da15044c48c378cf22ae24c4c3d3093e189c33c8988982f1184af88623141a11ec6454c0588c2118c38c93ce9803144c28a871927b52c0e4f1898107da151c2a0867918ed2bd66b292fe8c3706d430d49e39302150c2a089e318fd2a3e2a08a838a862e4a0aad55502aa556a4f1c9810a8e150463180a908c20fd4054898113c615044b989752b0e127c31349e3930215142a08c7c930326041f685430a8a278c644867919f508e611c927c93c72604098c3ed27ba151c2a28130930310a41fa83ed09c2278c5818a8f0bda0fb44f183f5085202a4270898116062a3c230854715064efc6008a8115e604ec2988af51bc20fe46ff4b0393020fb405489e30a6a1184217498187da0fd421484e113c6150c3889333180a2a3c2af8535130210bc3118c0119222a4c581847b0276285469f80e92b3659ac023810e885f151c2a1842e980b19342f24a838cf231224f1c9e30a861b4629a8b828d9b1b34368859293c710a42a386bf1506278c9ee8c6693c710a435f80a915061bf4384854703da4f746158a77182e0d7c1c995248cfb188c23240a98a8e1514054867d086231b41f6867918bd25b61af8cac815319f421883f507da151c4f18c05199a13846338c49015212f426086e915ea36aa054c9e30a8e19f42188ccd12da13846338c05086e02a41fa83ed0a7e328c65f8e3f186e1cf42f64ccd93c619f421885470a8231da65fc4b7097637849128d38986f0f44285849f199930164f1867d086202a421483f507da151c2a08c770a8e13845478c6693c719f4218854718022dd233ec0a90852151c2a1867d180a138435f89e3150630dc65f8a7a986f0fb42a189810d7e151c2a18c3718e632feb6085ec986f10a42a18c3719a632fa61bc42907da150c2008c37195a334e1af8b5e995b1c240f681f90dfe527a61bc4c11bfd2a0e384854303da1bfc6408a83186e0d7ca9149e3815219f460286bf09c210a41fa83ed0a86))))) (q (q (q (ReplayFast.packedGroup 6 0x37bc2f281bf03f61b8443345e581720e7c370822b24ed15be1d683af166915b61b382e106c61794a2e8d97064209142b6856e8bcb0d9c17083630f421f244b185e51b2d258e1908115000a0afa2f2c7a129861f243db836705c24aa4139811d001a0c442f282c48fa30eb454f471b806a070405f47138b464974b3a47098b721762316c3ad075e0c2c16b45e58cb237ba2a7c3211b011296113822b132d000670080011caa12942f28de3088638447348e2b000e34ba000c001094a17946f185490a9e38ac700862d198a104c08489f28c5b12942f28de3088638447158457080200042a7862d0e12311a316c4a50bca378c2218e111c56115c20085490a9e18b43848c448c5b17946f18e2b080218b42d6800108fa52b46b185c50bd21c262078e5080030004316c5a31cd1000631984a50bca378c2218e110002331401882470f4a492492a8e68800317946f184a50c6618b40008e551c56110c708854f08263804330c45716cd000625285e51bc6110c7088d8f0bb221ac43987470f56091c0008e01111e115c715462d8e421c4c32884a50bca378c1fb96a28bcb1794662862d14f917962d4803f0bca395412387a90f821fbc1fd8e008bcb129408485e51c56153c2d4803f0a9219847088e431aee39a43f787f52492492c31989f3082a3942330c5e51c56198470046ff803a39da331c47d16f512962528cc519fa152495e8e51082a13aa252ccfd094a39bc2d386ff1c22390c6bb86632a6d1c169e3889e8dff129473785a719fa024c01b82470f521dac37f44a5894a015c70044a599fa1c6c10687051c22390c6bb80911b3a39041e68709094a048469d94c51b191c2601b874d0ed21bfa382c421089d1bfe05d866381f638aa330c45712a21fc43a387fd1c96358c2e2806104c251d41498d768c5b0ff470045e59c560fe47004537881e4b9a252c119022e36346f28e4087b71674a52937b19a10cb61ed824685730d4415c86970d8e0cb4448951c887b08d42b4432d8fa21f5419643ed8a5e088c97b43b9835608d429b81e283f3149c9e841f581be4e420f6c845107506ceade818682630ec431687248153151c05481310a862de2054c1b30bca04c405486750e12151c0f681f90dfe151429a86bf03ea138462f8c2d18da29e41af95b32aea2bac09a82350356078a0fac5e50a6a1afc09880a90cea1c242a381ed03f21bfc1dc81f514c630d461583ed15b256cc09d834b06ba0d5c5dc8beb249e55cc1878c111a310fb62a381310bca14d435f81f5183e02a43a886830b5e16ac25241f58bca14d405481f50ea21a0c2d780d908a507d609880a90cea1c142a381f503da1bfc33083ed18ce2bcc21e8a8087db179429a8131015219d4384854703da07e437f83ed14460d7caa3840b2c390fb609880a90cea1c242a381ed03f21bfc3318a7706be0e6c1f64663873614c46df46619882261c56f43b989ce06ce2f280a90cc20ee429a85af0ac607f4a2f81b2877302a42f281310e0a151c2a181f503da1bfc1dc8c61252e30bc33a86628cc3179494b8131015219d438285470a8607d40f686ff0cc230bc1dc8c610cc714ec576843d14f50ee62a381310a86179494b8c2f015219d438281ed0dfe53942b08a7b15da1cf463983b918e119862f2866112c607fc4c085610e1e137433149879892574453649818a6a17924b1c5e50a6a158a330c0a90cc216ac09885470bca258c581841715bd198e2f29297026202a433a87050a8e07d40f686ff0a8a2602330c5e512c64a5c09880a90e0a151c0fa81ed0dfe151452c8661185a198c57549638a6e5392331cc5f0cea258a330c0a90cc2199433185e509b6081c29a85169303317c6168963887a29e20d9c5170e1a15820d7c1b3035d029602080a48bcb04c44b1449d960a11ec4d54131893a04c229fc7cf09c910be2d7868287730d7c1cd85e51c360ee2098c131151e1d04217834b141a1c4438785430a7e261c92795df0f9d10be2a18541172615142a18b8b02621d045068981015219d4384854303da07e437f8a5b09c21adc341889b0b5e16ac3f68a7114ce308caa38069085d29c60f686ff0779296e21481308bcb02a433a870903da1bfc31e85e494b31a0c0544a0d8a862e5a4c4c2370ac5261e4c3835f06aa296a4c3ca6706ae2fb24c0c131130e1d0424e8981131126a63789361077126262a28543191230ec29f80a90cea1c240f686ff17cd261e24e80a90cca04c4388870f0a8615142a087cf190d127609887110939260609880a90cca1c4438787cf9312119a098c54102621f3c5c2497382722f6a3e7c1310a864f745c1453f8a86151461d835f151508e61aa95be826308e49998239026214fc11c93dd01521f3c34382390262150c2a2897318762a2cae58c0312f70d841e14973aba22a2a29fc5430a8a4f7457e4239826202a42a185450a82321c11c853f15fe1d4434185af086211223a8c6630cca539a29fc53f0a62328c4b986232d6a1d4434149738a8a15042a18c870e0a07d40f68c8b0cea10c49988c01183619941cb868312e616bc9184239826215142a08543190e02a433a870503ea07b411c85af0b564984645851d086214e42268aff016625cc1cb8c1b106306d430d84ab106125ce9ec92a6847302a409885450a82150c64386750e0a07d40f686ff0d06199421885390c36) (ReplayFast.packedGroup 6 0x315c49d4cc984ce0a12662c9830c362562660c0e1118d32fe1108197039932de362872f0de132d63eb941e995b08343924ca38622055a650c3f908ae2bf4404842a993f06a41c345918f6e164204bd58907f210148c94059812e016264ec03701264dc264dc5a30bea5044125491b8b52376248bc91b07ee245c011801b0109250618283032015246e48d83cf1282442c4a887fb0f56326c2c7857f0d15326e014801b227a221c0ab8fd0990f4a5c29e444b81a2112a4a0c91b0b1e00a42bf801b193625043458157190d326e18283030b1e00a42bf801b0d16055c805491b92360b849ab491b922e4b141e783d1229e451463b891b08ae455a64cc0310b4649741234917879e285c48b4c97858e0d0c1a0871714cd245eafd89169923089cb0e4c8f8b421834928889e991316fc9ae4c87879e0f4c63fd2f122e2402c25c91da98fb0e9c1d4893698ef0f44af84c7381be31c6116810098df033c2264c6d845a11f49864c458a763112633c3d118812ace5598a9e91c30ce413148d591c2186c46a4c61929e32944be4c5f83fa49f262bc2a5122123e64758ca511e9225e44b85310a5e25d244bc8f30a5623e240bd33b102e225a628c2c706292e8e0a0867f1745312631783d101e61192623d1d922d612dc8f34c4581b21142620c62308c130ee1e9816302ca25224b7c0d9079e0f442254949929232944b741e38d8a4c4439486791086569a0d2c1a5029a078a61bc69506be504ca6686b6951b0e6c5464c2f8726588a616d0e905ee44c2611c305153d307eb18964c8a171c942858aca983b5adc2414c1baac22a8a60cc2c706d9305e2388b66980f455c8e584c31fe9300e7fe84b9238502b6056843e980311ac5f24bf5aac2266a5f6c35d16492fae2d4943097cf2d945d2c39316a9289e57c8a27028229525c5c31106d92d0627f853c96072df42398b9895ff2e741ae8b3094c30e545304afd80721fba57acddf06252bb601e87ee95c7166c2dc8d7889fb0dc427e82728293065c0a4483f8e96179c879445b8d2a059423a861301c2116c41f84cc95bf1aa4ab74ad389fe577a3dec7bd28892b361c5948495975aec2564ab9a9561ea255bc665156b13fc2564ab385e60c141848faa953f2a7c1788303211d2a7e7ec82eb1f612a46170969c951f0e4499741cf832a0e5c0e742eda476493a0a4c2230a461e2c9d384f8822b36e417681470406082c0a48d3528c204540e081c519ea111c7264115822a2a6c0a483031a692a3655b8399072a2b320a4c3ad022a0ebc9f58d8905da051c0a48a8d1c9a111c2208e5719ea38342d1803715212a363758e568fa303640f241499cba1b9c72b4115822a36243e88e4d1b72052469a830f1565052608a8d8928b638e43e88e4d096a36e40e2811905c200ec0a4877d8efa1e9ca1447d185c20bb40a3844719ea110472b8a8f1c19045654f811505da051c2238284822b1f4408a8a8d006e33d23e8ce4d040636e454f8d7506e2082c69a81e3038a1f42546cdb9153e35d41b8836304220854101820b156a0c446cf80d915192ad67268ab31b71045672682031b722a7c6ba837105c20d8c1088215041604546cf831115671ba472e4a9f953e00dc1418cf4953f0ec41d694851c1a395c6dc82e10b461bac1258e4d0f521dac54f86e71cb92a7e2d182ed028e111c67a80930e362a4469a4a8f864e3882176ce57075a0ebc5478e5d05da3624a2d8e710cce38e469a82d90972351a176c2ed0f6e1e842d0803f1566092a176c2ed1aea168401f8a9f01660f5408e8a8f1cba36e41b886eb0f9621947268e3915923832559ca9f01660f5408e8a8f1cba084410a820304160b945698d9e953f0bb46ba8cf51b722a4ea2382eb0f6e1e8497f42ed807e36e41d883ad290a38345478e5d0b420bb41418cf51523024c2fa82eb25fe1e843d487fd0ed610b405f84ed072e50fc3e58e3885db36e41d883ad290a38341ea8d3505da2a44059811c9523168467a8093038202fc3b587a904952a3e3738db8951b0c8455a4a8b8fd6207423a861301c24d6407084750fd61ddc90d8100950715349c3488b88ea222a53dc29904c129e61c586cf0d1529de02196dc94e31cc43f387e9112a2214b5386ba94db0e9c0b1879694cf081c1c544c9a6021324419c83310a9296e39781970a5209424fcc0e113f12966351834706920b2c1b64a0d8ab24e9c27d49f38d9e5682342c5790d09191623e864525450ae61ca82b893570d84aa247218e321c8438894ed24f5265e30a87370ab611f46da43278b460c9a4c3ce951f792606aef8ca492c70c2c1b642c382420b0a370c12107b20b0a2fcc71d2cca0d1a2f2c2272d551756887910707fe44122b7cfad21260bc47f3456d8b521674866454f80724a8205cc039267202e21d0c0370496510c05c4367807217542434327806e2bd2192c5830af6179a144d1192252115c890426d8b1216042f3424f847e5502121c2c9068106fe0d381de828f36a41b382e106c6051c6b682831bd2338497f94b1006e1ea4373876b1bde1c6c05f8d1b03720e5c188830f156a153c6cb414784ce06fc1b88d812922051a0dfd45d075e0eb42b68d812892375c1e68147006e52c41b382e106c6327c1d08d9704861e843d487a70f6e1dac3ef826d04e60a2c14485f90ade093c19383250022337c08882df0cce)) (q (ReplayFast.packedGroup 6 0x9941e1858f0afe1a0c1558d390bea248444b8029079e006c1e9915f2316470c9489041097216fc7fe815706160b8465990a6898f0f1449089350cf20aac2c7857f0d060ecc46b836b21d10f1615989168337066c2a8891686531b0c36085768337225c485893505562484295855310ae225442d87330896151c1e883d30c36066c1d386972b3e0d5462b832910ce1b1449343298c3a23fa0cdc3d307a2186c49a82ab124214ac2a9885510fe0ca439983cf129a1b14378819b18ae0e6c68d88ea8337163c2bf8683065224d43998921055614ac2a9885510fe4c243628853102a215c41a885b10be112c2a38023078a161c1e98c7d04ca24dc30e80e3270a1a74433842508461a3c34a86910d26252c26f88d302ba08a43cb84f10336131426390430b4200f4b2544cb891613340f7930488970acc49082ab0b1e15fc3418897079e0f441e9832922be470c8e584b109724744682844b12a6186c4b4853c88970f441e989e309c90ca66a189208567248449a867912420aac2c7857f0d0600a41e7801b07a6457c8e184b9096234148e8853b02a50aae44b8935079e0f441e980a9099625244aa861b0e5225c436282ab12ea0ca44b284730566231c29e844a8653312466083a912710ace1e883cf08e631bc46342ab899602a41e88c4511e60ca44b082ab12ca319caf8897708f6231a155c0a9065225841e983d1112e255430d89710d8a24d4394894908da11bc4bb88c7055624e41d4861d10c21f8c99e82b286530f4c1e8889712aa186c4b881970a521b1449a872912920f3c46d8c3b043a16344b283291272315c1cd835f2a4a4e6454b432987520ca22c6c21d18760f4462484631272036c1d489788997163c2bf8683126a34ec4a384cb119214746a188cb0972230c29a88cf08ae34fc39489270052006c0a9858f0afe1a0c44b89350b1a161c1e8848b12ae259c47a88dd2be25744ae588bd1222252cac08ce7073a250a467c4b90052006c46748c3928e232c25c8d431192132c69d858f0afe1a0c44b802900360f441e9853d0c362564461895308ae233e0a98fea9197350c46484cb1a76163c2bf8683112e0f441e9918f08ae257449a89471a86163c2bf868307a6463c69d84570996232469f83d30052006c0a99005007a24d4394918f07f2115c724851d112e0f3c1e88535119e1b1446584f91086228498492a1089a1fc43fe9475050641da467c8f702762352465c72901520f440cb86c511e2233c47c88f508c2504c30794829193132c4a3858f0afe1a0c01483cf00360f4c46488cb09623472465c02900360f4c8ee84bf02a64012464c02900360f4c25e84b70986054c80044cb92de24d433c853b1a76163c2bf8683126a0f441e988c923b6463c22b84e50996278c46c48c98a7214ec4a38d3b0b1e15fc3418935097225ac465848b119125ae1e783d108ae3fac4b4c1dd0899251e6b18d670a7224d433c858f0afe1a0c1e783d322d2358c6b383d1256a232c24589350a7623264648c6711b1232649a88c911b3251c4b58d2111b123261e883d318ee278c464897f12f9232e1e883d312d214ec63b8c6713c6260c465897f88fa25fa6b3c96f1ac734ec2c7857f0d0624d46b18d670cf20f3c1e9917322d213bc29888f69acf163c2bf8683112e24d41e783d107a6186c60289530cf24ad26b1c58f0afe1a0c49a83cf07a6358c33c91689ac7163c2bf8683112e0f3c1e883d31a864ad46b1895d8a7a186c4a98959118731dc63388c308fa25726b1c3cf0b1e15fc3418d4307a24ad444b89350052006c29a8d3f1ace122c47b81531ac623526b3c3cf0b1e00a42bf858d0b0e006c47a815311ba358e09d8fe69a7f0f441e984cb13c6251c47895cb11b134ee2c7857f0d0624d41e783d11a7619e48a94d3b8b1e15fc34183d11a8634fc1e991af096234ec25c8ff103ba0f3c2264d218d2e34826a1c679126934fe014801b07a20f4c69f84b70986054c7f74d3f8b1e15fc341802900360f441e991af0972054c7f84d3b879e0f441e99151235612dc8db45538e66154a69cc3d1235134d634b83550d6d34c68d486e7223d34760a992d491d30894adb48979a3a225c4744d2186ae35f268ec3cf07a2346e06c844c985f1b1c1178c2e9a330e4c9674cc1989231dc6338939118e25dc2ad86152531245e1e98ca509ca245a622c3cf07a2311244bc1b907a20f4c660851d112e14a4298897127ce144c0fe8cf38e1a159a660cd1911b634644a489350e521b1c0ca83a5043a30ec660893919e625944bc8c7701be231a4bcc3d107a6484c4ba93dd13c611844bc860f24ed33ce2a38328998330ec10e89351892315c4b28cf30a8e1fac0fd82a7198134661cb89350372163c2bf868300520f3c00d83d30cf2054c89a47498e9201da687c22717f1342639a835f2ca1252649a83d30d2a1a5c4a44d059ffa12dc7ed449187d2124493c4d01a5f6155a45ec21d044a22f2662c3d107a621849a586c5198933f611692e899f70b1c1894cf78c2a58a2159c2b3122133d639f94d498c30f4c34a869718c125e62a2854312f133ce1af953a91ab0f441e988d499cf0d84163831699c70e5c976494787a6251c652896691f30f4c34a869711f10ca630e832899c303640f34cdfac162152445c6131115334e1cd8a5a81d303a42324ccd8e5e4ca249dc3a30752) (ReplayFast.packedGroup 6 0x8362728dba840b296c10b8213040a083495f8d9e94ef0bac95f8dba94b74afc17b8dba941b28cc1ac8b56940f330c2008e248bd317142f448c386e2230a382c0fb0e09278e1ff94ca930b174c55849838552097a4b7c41925cd1f464b78c628a971f444c185250a961524298852b1601260e3e885490a96260c6c38af6930715242a594c692ff00eca3847d18a3a081410687d092fb14ac503497988ea318a4bbc35d280925d65678ad692e322a43f088a7107a132a35bc39310910cae1b086b72bae0d14386832a92df11cc23a8c8292d701049d94969824e0c3c0ab4943928605b426c49678eca512a4b2c0df12912536294894c92c31d04999495b8a7206ac4ad41b5836a1b54ad7495f923a07824aec1a703c122fead882c7122e22fa4adc2312599256642f87ed2d49255e078802a92ab07dc0c54953845a588a4a7c0d3018a24424a6c197260a54e4a9d494b832e088c506494988fa08b4975494788ea54b24a1c4d727d21a8416d493d855252122efcf2322de101c8e445dd8206040402b802d012601dc6e480be8ad7177c2b585dc9277122c61b493986b6586c9f6401b803629da052c01b01491b3600d86cc905f006c41741af803606ba0dfc01b037d069e00d81a6926f006caff493580364d3a496c01b2aa5189e00d86269253006c9dd492780365082492c01b2819248600d92aa923b006c9da40c38036030a48cc01b25c9245e00d92009223006c901402b803600aa2c9c01b0b2512be3368501095d243694e938b0c1924060b289009217101457e49078a5e36f2480c2272ccd205640a844c91ff082c65648fd89ca107247dc22b077921461cd885091f3168465048f78086328a47ac3b315191c863918720894b1674a5742438b3a5092117c22f094905ae0b582428c5b049c31640a9815234aa479c0a91ba923c60548cbc91db02a471648eb815238a2472c0a91abd238e0548cee91bf02a471948dd8152382a46dc0a91c3923660548e3691af02a46fb40eb8152388a00cc01b050e006407548d5874e5462379c3970de5234e29495808c97087432548cf86be549a465c72f2b15041623c8104919303c403348bf8e2e0d2240ac4530a7210fa37cc2af06d51646a8a83570d3a215a1bdc0a91b0909ae1bc826b06f516260548db2899b2034a3a43f5835614e4a1341c983922054472425181b20a120e4c4cd0b2206e447689070b222434110819503724cf43f587e30f261f54a0f82510a62261405981c907ea162437c893c84a31cbc0ca823f29220942266c241047e0e1c0d48591117e1332462c0392895230e32f921d0f9522fe486839b11c913362c88241047e0e1c0d484cd121a2494472949114b51646156859091770364403c233100d164615785911252006411f88bf125a22ec48388c311ca08cc462949127ed231628e8521124a06ac3e848c3847e0e5c297819529224c9245dc47d11760064120823f193e059c2aa88e48b230abc496872b117e16443a0933311ca087c35f8535123a249436281971746162448045bd8a6a1afa135c26b0b7916463a0859112024ccc2c44591848208fc1ca839d120e327c472458987ea58ea013cadf09c9006647e8019054e22fa00cc01911fa0a944864019803208b407b88fd01e6230c0138589140a164448c40278726009a461c2a91259009e01388fc8b2314745454027804e241a00cc019125116269a6932108e2231200cc8fd054e00621c7c22b17f1093e56f84e68033162406c824100321c3411f823d11fa1c441518209071e1d04127458984820064386823f047a23f438882a304120e3c3a08581049f23b412745818a7647ea127c24100321c3411f823d11fa1c441518209071e1d0439388e5123a14c42c4890d0a624cbc3f2887f1262562c4834027848208fc1c3838904121c64127401991fa4ccc0138241047a08fc1fa80190d7e159c0ff820126da0dac18c88e5123a4f8448040198b0223f400c88c30836111c4c245818b0223f22c4c8ed11fa0aa44af88fb0b22256a2c0c2a904d9006615485810b1217a400c48c78a6a10fa00cc581003248544618ef71225230e010801900fd222e115888a81e703cc317824e8d3f0e9c34f872b10d122f623c96808b231b1c0ca872f04424cf4ab893650fc61f943ea887f06f648cc2c8905e8df304d417a86f8912f03649d648518a5232da40ac0d913091be61208a9e899b06d426646298c520a8a37bc73526511bd637b86f90de91b0e1b094d48d6f1c5c3878c5f07150aae15594188d3b1a5c0b187850fa622540c3955b0d6e187609a940e8b1f09542b982c08b1b12fc25c90ec8b0f18942fc457f97b611f44ea4083808a020a2a9cf6b2256070c7e744cd848208fc36a838e898f0e641cd8abe88b32e14553956116b5112e27593e887a71ce46e243d19ae6077a1e7c2272626237a1e2c73b26f10cae0ff927c856721449aa88a48557481c42842658746065c19541b38462033c957419b8e5a4c02014c543027606ca00dc2b30036248449a86790e52066c22585470556163c2bf8683112e0f441e989591276318430d89832612462c4508cc508b246a2011c4e12395006e49089350cf21ca40cd844b0a8e0aac2c7857f0d060f441e2801b127631844a788e306ae567c44891a923161164662401b924224d433c83c50046161c2638c571222))) (q (q (ReplayFast.packedGroup 6 0x30ea352c6a50b95240651a8b5912022dda737c3ad043139a650d8a3119a628ea733c7150e461942731d0651cc339842058407219935563878d54983b101c60e4e619d8a10147694c19868e30641a44e5f807e2b8a225c44b09d1397619b836a9cb730dcaca4e5985c21a1a72bc91706d5395651a8b7f06be2d62729c5790b0a1a0a728d5431ca2466c2058f029ca30ffc2008f2a9c9f16a4a864ca7a78a115c6534e4da04e436486f809d8bf6027422b94b72789392603381ae9c8f55142734e45839200aa721c3af0b261a9c3359352900b115c2158805090539065ab83c516dd38fe055802a870b0ebc0b986a904320e143924e3b945628c41ad8a409c730e0418a4e3782e61aa416383488d57170c3554e3398c619ac18d4e2d85fa0bfc7fe4e2b86ae26d2714c6a7068938962298e238a6a38f2710c6a70691181e30385929bfb1b1c5a846bb8e621aea61dc3ad0e4a30ec6fe4e1d8e3e084426e4e1b8c0e20ba70bc7171c2d37368678dcd1da9386686286b122bd385e30386a6987b1b5461e4e13889a114c21b853c9c23172c2c94e0f98ce4ada21ac43508c92be611492ac950f2be45138a869c1b019412e4e0b8462078211cc6970471306e5ab8c1b16dd38165ab80c116dd380e10b89b8928749b44a14e01897e30ca6ffcc3309864b526fec6cf0b252a0e54186a50b2537ee529835717592fbe5f78c3e95e31a5c1a88af092fb14844be4df98452264a4ffc9ff08e228226fbd1d70d62474a6fac4ff1c7937be6198e8f0302261a6f5c4b909863e526f4c12d256d379e79a8f43096e3cea6f2cb410899378e6f184bf098243426f1d0cb098643f26f0c4bd1f813216642852f15f52c1e2958b069bbb130c260916a9bb73b2c872840321a51a9e35386a30b25376636681af0a31180630087249baf2a0c9654dd5827e062226ac66b0d1905d626a81749b5319bc36b4c299b5230a476d83f91db130a6200840722092fa65f48351185136ae7b88dab1ec9373620390e69b9342dc76184072161371e7539053080e413a6e2c0a701e9370e85c91390d6244f26dfc405216117562ea9669225a0fec88b4dbb9b763b9c6df8ede9b7736ec88d8401225936ee6df8dba805f00bc85f4dbf87fe102c76d4dbda17a3b0c20590b69b77100c88b48e18b922382017c02f227d30762d08c1d113d27aea6f846b13d536e60ed81d5043115fe2bf8bdc9b6f59141b64ca7994e120a6dac5ab0cce4b2a6d9d0c106123eca6d5c4091cfd0b5616a85929a87350c8984da9a22e3b7c1fe91069b3f29641b54d798b3635e26cec0550b723e126cbc479177936467b48f6708ae3daa6c7c1270055363602e8462934f269c6c6898f0282262a6c6c13b027e26724d3c99513aa04e44d34d8b8b3a168c7ce4d898d9a34fa5f7c35117dd361e0d7851697ff11dc5ff4d8584fa181a6c0c6cd0a2535f601a877f0ed653fa5ffc46b17fd35de37586e923ad35d60e185a32a6935bea218d5e9adb168c2d390149acf00dc9238d5e9ac7244426c4d5f806e33fa0f5c5f503d5352eb1089da9a930dfc1424d4386123f3a682c3092279300633582da95df11b45774bd59a0a2f542368c0097ab34145ea847717a534fe300843e8a1f143c47f4d3ba1c642dc37590e69a7326ec2398b669a57587c4f44d1f8506113a68ec6cd0a3134461c282809a1b024c5674439835e10e40584d0597962f0c2388bc8836306c467cc1ad005533be28b843e99cf576c237847916f5331623c83c49987249c087495992b25452660cd832bbd305e5f1968896fb2df466089bb16de2f8c60b4cc188ee11b44e28be316f52df65b88b99138e11ac5f18b7c997b20bca79432b858e0caa656d2cb08991b7639487010dba1ad2032c06500c60862382c0330e0900be7eb8ee9223a00bc3ae87a3048500be02b8403030200bc03b4ca3aa8a12aa650c02502ad05460218150986730cc6509005097a3f72650c4b109663f9a619cc332021327e055821887db1b1c1cb83ec991708cc97a4c838b460912000c001276525ae000896a92bf00044af4c7d80024f5a285c0010a152b2e0008aca98ef00049d74131800204c2637c0012c5d04de000813698d30004a6e40a180020282633c0012d75318e00096b482a300040a84c6180023c0262fc00129d91ec600087b08cd70004335412d800204b248ec0011239315e00093829893000494542a180020a82622c001257530ee000926e986f00048ff472580021c9210cc00104312a5e09d95b68cd3010468f454b8802115c02b8d490905138e2c28669268a0d22102c63d249500062718001040a0fe46a54205840a4d5c00044e3a57e3892000c4e31a1a152c000844708822a5a503cc8b08da31a2271cd0d09c6281a5d1d4591d012c060e083a0959f4bfc01b9458953f0ac44e84a97840a396c7078cf9064e3892503d2bf140e3774712854b00022a5c67c8a9f0882383a54fc205064e396a54bca071bba152c2238000940f281c1029356951b1e8c90c94b8940f281c6fe42c58cbe0b1253bc2930509296e2be85e68e9f00c4a38454d806234422a4c9b916c2085e2398b58841b4d0415492da840b081453b82e10a96000410692bd0e9e4afc6c595c119f108362a4854d06060832109d6c510e5081610985ab040a29dca7592bf1b15084e10992bf1cc1084e2a4854d060a) (ReplayFast.packedGroup 6 0x591c0ea8945056a240437f81c900820a0c48b801914b22484151494587420ad49f284531c460a120eac9010dfe2514226855f03aa14d44b59011063540c615a836b03924b644b18f7704f21a9a7cbc3a1056a0dac48086ff03923df47c1c04507be01fc48b801900c22964708c921054609e43538e109efb139420b4f7792021bfc0e4804325b20c2c48b8f4780324db2653d357229e3ddc193916e97474d5c8184acf8dce472a494c04303b2074c00041db83b63fea1d0c3a106d923de1038349052649a49a243a19c7e072403e807b021a041c844802b0156086447b836b02e60cdc0848929015e022c17080f7074214ec2729108874304240dc80f707ee113452b841107423e647cb8ba31f050e8656783a097473df46538f46874300dc1d08ba30b4e47a247bc10d020e38fc03e807b11ed44268e48acf1f1138fe084828491ef07241b5836d1c7e4224b1a41bf80fa06fc61b88f6a11330dc889831a8587422416191089c7f0ccc8898e3f04314ce61638a67183149be103926ea66324f4142532f8bda228cabc4e4196de2dc45b384711c81329e31e8ca6a63f06bc28d53078d9a145a981ce952a5211c495e53018e3a385a590cb3316420d5c515521d93021392889c12b2439443688891130dca443297dc6a525ef2b2c3668724a5e3119c0564e01808207440eb80009bff18842e54c339bfe30cc2608e009cdf16749be8246825f57cc333812f025639bc16c4ae196665a6c593434f869e2d1a469d60f11a529be5378bc502722b82300d5bb18c517f62fe8600952b26cc598847d165d29fe5b48b8708ee2e1253acb85170e11f44df4a7394ea29cc53f846b15294bb6b328be2a5d7189c5f144a989fe12a271dc23125e934a62ce8d2896532cbc594847116610a865e68bdb08e22f72098c1312a260a825f6ce3b17da4ba61af95b497db2fb45b245ff88c611849f28201041e17fa469c13911a53cd601f8f34a55b4ab45b14e1d9c3a2a0a972d12b1f1607047fb429f91c20a7c39252d5875a4772967c5830af6162c65652cd89ca493c5698ca4a58b296c6784f35806e00ec79a51638352458a960d2c1290919ce38e87190ce6189a960c8ab1c7937d62268df508a54afe463845294b7161452d44b18962476a95eca3516760d4c5ac4c0f87262d42582c393145d2bbe5ad839b154d2b9e2ce953495cb2b9c5728aef16092b6e1cd8c0e95a32b441c98ada92f3282c95d847d12f14aee4f69363141126164c28aae96074d5c8ab4663aa5e2c0ca9789470cc54ad63138466a55f0b1c71452ad8ba62d92379c21d027614c437952ab858e0e2c954c71718314a7629a855d0eea311294cc35f14694a4623a8b749203005c9604289a3ba0a24480528ba5b2258a93cc30526ad258e37f804300fe24d44b19516a4df07fc0ef4705880e1c1254bc21d152d08162cb820496030c0c580494b8a46252a49dc735127525c6292897080b30f2402c426584420992831c72920c506fe0e481be9bab0d746ea523f88f65a52271c67109c534d639a8d34a363088c91f516b8e664b828a2c475263d0e0e3378382a0f715f42564c45849a3112836c54527bd00a610e8028993b0f2c64e42658a860992831c3572b91323e2fb8c8e94f306a453c4113874e044a0f1c52703c51efe1e587be94d70e5c535497f872e4daa494c1c912512496ad6892483b716e44bf41d583b607544b55045a0f2464482291c5013a46c2824c303060a3f1a16ac1ad05a93f7e8b5917109823f7a1ebd031209216841eb87f52492492c92a906ca09341248d991952392027483d5031a0c6453c8189145013a455a463c8c70899181e0e48606855711e41554e2d9c5a50aa923d5171e752b7656e839907362b0a921cb61165e0d6451e5169868a56b448b4e299c5208f41a04e01896a38048b4523b86be2a82918cb8916b60d7c51b4c1b9852306a917cb6117360d7c51e4a0d941a2c9a56ecbbd073a2b72916c39d15b526a639489a898730d041a382410d4d24d6ad6893497f70d7461c4a8986b60d645444be997d20d345fd44db98ce136a6dfcdbf21790b560e482d5071948760978218a43742c485b83f92165484e67f938b24a9249e0e48926a3ff2a8c1cd8b56a3bb47fc8ee520396922cd41aa8b54a4033a548d751ff873659e28eed67b154146de1668386a35f28f45c28b612b722ab28d5cb2f073a2ab216ac27d05aa0e2a303c9190c0d458e05582809bff4b546ff91631865463e55d839b176d23d647a9678a2e72444033516d8e5a337c2ac515389d60452541ca830e4945469bd8ba0a26b1894b2d512180ca098286fc5e30b2541de3738f1a9b9337243739606a0cb318c9d4505f829a053c015505382ca4d42821d427019e35ca820d3571db10ede39a83b69c371c5c70d5011858e06da802cef305863aea800c5a12ce618327f7c0371745381e0218e069a2b34548644c3da84612ac61e4c4586c6311264dc3cb19353f76328926129c53ef6130801d1b113eb65b7852f1545043e11b810e9f3b07240f281e70086069a7cac6a718313e160d785149ed314bc55340b1840e02c448b4f67895631fa1c1c383025e0b7a79dc3af122e00ac10c812f06913c0607194509c1735cc7054e95947a2d841a98b429d0330dc0a945e586be179273bcc630d05025eac48097228a0ffc8b64e738d42)) (q (ReplayFast.packedGroup 6 0x17ac9738c5f142e59648648ecf21ea438481290d50b42227c3f887f50e8e49249e290dd1c952bb657685ad0a960abc15482b10c665af490a8015100a48bc451965917da349467d847905023c4c8e49071222717dc64c4805ac062012576c54b0c9e0abc3198aed2077285cb2c4aed822a4324767874b21ea43847df85a10bd64b9c2038aed0b66317c81287f10fea435481d874724920fc49e290dda496115486e9055050602bc1f251098916449a744c5e10bc60fdc326864f18761132701c5e10bc60724366853c8a9717842f1864d0c9e0abc15482b103921064884922f1146390c2a59113086648c4701852b2389380e6928e0308e64a645bf454b88820aa4327864d0bc207242f182af1146390c2f88bed05c218cc223854b1a9a47222a5c2af17da0b84319854b1a9a3c8a2a5cd4d1f3246cc744919501f6152a889c2a90c9e19342f081c90bc60abc4518e430b162fb42f183e1089e036469f510988320fdc31988059d9e43d487090d5100a4422486c5f7121944268789089a1ea1bac85c4805888e11047ad880521b940c62d1924a97b711cc5ed4e1781ae0a0c06484451c2e24d26d2ca7d219130ee157828301b2111461d91dd1ad329f48584c3b83920eb461d87170c0e19ac1c44caf81ea30da647c1471ad236946478cae9947007c65150118c061b5a7cbd5cb16e53e0e62291209efb1cf49a14f7797d642c27a3c73f24c13cee2d7945e9a7334e45b746ab8b261aac2fe427184e246c272ed3572191390623380f1268138962d692da9c031a9c1a34d3f8d065922692c98d13920d7c4dc4cada6ea164a402c0fb1009328e00e81b700c921c600988709903166c2d090fe982f328ca244ba380965a82313d52b09b90d4618290b6869f0d3c520835114590d3e1ae834e81d3189c0744b0380ca4d0257dd23d09ae13642e4952a95af4fa412e825f02e24b42568c6152629299e3138460928b2e6c23e89c891ef131c9168bba8a0b0e641ce8ad6837f06fc1d7836a87cb114c22685051a7d06fe1f281bf28720db41f2830d05c20dac0df8087054e042447b82851ca6021c15885ed02124d1456f84e71312506c04b8711128a2f8c71148f786da0f941868b8b037e021c1538109050a114c6499485258210c471d853c87cb0db41b581bf010e0434083951b2cde0d2c47b804306164a3c9238adf0e1e1c7460b951b2cde010c04382b10bda0a9c0848e0709ce22fc9648a6707ca025a533c0870562390247bc36d06d606fcab28087054e0424a8d88f707cb0f942bd938891ef021cab282a70212231e1429485192512665d1849915a118065ab83a187262d2a14fd48505090756245894c837f06fc15881d506d60db418683a1053e180452b80451aaa545c03f46018506105c2f085e30c9e19346318cac853f0db4186836b05520ac437f815b1aaa5a0ca8b860109ca1cf4328829f2bd6299c1a44601994a2b7c33293450af21a0a1d0c1d5037e0db4186836b05621bfc0e482850082319403f8e572a2e29646788d548513389422641bf83aa0e841b5836d15f6041c084810d00f606fc186807d069601a41538b0315be18044638c8128361c3c38688f7071657c41444c818742041c086807d06d607541b6830d15f60a9c03d8b03118e104464948c783924b040578be30e3a491a300c027020e07241538c810b5e01f403d810d0e861a0c35188c70c0132060e4841714b616ac95a92c119252c0e08681070672397447b821895f738fc1d043d7a2760f5c89c48c7a9e23cea271d08b05e23f3a1ebc63d22510e860ea81c90dfe240415a836b06da0c341eb83a109c60a5414988c714ae01142d78e111cae2962463d2c5082d138e0e486ff12020ad41b6830d050a0f5e1b5804118ca0a0c72b8f46874310440ea82b527ca1bfc1d0828504f24afa1d0c36d061a0dac1428293004d07560ea836c84b30c14b0841d5874207541b593e90d5205cc652815b08220964b4185b1251624040e482a909c612b448c83d718ca0a0c2e585498b2610dc30343d79606113212cc36b27d2056c20885b1194a557c48081c9056a1d0c0b986a907ae0d2414d825925ed0f5e35483310596570c97d41d587421bfc0e4836b03aa152420984150bc2178c463804118ca245c52c859315f60f5a5d1c39b15a12bee70092c287af193c31983f705060c6c19a8f670bfa0f5a4bccafb266e32024b1ccad0509231e1d081d50a92231c9a385e30bc21054209836b07ee25e41b58963050a1a8c656497985c22c0c4a2454983aa0dac1d086ff0392231c2a4804118ca245c52c89790506110c63296831aaa07241ef89190b96181a4bcc1c9082e16c448c8d248a930dac1a589791aaa011403f80610dfe072448b8c19050a57ac328873d050217c49458b0328061044227851d0a922b3e8948acf239115262a48ba3194f44e489d935b22312e8e9b18c0e96070a1418d82c7127925e62d8836b1aaa4a2c0e48f7d0e7a194448c82cb0635231e15481d586d60b841d089010dfe07241fb834b056a07542098415064a296c463804118ca0a0c48b80191eee4db41518f670e220b8406c84590ac211145d148c7856a4f944634945994e2c0a463c9010dfe205422992c3256e14744638c7f12f22c0a0eac3a1056a0dac48086ff03923e0c0ea492189560c6a0eac3a10b6240c420b8f9706d6) (q (ReplayFast.packedGroup 6 0x2c1e6428531160d164611485909fc708d429d93bc9f570c2c455415782ae04940f24f978956330418d4f699a8621c2069c0c501a600aa789c46308c203c4b204adb93ce33ba4bac97515b60dbc1cb897494c30e645304e8993762dc423e8b6e9c2f11e423b89c69bdf1854433495781da255a6f5d2db0835379e34b8c129b930ab41b64b138c2a184c5894a03860a280a434c3a90c2a1a5c39888689b8f274423e8bc898af315cafb4d89854a0db26a1c1d903a60862650c01519411aee39895090d75093e127836a99e316e4196466f8cde5002677c9170691330663392b885870f641614c47ab9e133a5f7cb3915463e5c51944b1988e12c425e8bee896312c48b842a385460ad2625cf6917092a0e2908c4a948f1c3c5414a45948a0e4c5234c0f981e2d82656cd832bbe0e241c3866d2a95327e5a18a3d17322d840b183ce804f009c1b54383a9260e0a647cb85078a2d6a63ec41b09d52a0e38b871d15050e0e12f8e0d070631120fac3a903e9315e18295f898471c5c38e871f1505302e1b081be97e74c2c0df4bef896645825f4ccc128911a9631586a484b309646a14bad9666292c1af8bb89757323c3064adda3c2459480184b71fc5280ea8f8bf32296100c8bb451b8d9a146a4d1ca912afa2cca4b1cde71bd6598c7bc44c78a622ab21aac97126110d369ff8a030b250c061a68b33177a0d545d642e98e661aca173c2e706020ba47d542e79fb20b9c847427d98ae09f4263434d97de0d341ad8c0a9273015caf748d396ae2dcc59c8aa304722da2355cadd08f2268a282cbe90a0917f60538c9e8a0b2ccc5d58355176d131e62b8cac8437049c6344137826e086c77b4137898e04dc1579658826f131c10d8137055e398c9d2863323fe17f2263c41b04370abc26388a3026e1cf432688d32a8a139c2f181c90bc20aa4721858b0436258a263c4c71b4e0abc09b8cf118464e9449c8c4f0d5614148604c23826e131c6d38cf105c24e9415786ab127337246e646aba3fe4092263c21b0c9a17842f182a9026e1cf422682850512521496590eb08cd086e46982af0436228caa284e70bc617845f681370e7a072432682a91c86162c9d280d71a7d086e469821b09ce5514141864d01660abc09b873d056218cc9d280d7098e592404486ab184647cc6c1926d22411aae5938dcd1b8e17dc6a644c79b4e33c210dc5e1026e1cf4154864d056207242f186ab1c860ebc46984e1055e4e9406480d7229e385c8b78089122e419422485670d1e0d0421b821b127212ac6f784c698470474789906518fa308a355c13711a613842f185e10c9a02cc39e81c9274a03248a78089023a3a2422485672d821aac0fe8d890b16319c6774e89888a3a228c7c4d10a15365e6cb89cea2df032406b8934a0230e645b04f25aaa2440c37490fa99bf1cb466f819a9d2f26e41c989b69ce70e048084e4982e22322709c06f1461380e1fc8f049bc717dc8854de19d2e130c79246b7938a26e435b89b69baf26e406089c497eb26e45fa89c493475814b0c89a29a7314148c74d2b840e0824724454b93720e6c4cd42139bc63ed46f08fc6826f04dc15782131146551427488d28427152c09b863309d6084a2a5c13709d6152a612cd2b1849339e6738d38974b49d4582835f1749323e92887ee826f04dc20d40b1841e02c261dd54509c90c1e17783071f5117f685e90b11cbe407209bc13701b217842f1864d0c9e0aa446984e5089a0a140e494851ce64b2a09bc2af11a61394aa288a322de02242f185e10c9e19341fb8633026e114c2268e031bae323c709413791a6178c2f0864f0c9a0fdc0e480b30192035c08e891120ca04dc2c980b3023a0abc22c8c3b130e112426885fca2df0abc46984e52a8a228c2f185e10c9e19348a7828508a611347018dd7a90e375a8a7c2e1055e178c327864d07ee035cb24902525aa39da49cca2b148224e451850eb8412315a4c5c22d0446262a448c8910d65384e2f181c91c06384c54150818c0a02bc6c48a82a0774d5c8625025a6ae42c2789d0811b2a31f2166d66107120b341c6802b1a2b081c104806691a734542a582af11a625ba68ac54b21e63b3c87a90c921aa00ccb04948a92df2f04b2c48d38a96107a109d0f31d9e43d481290c90b72582420482130bb120be06980c5126920165828a308ac30aa4130454b8a961cf432692292592080c40280890ac2012c86e96488e97413485a901d216e02748594561855e152c3a588a30e7a4b244028089245207fc2b0864d039218cc41785e31e2520beac6896f1c2e0d1c22685c325960a123a5c54b0e7a1934914820321ba158429a874b11a643ac402854b0e7a4b2404482e11a29136e9688593105e136a402c54b0e7a48a40ff92c90ac20abc158903b088e20145f688a32b1a33c418b82c71a4a47747b7912901f63b8a885c5a324ba092a402d03b0c66201281dc2af2216106481d510b8a961cf43269229040643749648561055e0ac429a910b0e96234c890c987098d234e63384a68e971d2c2a5873d245207fc96884190bd5131e51b8b8916b62a9c5958b830e6a19ec26388d2a217152c39e864d2452080c18e90dd98c633c2590d13d221612dc899427d84fa164a576c31529460c721a7c34f1641189e9f486268a97152c32782af0c662bb45d18f139e2640ec3a54f13822a) (ReplayFast.packedGroup 6 0x13c84c90a701f610045f84bb1a15e0a1c149904b1762429a905c76b10f1477e5599356a35b19348a7415b825e056a8c9c63d214d367607d8d9ca283295c84945d7acea1c4c3d185710bad1da6048920b0ed251141cb80be9c0b38141ce839b1649381654d839915410e861d08e04a1ef0194b5c403d807a00e47a14fc7ad8e3372183c3072bc63f1a832cca125a520be41791fd068d2fee99192a4951328dc8328a8917f54196599835f1775253e0e4894f24dd3c768628d2f2185366ea4284509b33255c2314751991a13922e5c4670b9638f43a892ca85470a0c1514d6fa98224a235ac7350d69341e02a8d329a030abc1b64cb5810e04da609c5ad0bd1134e2698218918b4e2c4624bf7806e51aca314a71a56e12c2214c8c7085124b623d883a908b065c98745ef83ba396a279c2b1010d0dde538838e8347089c34a835f1825047e1af87310d2a185406f8225075205942a295ed0bde1f9c3f587e30f0a20f40fd88610316504c04c84f3023e0ddc035806d034510a6270842920ca119a41dc22500de1cd41af96b3265107ce34a86c50916504c41d883d108a218c0f99304918f1c4438e84e12a9920fe41f87372ad120fe5cc873117351c861148d01030d051e1f2844d24fe1c92097c2b1028e04ba136c2ad246105462fb8272825f0ab40978a57037e054415892f917da35ba0a8c1bf025e0c746838312825f0ab4158812f028f10542f6412f837e04bc52b82b102a2051c1fb932e82a304241539347037e295c64b88c6828f06fc09782e114ae228c72e412f825e010c52b810d020e04240e48ca102a20eac1d7943b028e290c5fb8d9b1b320fe49ab412f94ae04340838109039232840a883b10e3e04ba0a8cc3702a224740e98452825f30246509347008609b452b810d020e04246498935025e0d3e960828484db041c158846729e24504604872127ca4d1c08384670e3a01f449a810d00f624b420a85c10e461734158826d005630dc18c834f107d302615681be97ff32d499e4bfda8b63c725fbc2e125a122261588a73184e0d4c5fb8bff11112fde1588a7306a630245fe8bf69adf43dc8648c0d1f7d327e6b7967498973a5464f44c7898e312a823c6792b56559a699c0311a650bd617a95009ce7017407a45bf8b7e57848c943398672097a2c8c7330b2131ae03288e098a72d8c9b18b98988713ac79048ff98a6310a0f2c23103ca05340a788fe87a308c41e8446b88d631aa6cec63d1b3937a62018f7a89a7134c6f4466b8cd639cc3924d119c7a0e1a2dfc5b70b7e411a493c5b904a923fe4938d4291ef3b3447b40ab815623fc3018d109f2746b47c9832723bd26164c28aa2a153082c10490a89303260492752938b524a4a993c40f2d45323ea678c8ea15304b4854530da3123c64b2991d2a3b316bc3c15141856217b289bd0cb0b1a3f02854cde92b76383a83cc5af29d5323661184de918741e489b90a923ca47642fb88c297fb11b45fe4a718ba629c2534c6352a9d08be1178c8c93df08bc534822513dd262e4c5956b147944869a3841894d308bc6468a688fff07dc07f41f5844a07d23bdc7ff0ef5250e9f489429bf31c0497d4995844e08ac4ca4c8d845a37e2600d12118012f6e5e68bdb13a9085e9b18216813f027c07a43c7878e0f248a04a1f991a287a8b0c4b5218d387638b91689423308c8b08e1c898f284426342d5804a0b5414052fb8e521bb2808d011165d33e61c389e719f14bde1b58136a5e71c942e586cc853b0a746e25133a27a44cc25d8fd0985b06fc20d4afd985a2bf257acaf50639335e2ce8cd70bb532be4278caf02a54b960259648a2e7461478a83db23992be61ae8af8a2df4c9c6d9449f824a127a078c0f108c538ee031916e9b1f033471d42418482363a248c3cd092109ae380826a8d3b0d5c34e506d802645ca7dec21f2691386e38e8e1a941708f47de49ff874e41b2461c2eb11851f4650587d113fd4b56317914ea5a336cc91091f2a55336cc97991f2a5330364aca528ba4a2071c0e28f308fa311f43e8525d834e07922a9c55325c949467d990bb03863d4a923c23503c948b68fc90d0a3d714ec0f351e187324302026c0d7009946565cd8b4306ae28f2824c5850d464d4a6d9d195209236ca8ddc3052201308e3878c22985b00e49d1435186a20bfc61651b394522c7c1af8b0e86a30d4461651b184ea48e28cac2fd05ee0bfc7ec4e199c32456a766ced71d8a12dc76642e785ce564a682d1f313ce23d46e18b3292832504682498baad6262a7b6cee101f63db27d7c46108c61c447d74be997d20c6a315c62b08c134166828fd09b8f06fc20e4bcb93ba371c5e5408380c2020a355c6ab1a713c4e2348f12990b00ec01b8f388aa732142a95177938a270c8f589b6a2e3401c8f384bb23b145be14e825c941314ac264497d92fa28228b2d1c5239612cc8dd51618cda135a8a7c95708cd2f9634b81632a8d27768a789dd08f22f928a7c47b08ee276a890c3ad05ad43ae0d7851a886b00ac4ab8434814b255c0528462a0cb08049144a03940658e260fcc1f1895409616392a907110ae64da82b9136d055e0ab81e6a0070e0410d4d2b8a6a34ac28b4faf8402159a2ffd4850bfd32160e281c71e71138e271830305d63eba381c70326192b16561899d08fa2b12508c52b1895282650485251421)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a4a854c87855e06fa1edc057006234cc1238bf107b62a3411287a10e6252847364c818b3a18f490b871297ff0a0c7d34beb94ae3f9c7fe8bd39fd62a6e1fc8a7c952718f480a4a8f80ae3584a204a619d0637a47c64a4594c22912502cd4b08de11e45e9494392223232492d0e71c9a416248ec16f0681219e433922d21f9219e43390ed096e432a433d1f90966431a3ebd23b15611d5e09491ee8ddf487c733811506c609341d783ab02b6489497b43e984a20a0c1f445cb85064dfc152828087d3172c1f484528b970fa40e481d303b2172c6b780032ce2546c48e8285290e324a2e5c2b10dfe24a41d883ad050a2b1c14043e98086295c8ec800300fe017c02e83e91a86399ca6043e980864764001807f00be4b644b4834100ba1bfc6a78a570b96499c67a81c9089e5a0c6aa94f32726228ca738e3d07d1172e02191d9000601fc02e805f12024b642d78a572982113c37782b5050a0a5c2e5870f1ced1bbe0e494d50466201c38886830432453c2c580ac8d933c9486090bb0dca42fa15ec6c9057a4f2a365c9430955190e92a8093289915de141838c8adb459c8bc84bb1fc910e62b68beb1d8a52b480f41b18a7a138464340039812000a0d3c2eb26ad01ee1fb8a7c8007069c001841121ea000c208807b034e042409783f71eb603dc0d8843921ae408431e85970b7251f4b3a4439a9f243ca0d8d02321ca434c2cb805b036200dca9b8cf12cea024cb3e8d5a800701ec0d38109025e0fdc0018f5f1eb23d847a28f5507eb18f472f4003834e01ec1fb8439025e0fd40018c810ead10e603d83f7025e069c1fa8003219e3c7486643f581ee0fd486790cd203e10e42cb85b9006e02eca46876688734314867863d21990fd664093c8836300dca2c967480fb36cc599407b9c7e04341539345286a50dc083807b00fa49a410c833d0362043408482a7286a08f403e8107286e01ec9a292690432245c057844d021a0a9ca1a823d00fa041ca1b807b268a49a410c8917067a0ab409784110d0a419468243e9a17243d482a8f5b152642121bcc3792b0a2a6a1bcc1392b89069e15681a683630a4c9a28e530629069e03e807b020e04340d881c917da0ac48ce88a328ee0d2c1fa8a3107d228e4354924f02e6249415b82191162063c0d38a3b14361b2c1c88a8f0fae0de21f4c2a707ea290434a8545056246743988a3100fa01ec1f48bed11460d2c9a285c9140a24921fac07d00f6041c08683e9036209340e48bed05624674451947706960fd45b28731054e30048d993450af2172495a892516b210e45ae86950d8e3c0221cd57b13010fd6113835f0562467439c807d00f6041c08683e9036209340e48bed11460d2c1538c0123664d142bc92b516fe368494387e307260eea0d8c1b116aa2d241af8a2e836307245f688a328ee06c410c95fd122d0fa64518bed00fa0d2c0b5807b039200acafe83e916aa0a9c5b282b1233a1cac520822707260eec3f187d50696228caa28b910a8a46cc30a934b0d1e0d0c15b8bff24e22ac41fa8b9687d301f41a588a317da05ac03d81c900565514158919d02120434083873119a228c45ae85450d2a0a9cafe91b316920ea430a86c72696219c44088a11082504c26783e90dde190c8ee86b11f3a147497d43e98c2a0ea42a2870b0f86243c451831f0c161824a788b591e02374c1f48c8904ce1ebc21c8577091e2d7a377c6c70e624d2c44088a10c861ac43774cd185624674398807d0696228c5f6816b00f60724015954506be28e42a28695140b2fb4158919d1146042408682a72bfa46cc4028a2f0c2a4d2c3f18a8f140a286c917853b1f393006165904886731c5c3878c450671291e387833518011a0632b8680885b02cc66440bfa5fe1ea43b587a10ffa00dc2fa8093085a02fc276940a8ebb291c26b46418b5e348a058c0b126020d1a22dccd129723374a20845b2935153620580550b3a52642dc96770a9a1d3c3d087a30f5a48649fa85d92ab61a5c320950482b31d7485690a702b20ffc84c4159a15e3b0401b8f51007e424c0ac901b0eba42b42dc859d214e18f42ec886b0e8e42649e28443213d3b060ac901b0eba42b42dc859d214e42bc31e94808ebb42640ac901b1f623b0402a8031214e10048259093210e01d43ad875d0e8e1e8c9e2909f088642bcb3a8f50a10f412c8498fb11d82429c07d8f51088e42ac85786eb211d412e7d88ec1214e100453e4fb1a28229f485383f9213101c61e5803b0126357c3b287670ed61d143ae87a900e12ec603094be82b305647d890ad055217b48258fb1215a056415490af17623b042d183f7113e3894849504b82b242bc5d88ec1211e00c4149904b0bee168c14387f10ff61edc3d5826f072a092a7d8cbb11d820564149904b050e0aa415294a50f4242bc3db85f704de423c8c9839316c52ec68578159054e0184149904b050e2ec4843807f0082010c7a88fb105fa4a6a0acc159215a477c8c990aea3bf056485691df1d822a3484c51df82b242b42ce8c651ea24264a3187a3243252e41ff90a6976301845f983f7037e0ab496b807f156601149ab9092951b1674a528403151906362ce8a8d031905660ac8bb11ea24d0400f9299063505665d88f51268249fc71285ed21260fdc8ef80d902b149fe157836d17da421a5d8d3471d8242bc2d18bb12682) (ReplayFast.packedGroup 6 0x155494181ce86c712fc1b145fd80e217f41404661844a4d7a318ce891526271423d8b9889ab59045f140f580e2525c07a8c7688bf4ab45ab437f843a47d210dc0710616049c523854d09aa0ccc141866104361a3452d832524720e041bf87250432569431885ad08be1132346c0710c9a400c3d846618616372432783c114b646c415a44d5861613541e083648a9b0efc1b6421b80e209d414b821a89ab1a3426a864d14b50b4600b82d122d10ec6175925884fb193c32681c9235a3104233804104120a1413e893c875f188c9f28e40853f08547e4829f1faa16b41d78d23053e3f5410a8fc9081e3f421d7c29f1faa08547e48f33075e295c74643af9fae59d43d4876b1fae3f3c43c80090b4603ec5f884011f950a7e7e7829f1d1a52947eb87a3243252f47e543ad97d64decb3a429f842a3f247eb8fcf075a11042238fcd1e66495c43a87fd053e10aa1d6c2151f920eb42088fd0875b3f5c7e983ad0dca21ba1d6c21528723f2210ac2151f9d0b560e4859305021b3c16a43ab99ba514a1b1c4bd10dd0a7e22b8fca842b2a6c7e5421187362872105c06f0f0e1ddc3ff93f2840730842378c2a83d7089498993f2823b0ea46f7411583920a0c06b8cf8819b28dc50d8141145501c638a8723023a01c40f580cd088e52d2066c0cd023a50e4a2e871f008a080c10883ad075e0eac08a84e709be2ff450f420383d614ec066915283d703348a987150f9901c6105854d250a1534105811d03d61bbc14f80711952332c2208cb904060c9a038c29f023a1104038820b19ca085439181eb08ca01c41058ce9019a1004330407180e2168c1b18055053e153410586ef23da07ac08e80fb2cea2fc46b28441080237ca038c20b1a060d8c02a829f0dde07ac08e80fb088235040388e14853f0ec41d6820b053e113a0f5c3b1075638c415a86330dde153465d820b19da59d43d292490062168c0f5811d0882495470441eb99da59d43d4876b1c4e07ac70483ad07625214a398d708ddf03345d1811c8a9b295c08e420b823a16b40668d22840732ac1818cb0819b0474066840f02290336a2e8e4d1cbe033417086ef023a0d8c1d6820304160eac18e83130cea51848ee82b71a2e3704658854d1b61033672f8e67075e0eaca1d94c1148603347028d949cbf1c8c08e87151cbe045420794b49cbf04742098e4d9cce000ca604a1f948623d46ca48899112583c50f48c58b422314925490b8b36242a71fcbf70372592208ec11d075a0ec414294850899385e1fb8ba49aa717dc5d5411d81661bbc08e4b039aa62c0a708c23d1232189482491349bd30184947800325ad37761d386971cc936861588a3e9adf05f40bb92769adb3b942208edc9ac3110488f4ae388122b8a6a5cd4b1edd356e71e844e9a973e6c3738f989a6745c426084b523b534a67b981c1220d342e1108ba89a0b3f7c6ee84bf23cd31d6001807e80e703ec01687630eda01cc00488788cb31edc3e4865909f90cde19b8e0c98d74d0420d4c5b84ce360a5e4c615052118b600e8bc889ab18b426a43cd879a529a0f5c5a303d52f0e2d09254908b166ca8545278a4e211253dc71f18d51a8e3519600804300845e1419b8a56066a523c71d148d27be0318a7a835b06b48db422f93de1544117429d80c60a725d2c12f010d0f1e1e583c689232e941e243eb87d61242166c1c9059908fe11f908098b3072470840a58082029256dc1c915b52f568c78e0e975716845d5427d839209f25e4c02120d92f0e009914e953f072492e4a738d8a148427a48bb8a7222ea27cca7d1ea907b627c81ed2825281e429928710be0ea43cb829102ba4e3a4c9cbc917862f542398a9e833708a40cd48ff80964822444c21d043e08844c943ff87fe435c2008ed287ff0ffc2058ec68f033db489346fba51649447ae81c11f8111aeae38a2a87cf000c5f982ad05620f9cb27846b1112000cb37951b025e0ac407b8b7d2af21c7402284eb29e511ae0018bf307ce551400182b101ee0a9cb328b7c87cf0f9c00182ad056229cc613835f18b50f9e00182b108d629cc03482ad184e089c99f87850fce49cc03482b1000629cc23582ad184e089c99f87850fce343c03482b1000629cc23582ad184e23fc113933f0f0a1f9c3c0883902ca31d437d83e691ff000c15882ad184e01a4539822708d64cfc3c287e71a1e49cc62c446b91fe281c23b846a81030114208808099e328e451b8a3b143607545184cd1806200ec7494c8d8c7a3262602c59d0b52456a4d0c9a115aa11e44ba4bd388f250f46384a939c2e3a224f1c431180921be7fe886f17a63f9a437c9e310de103c805486f93c621bc2f649e399a22a4c74f8045202640547fe863d191a02147f88ffd10de36344f18fea991b32342218f4299a32a4c74f8411201532368098ffd202a53e47f541eb812659d40f5852917ed2a4e549901497ff100c1ed4a93a0262a4c7a194a50f4648647fe8beb88163202549cbeb20262a4c7fe4beb850640548898fa690df21bc74f82b117d63d0c0168d6d048e1ea43b58ffd1a1603ec0dc82af0a963f625f5cbff202a17dc4378e9f10e718cc64c486f97d6404c66880611f423fac6468633202a21bc1ff8ffc90df1674384887310de1eac924946324aa3d0c2218ff099a30ac47f58c8d008a01fa646cfe7007e2fac809859d0c66)) (q (ReplayFast.packedGroup 6 0x129246dcb2526c62cba46cc13b0282292246bc13b027e2aea408c89d102251d246acb7516b22dfc51a85e516ed22b602e805f17a90de6593839916ad03361bc80cc90c71ccc5e9486199323e62426d1c90e263e22415ce850e263c8a21ac1c90869204e4d7894d1429203e2c58a108803457c8a584011df1143e8978f6b017e447a282ca9b143e21d468e84d10a1d0c062828baf08f20c02404d05119311fe650289928fef0b943708c828fe33114130479ba40e156a08ec1c91231046608c9236815302a408e47998152281a3cbc0a91bb91e260548d6e83e702a40f941f5815207d23a9c0a914d11c2e05492768b5702a49ea45898152488a2a3c0a914d915160548e6a822702a40894543815223522a0c0a92b5114ce054934a8a0702a49c844b58152218a24bc0a90f3107ee05481fa892b02a43c4442b81521e5a204c0a90e150fee05488ac87df02a443043dd848245a21bdd2152d3e113a1b1d0e321f618f487c41c79fbe34141b1900681d716ac3d885928153235c05480ea830b00c412340a9815223cc0e388f1030a0fec0ad88ec830b071c47881850e8e1fc41bd41c7815223cc01983fd038d061605488f307ba32a4637818486f702a44a888f2838f0fbc3a387f12542237a054c1c707ba16bc69180a8838f02a41fb837b082623b40e38dca86f702a4478842b038f110c40088df092a23720c2c8e529de23b2054c4b507ba125c054818506f6049c333830f275223b453e8409277223c20c2c8e311be071c1ee85030222048446d8ab70309140e47188df038e0f7424b80a90b1212d42d083b10f42061441585031592236a281c5430a8a5b420e3c58911d6238c0e384b511ae202425a88e30a8e15142d4895115fa1fc40048cce892f237c24b88ed11ae238c25a803907f6140a24bc3dd092e236c2d5945e892f12d425c84970ea61fda25ac8f30ff20fdc471880f07ba476422080a911d6070c1ee85af0a8615043cd8533096a204a3cdc3dd0b5e2134415879b1027517c46d480f91be238c0c2c18511b91e6e25a8496830b1e6c0c288128ff3238c46b88f3101e23b43fc8dca901f295c478842b0ff32004406879b11be237422088eb0dd6162224ac80d1be110ae2a385452da50f7621588d911c612541ee87f911b6203c47984c32c7a02a2407c42b11c6111c24a47f9896e1fe21eec4950856238c1ee87f9888e23ca1eec49511b2237c2cf842b11c600fc1ee87f10ffa37c422288dc8fef1fdc3ce449591d6237c37288d88857236446f842b0dca23aa215c8d911be125446d842b11e61fe446e8ad306f60bcc46b935710130fdc65147f98b3e151c65588088857110446e85470856204c3d5876d092a236c01b888725fe519447f80a8892b1fe4479849511ba1b9422088ea892b151c215880f0ea632ac24a47f980721fe247fc2e1037223fa655c42b10261eac6bd4ca98a8e15146ae4c7792524b0a281cc772541134e28184d28f9b1f345f592c709a214043674ca387f60ff44768ba511e120263cd880929ed31de92d8dca98df0fec6e543ef8a8e151402b83fd07dd163e19082e50b1d1ef630a80df0c12182c2a093f712924a8c0168853250e1f549528bc90f7a512c02a934b0eca06641354c6994fa3b1247acaed11e9077e141916303bd129635894950949319e115968e95ef0f0c15a4a85881e0ebc20a813692e72a144b98af698c70a9c58a4c61805612846c34c5f84ae019a596cb3314562c940d18b2c896734cc8b8886f09663ffa55cd67700622ae2624c139053d30de5b283c5173500061038000866f545c1b4407180e20cda617c0711d0117be03885ee828f01c40a3475d80e21d72615c07121ed079603881e4984b01c472d466b80e219aa610c071195d2ff603892f297d701c46604bd580e23da25b5c0711f2d2b2e0388d42953701c45ea44db80e2136a549c07121b929fe0388db8847f01c411f4a4780e23e0a50fc0711c1d24a6038892893d701c4651496b80e239da4afc0711c65244e0388e0c80cb01c4032400180e20002458c07112d521e6038895e8a1701c4285487580e22b2a403c07118dd1ffe0388c68814301c405047cd80e2319a3d8c07118c51e2e0388c608e4b01c462f472380e21ec2096c07102591c7e03888b08e2b01c462446ef80e230da367c0710e490866038821885370a6cb32468d88fa49d21ffc3ff1bb5134e03884d2897f26e45ab846f16b10e861d089eb18490e86612847929bd073e29e8445263d033e5b78b71019e0e844dd8631045a073c5a584bf0d1a1e2a0e7c6cf16de0e844dd822d0c62033c39681cf01661bbcab38b688ddf2dcc5b7885510fe214c943885b0d8e26ec116863116e215043778715254e45b41ca8635164e4d2c34a869716d62ce44d5824d054a229458847158a3a14844038b6c8ddf1b1c5b886ad023a0a9458846cf874218c44dd80cf16e62dc45b7872d0a8226147d6855510a6215443f868d16960e943638397285a1bc43568a688d1b2454152816716210e8615680cf96e62dbc5ab868d2cb255844c283a103520f1403882311226593c9b180cf29ae1474b38951b12bd0e865ab8b4b074230bc53f468d96ae2dbc3188b7312b228ca25fc52b16d1073e5b98b6f039e2d5c1c995111465073e5b781cf130a2dc41528b1111762db429093f7055a26ea0e7c52f0446) (ReplayFast.packedGroup 6 0x354c76a46cba68259043284689845616fa339c4e90b3515ae2b5879e8baf36f40028dbe8b7f1cbc4058cb68aff16142be82611c41126e39488930de10f5eb2d846686cb0c6c1b6433798122092190c4611b32049c33941e98b46175a0d9c5b71cdd00160d98004837b2bd434341b3836610440de81e885cb011437e41e983d206cc2088a572232000c02282e5003e06fc15791290392198c6cc84432c650b9689c859d05c2000c1fb92d7053e00ec12487a324320f5ca5c41e98366104402281bd03d24884365912920f2000c89989410afe2f6ca0186fc83d306cc001946d008a06cc00182e50b5e07a419b807e85cb0a7c0d98411007644f4846811706d20c7c24d41bda52e06fa03ec2af06c900160d9841100060fdc52b804500fe018403e82e1000a370c0de400587ee44641eb9139000a06344b4829e80fb295c0d98003008a01fc030841128da01f42d786890cce001203ecdc300f906f62df8cd7227100162cd91292056446489c913b211a06f4a5e8d2f05ca0c842ba886b000a2e9a235c43314cd06f66539128836706cc14f9439037a2fcc1bdcdb3063a11aa0dec087008a50e40d99671021207240f391eb088236641f382590a1d06ce70380d9008a021400e805f00ba2b2c0439427036606ac1bd81bd05091df645686fc8e770924aab8ab90e0b0d5c3704497892e1f0c14746fd98ea02121f6c99d139a55fc1f646fb854a4e22342c08900a219c64308a6e8cdf13ac2cd45ff8112299402845ab8d0e55fc43742fb8e1e1c5c38e94010ffd0be617d82f910dd166e84490f10b56111c2cd45ab8b3643d485c85ff0b55166e2cd8f5b006e43cc87a90d51a5e43822ffd24d2191166e2cd8ecf0bfe295c86445ff87aa438486a83f91b4916ae72e82e105d60c0c375908500a25704878459b80d214dc03496031b4916360168597081636722b5c6910d8219dc39483ef29f514de870853721ea42e422386eb21e114de7ad90f51d9e580c42640c38186589228ad1370b1a4582289c5ad0a6d100620093fa820b1cec08244278076498c03b4143806a1df40a180b51ab11016093830b14310fd608488b086cf110c28942db97ba2efc52a85e517c10b5e16b866f05b50a8e62b8d4506a1081678884571e09031eb3a937b1901028e06896a3081e16b422380a3040a1594b6d85631c4a569410082a2814716b422181c92d46103c02493e9018e0d9c0518e1b09ae213c5f44367839201242d6828306cd031e0638cbd1ac6162c9ff95df258e0c6a102c0d90b5a111c22181c92d46104c02482df080a081216fd5f51241081614184472d46103c60f82050636364c8f291e70b3e230a102c283009259242d684470886072410296a30826103cb1582df07ea1f448e243f587ee17841578db707e9101620285151f0a171468a44059bb23604438892085bf0c6c25981332bbe19c425586fd27d20b7a1fad045183e347468a8dd886cf386ca7942058b5a110c3158c410bcd06f69f285fe834f44bc0c2c6e5225502e62d18bf680f31f1c1fd405180a23eea029d4b719b901460288fb500f2014c79893271f7d01e67e280531e6201447da80790b5e21bc22386e51f8101e60288fb51f86014c7988443088e109c691405380a63f0c7e294f91f6d014e0298e8b00a2295c7da40539f8a014c7dc80511f6a03ec05988e30f521dac05e84410df5014e7e280fb005a48d422b8fb680a33f142d080511d16101c44f87fb0f560612028c05300a218f470b8fc280a74d5c17086871b6501460298fa300a20a0c7984053807e3f142fb80531755014603c8e8b00a23e8c04885a90e09014603c8e8b01f6101c0288fc31c9e25447cf87fb1f6617143b681a724f2357c7d4886f1b6a3ee203cc0511f862e9420a8fbe80a70fe47db405180720f54202890b0fea49240288fc5040a0fd47d18fb30dce2eac92b886f0be23ee40578293286a4d141408cfb0d0901466898e8b080a166c07d836712161fcc90c87fb0ec615acb648079001201440298721045202e40de85aa87eb3ed41fa8f9e884f3f047e28fb908923edc31e83f708ae109c4008cdb1d1610447df44278bea208c406847f0a42109a1fac40507e9238e2d18184899b336c22b84cd1001237e2fd8c8c91b30b843438a91011221ba46bc67f10dd218646b88d91441100620084071c05213607d85a328c62fc43d48009241520be1ae8c34905711cc95e4775a39e1b9c8e8427d8696193ca6a88a311c6551413e815b026e103c273427d8c9e0d2c46f94d52592238c47588a302d6551418f82b105c21dd45d28a570bc209f4415903d22ae460c6448b230ea920ae91788e51a491dd6326834b0552238c475864f11be535445182b103921dd42f08e431a4a03642f88633105502c622080b0905720ac42680fb10c11dd61a594d51146325c2f585c30e4a20bc29c877491d70ac42f185ad1969238e327834b29aa1714154934711c623acb2c85eb0b5a285a475c64f0696237ca6a88e3259248bc15488a327d21714130816f075e27bc1588d250c9a178c4758acb17d625ac918916511cb11cc46a48e38c9e0d2c46f94d511461714154826102de007c4f7864d11c6178c47288eb92d60d2c18e48e583922b2c28293bf2ca9238e2e28261003a5af498e8c510502094246fc2af17d923760b29562833f067c0fd44a58b72))) (q (q (ReplayFast.packedGroup 6 0xe164d78b4513262e64014883f0cf208dc6d081c90cb62d4cad881a9058e1c3438c86d5070e2e5449d8b8f126e0e1232dc9af168a264c5cc8029107e19e46d083b3233a08dc11381c90d8e0e4c32d89a90d2a14945c78b9502e6256c0d5871f0f1526be01486791b420ecc8ce82271bcd20fe01483b3107d264e4c983b32339264e295936292d7065c38a494d832a1c524a4c0df163925161138c4717512506b3a94a523a524ce943842d051d095e009801d04ae24d2456c8ad27e124661fb8ef7010e025e77b8c091dee0424156957911463bdc48c809707ee546c14d8be3054e4d14498c583257d025e04b83f71c8d24661fb84eb012d0b4e2c582d30501242e2d1964291ff288c56c8af30bca2baa47ccaed05b123de0938a1891e70d5c5f2437f86ae0dfa17ccdfb16650b9e17c82e691e30d7401448ed907628f2472c5e51541238e1e081be91874cf4a9c933691670ac415688b30a3a467462948b388e222ca293cb5b14622d7c2938b5c91670ab429e88b3154a2dd45ac839b18f122ce21895f08e0322949e1828e8a4f149c38088dc91630f7c6ff859291270bc475c47c38f863324952487b91460dac2cd483f856236845b195d1155d1de660a8778834f069c898478b8f16417a415c70f0acd10de0e485e10d9a1e742a484371a3d1f6ea0492e30aad1ef68eb91a901723e423bccbbf07262ed23b9d01d217a3b0c85f858d216d133685b8ec3216a413485e84cd2165103603786610ef21032056c0ad1a2104c653d81308da71b4c6c244358c4610d2000c1ff00010c1e23e8c72806700cc5714071840e01c217cc2f9060d0b4601282d08043007c010475386221a1a3a5d21b0e9515260e485488c7721c461045d586564092248c32b25550dde1e48a8e856714e44f141f38a4a07ca155c1fd215107ae31d8752826304c452341e588f60dda0d2c1e52a05062617092a881e703cc96a411b93be20ac74a407f8006010c03f88ad277e4b0a082cbed11460b1c1a040d588623c4a014c11b173603543a08a41020a2ccc1e18361055a0a941a58b4713922c7c1d3816301be2e249998ab10d7e00a429a8b96820b29045c4813f11b2046c5cd896101ab046c5cd810501aa0624b4b853b1fc603645c484e117ce33849d68b911b2644245cb410582362e6c0c481051fc62f9a082c11b1736062429d81eb173a17b45b980d5225a04144e49043000a175206ac1eb173a046c5cd80d516e611ec23689c916fe0624b61959c81ab2d9406a8b3317da0db43438a9123c103560c481eb173a046c5cd8931046a4ccc29d871101aa06948a78b7f08ea2724001904283d7046c0f58b9a8237046c2a88b0715620acc5aa849105562e743b982ad13911dce0ca8397264a11f40598cc90fb5124608d81888567046c0c482b3163e046c2a88b0712660ab44e487d1055e2e72159c11b054a0622110c17318bd046e0dc89330e5a08841558b9d05660ab415289c9163e08b41d480df0c2a22ec5cb8521283a4fdc4a48c6d10a6059c01687bd250e210c5aa92a51792068435e80910ed2015424a811b0e990ace1108b6505662ccc1cc93210a562e22159c2ab05660ad44e48b65173a08845c4852b269a22d45f3880d11450ace5b282210aa224c41188c3706962fb445184911b1e06a464b95fd00ca417a110c551056625141108b9c85670ac45ce847708e22dcc5bf800329ad0aae2a88221855e2d945c4852b04420aac0f5d3a503d50aae5c48c79173508861d98b9b07320e6c5f38b33156208840a793630696228c16395fd1c3a56c2110c3b326c60d2c67d88a283d72e245588a41027607ac0ca819716aa2e5c29a86bf16ca2364adc8b33036a228a0f5cb89156229040f58b970a6a1afc38a8b6483d72ac452081eb055e2d920c4cb6515624cf43f5879314822d94558839b04421cbc5c4813b0a6223646719533197e062459941eb832e1c545c4418991462d540da8b96820b174c0828189255a218439c80f7010e11ec03793b1168e07ac1a592e90556325c406824d163e185415942ab97ce3b7a0f5c47b00de33340fb81ea820b11ec2e98105107e2e6ca0a8859240a21ec4304105820a20fc2e98b9b282a217c3f68861044a01bc9568cc5265a0aac97488a3236620345f34105907e174c5cd941510be1fb442c920510ae1e1423d8861044a01bc4c28773255a4cb40828661038207dcb16477390c2174c41f8b9b282a2164902847b10f5062623d88610ba60f0c43d87730f0a0d2c430806f2d0e4e540c48b47027e0d84570487b8cc2037c1528b1e90c328fc52085d31465209651f89c700de2dc2411d6bf164d1c5699e839b2742192a247c7150df90fae24783ea901b06a416388b29017012c6174205840a03ec7bf48018b4e168c8eb47ff832e27fa10ac2fd05ee08523fad02f1912450a3f9cab508991f460b392a28f8f00c43e5479d8bc2437a01fc03f006e3dca378d4e710e2361a029c5f500a512f60e48d9887f32f8c1f340eb8b5e199c08e4039807239f476a82831d4e00e473e8ec50b4204dc2e28633249621ec3e0895107f203ac3ce43f987ee4c72075cec50c663b5c76684bd09863b44028875705c200fc6f14039826e171476281c90c6602cc327864d05520abc76a8ecb25663b1c1d788f907f23b2401c8605290a37d40758c5111ee3b0a01ccea70072) (ReplayFast.packedGroup 6 0x38c01885a30116431412387a10f6e219488985f704de18541398095001e00243e487ad0e8e00ac6e8872b00f2424404c81190ae609540a58291250e0eac8a141198062168c12387a10f3e0464099915a823316dc8a14099863e1ed408c407985ee09cc04a800d001209bc27e82bf0b1e0c8c32e80790521022e018802b0bee168c883808b05c20c2c188824b2122457c32c87a0811700ac4f1802b01163dcc88380d9008e00c42fb885d060a1e8432c920f2121022e01880e3288a1edc3d094a522b61e648af885d220d00ae7ed808b22b600ac77894a501c617dc3d087b704e600241378099288a168c88383031232109c5f8817703e9022e3cc817880573f6c0159107011604ce3cc81198dce457a045c0e30076168c883830304961e843db94451ee617dc1378273001e002443287ad0e8e0d2c8ad8c65205e0a2c2dc892728f61a6c8ad803b1ba2450c0d98919111e49ac0c68731270a206440d87d3081219740b4402b9fb600ec07185f70b46431417e824b0f421edca22827310ca3dcc004800d01164534015879922b6441c7ed8119038a272208ccfdb00760bf412587a70fbe1e843d69237073e04641a98927205d00ae0e480411fb600ec86282fd04961e843e487ad22be05fc17a9155212204cc01580610fea0c7c18e926c82ff457c7ed88870f4e223486282ff0d01038e0718179a2be0516373910681c727fc1b785a30f3239c4333915b1fb600ec07190c5061a335416e82d9205e005c00f831f048e1e843d68cd90dfa3bc2071d107072e27fc1b78e711fb61e648ad82430f521dfc17e834b085a3dcc2d180e3028a34dc08c8c1722a90466632882481c7168c2168f7313fe441c1b9837506de39c47ed879922b6090c3d087fd0f6e0bf401d85f71ba2442c39586350dd64564222914d07962274a33947509da038caef9155023212340bf817928f616d438549ffa1220dc488349e38ea6457a3ddc17902ee43140df8ef08d031eec3409157104a056c70c49cd8e363f6a4e4c44522b1271e48c841b137526be4dc8e1316ad06ce8a1915b123206ca4d4d14527de4a8a4c9d22f08ee59624adc35b150125361cc8a2a9293440476b8a8d21b520be4178bac91af41ec90a440388062ae209fc13f11ad24de02188710df9201e40384b28e3f022438f4933803a005437e46d38562240437f81c90c9a1124226866900be017453f8283055e1b4c303823b0d9a06dc1fa48fb81be23ec63389330fc524be514899713192446aec813b027e2b0a479ce7b1d220c9c74e46b58d6a331c5d448d9844a4e7a465c58b08d5145e104820119e6145a28ac51500a11f7630987dc918b1114142484983922442412cef103023f6a3eec7310c911e66962864d0c9e2a4a258ced5295a409a0e3ca71096204a40e3479587ee13ca3c5cbed0ce519de2af84c88653251499f80570651185e0448a8700a1133e270898887f708a4b1b43298e5e0e8cb5884cf03461a542cc94b90b6e19dc43592190e8e1e7c194888f0c2e0fea3aac8c30f2a13bc6bf474d82760a7a39ad15b205e4fe4778471f9346033443746c386620e0a353cf9506d519fe353866b1c41196e4cd852f138914062e9802889930efc11d449bac7229f2230cc2707362b921ebc39d18910ee604489a700a10ed623a925287272da41c2c9bf00de28da1becb67137611d45b8434584ba018c1eb427183921e720cfc30d0d0d05ee2808722827b1eac3aa41138886118207fc38501fe28fc5c38b31027e19fc343886f28da271c11280290e5256645c7813d022644f439a8eea827b044c07f8b31073a0e545578fe316a5044e5c380ff166219fc51f813f070a271c1128b9903361cb442b8a090f0a22540148aff2a3a375435c938d0d2601b46bc40ff947e2e1c1388aaf022603fc5a280290cf21a5c690813d06ae2e645ca819f0d8a126a07fc113170e05ec5cc852b01fe2d8c8ce884881ff0cac07f8b5282f7044c1388aaf12f605ec5a9819f233a25ec5b18385138e28fc1128b87076a1f9443f88cb0051067e5c38525112e2e520bdc97b04e22abc1c2819e822709c4557838502262d8c1c98b5302f6067e40682b482f709c45578113005254a45a28b630e5e0e144e38a3f044a2e1c33c9521027a21ec4798b99172a209449d871e82270e144e38a3f044a2e1c014811316a60e940cf80ff168a058c1ab86972b3e2264152894903f503fe0cf86c7074a28fc5c38271155e00a433c8729070a271c11286c306c225ec38782a517322c740cd852b19be037c42b885310b21e6444a87d5092a4814383815d2b3e0d140bc817b056e132407f88c506f9067e1388aaf034222ec5ca413d870a271c51f8225170e418c1ab9521026a0ee45cc4113947e2e1c1388aaf005219e439483b305c20e144e38225125e0dbc152832b073e2c745a287dd0752037c831816306ae1a5ca90811311e604d409e959f173201ac1dc88990e9a067c5ca4271970e28fc170892f0f16196c5cc827116a60cac5a2883fab9600a23c5ca3f170e0e145b1878b16a61c540cb8b9529d20ad23c5ca3f170e25345b1473589c2209238fc4e1171d196e014865b166225ec5a28a3f2b962e1a32dc2e1147e2cc409c81b911b10e161c282ad16c50e165c38da1044e0ecc4c98b9900521cd441f89af168a0e14598836d2b322e3c176cfe305d9)) (q (ReplayFast.packedGroup 6 0x3a0c02d8ae703823b7a02dc04f0562063407f8e830016050c74982a7055a003407b8f1718261e642d68e352bca3a8c78d8efb0b662f8c02d8b13006a169c1968d672a6e54d4b3e81c11b5a2d620c6c12f009e0034005814301ee0b747c791d31ff62b9c2ce81c31ace06348e742dd825e013c00680f705ba11041778f8d193e4692177c04f001a002c0a1804505de0ab45f98f5917da4d9c18e42ef809e002c0a1800d0b2e0b7422080f71ace2b9c7f681c1223d0b76097804f0016050c07b82d905ba0bbc7c542dd8016013c0a1812f05b203dc16e8f3905df154c57342dd8016013c0a1812f05b20ac407f800b028632149c087a90ed603dc45b82ad17e63d64280965885b303dc7c691cd1aea3fe2027c04f025e0a8e1ea8075923229f2027c0e30f323c5c1588a7d0a0203fa005c0d100060fdc07b82a300163fec74985a317e2015c7f4400b80f6000c1518cd1054e03dc0058f191d0659d43d4876b19fe22dc78384411e29002e1fb80f700ea20041238bf11b461e84005804f00ae40e40c087c921a6462c12e833106120c7ca68909480eb0fdc07b8799058a1ea43b080750012015c8c38f7b2312165c5809116858b091c4a08d8a85470a2c03dc07b00190a2e1ea80be84e716bc04493ab194229e4140426f8cf2501a12ac70322d9094e5f6859a848719cc2748bc1141907d60448051122225ca0e2c54f113e39f20d9c2e11e563a1c6868f0c830b3d946d5935682ff134c2564179ac9202220b4c1532bea048cb1f40bf82860fdc00680bf02d2103c20881791dbe44b488b912f029616bc2db8ddf28be1a1c845912705c20c4485b803122921d3c382840282f302fc0bc8753028905e60b480bf02860034208840f07ee051469d85af1bbe517c17b817923a63c648c490a5238200c439d417985ee1bac8e68f1522e6461485091bd0fee0d5c2014169817e472489486eb2389052e0a28185226102fe0bc91c9001a050c0bc80be8243048416240bf8296173405f8069083902fe05f80e3000631da05fc14b0b2e17341fb85af088e2ecc22080bf083a0f242db8005000606cc0e2816923423e0484d865f07621e843d1879f24321824a5c416982fe05a47a641c5809604a433294e12be906ce170946c82ff17d42db83c90b2e05a47c3947f190505a62db81f4817f11045d98447222e45ec7bd9095006e0bac5fb80bf072e14d43e5943f2301052e0a5918902fe445c373918a8297012c0a591d30826111c2208f19234e05a43cc91d682d3015c7c7912f0b4e0c140b4414b829605fc071800514ae1b9c8ea417f88822ecc2238799225a46947c690a30b4600dc1758bf7017e0e5c29a87cb287e46fa0a5c069083a111c220817f0296447c3738799235105fe7b586e70f323e420a5c069083a012c220844700ae1e64151814b0dce167c2878c9d2d2e39e20a5c7bd0b46052a0bcc00d0286012c207841102fe06cc223844102f246947c68f17230e015c2d181688297052c64e4179801a05e402584411766111c0a181c502fe10442cb82431df645ec7bd9095005a2fdc0dc83972bea1f2c8c04243801a050c0bf81790b5e110422381b3082216dc1218e831e0e07d601b81f4848700c4006814302fe05e42208bb3038a1b9c0d983f7026a090c84d82458b2e59dcb2984032aae0f6c3d087a90f460d5c3a3876124321fdc22d42438b6e00340a1817f02f216bc0d981f59936194c3414179801a050c0bf81c50dce06cc208840f0096038c8ea918b0b2e111c2208f9102f246a20e2c1b302fe10442078edf225a445c2cb804b088e11047b58179223d06ce0258e59054505fe897817f05c223dc85282ef0d0e475a0bfc17f031b11048d3417f881e474c2ce918908223c6402584471f1e05e602b8169993a2fdc0a5c11110d9050e00680b9809647640a192250f0616542bd857d054602e40a28447088205fc8eb8f8f23a6469c122809317ee1e847f781b9072e1edc3d687c901ee219445690751e3205e40a590a51156513c0b4414b809610140a588f682ff05143738f9123521ef401b80bf03720e5c29a92c723861f2cb15815882f348948e98179050e0a4c9fc903e82f3213c1404169a58e470205cc14323b2012c15180051dbe489489696770f4a49243d4876b0f421ff4018912f226236bc3c1857d0b2a04d4372912b088e11042878f6b223e14d405c8cff01265b2c92a92c7043e1e042788657039a326c3c685b503d5052e7c78e3f234d05166bb877482874764567413392160f6a08cc5ad0bd5042e336872281c73c6483b8ede811f0cd41b5408d802a5a82045c5ad25cd01e601583312cb61b0c328810b056900ae19883bf07820e0a006d15d00f2456c01590610506441c7b996750f421ea43d6876b001a0a1c149808b205e16e41298009009e2734007c0430df900368ae802b20c20a0c7b996750f4e1f7c3d4876b220e01e46028dd1089a52141b786e301c63f6c69483030e3602f41cf8009001a003c046808f076608ac0a187bb03f612543f5876f02320ef2071c02b20c2441c8ae86e722be0a0c226948506de114c01f8079180a2b248aa87cb01c6424208cc1030cc25262071c30f0d0d022e03c802b0116418204cc3b70fce225469a40959a7a1762045c28705261cd203cc79922be05148ae402ba2ba01e47788cc90056036449b4079a20e) (q (ReplayFast.packedGroup 6 0x25618e80950b5e06f204ac31d00fe1e6420b84f280ff01fc02f84e480ff551467a82b109e61054b418d551146240404a894f00fe137c1679401050653840f34095856224a41f486c880ff253c26f94490625017e27993a500fe0abc39e82b12586025402086fd00be2fb418e87991146161c3284095855e041c04a807f05624e9496186ff12021cf495f844d08a615ec2c5861f156a1a0c32888a324622fb418b815b194a3d9a03fc07f012a05540ad96db1c4623120aac73d00fe056c96482a9268e0ac448083f7020e1134aca828302fa014203fc2b10dfe240404a81070e7a194414d815500fe014439e8651118e187c1fb82af274a4afc0be84451fba063461e84991eed05f63a5803b060605f20c6c213296614520bec633124a41448854155812a041c1418288820f0abc39e81c909e60f7c20884130ad219440ff861f05363804071c8a30b35025639e9261150a15a4047c20124cd02160ce808f010e018404280151762041c87782a708ce098449883f8811f17b40ce808f01fe021c156809501c6262429a95df029731fc918859a81c7264c2cd4095821203fc64984e72a8a13ac01492df08a61cc415b853b15a6234c4c38501146e055459e408f92320bba046c18d1805020e154912125cd00fe0be803f0392069c0a5808305520abc326864f012a028c18d895f050a023c39183810c064ddc3ce808c812b0abc15480830696069c0a5817d04b200fc52b8095056218cc4d98b09164a22d459793a51c0a038c397912f11f6186464c4083834e00fc0ed840f02960f540be808305620aa412c831d13662c9c58480df081a28aa0edc14b007e295c0be95e904b20c7451541a7807e1e64006891b007e29f40be8c0702b6069c6068400834f00340be891b005219e4437417d82fa0a2c1c1800c82fb069c0be803f0f3200340ed86331786050c2228d30834f00fc0d3815b02fa0034a9f8a7c834f47240be800d034e111431991a31786076e43e87ab1741069e04a91c482fb025401f9225088e47120a5c799007d025628e803f0f32050a01fc083007e0a14896809505c20c0c1758ff91a4e428a04ac083007e474c83985f70c66353201fc08323a6168c1418383007e00dc12387a5249202548d2800d225a1bac22091cc828705140d340958106474c319925481070aa40a180830b9a0a8c05f408381b20254157814b010618cc7d2829f0bee35341708e04812b17340a580830c6602540be81db001905f62ce803b048e1e94924814b01061674319844302f902562ce803b048e1e8c90c82b10c66091404a41db97421e949248a7d20623ab20bed255206241aa0a5c2830287020c2ce8633007e518c3d287a32492486492f817d07060fdc0a182af007e0e0c2ce8083001a18cc220871303d2154c0f385f30e52052ca9a8a99154216bc47d834b037905f61c183f7028618cc2ce8083007e518c3d2924924aa1ea43b5803702fa3fb4783911f060607040f0408387620eac19b90e723920edc00685cd056210446a78083028637dc71681db207d0eae19b90e723920edc006859d056218cc1fb81431ff600ec1d58f191a9e020c8eb84a5207d078605e806f03c10cde8e483b7001a0cdc1d8c3b11e310ede8c483d50b9a24642ce863322a252e21d8c633151a46221d5c0690b9a39421c1c3d502fa0e0c1518799080229f21c1ca7d07aa05f461486e72a7d0bc633c802882fb0ac469e817d14ae29f400642458b664d1447741e1a9fa48da0bec795055200fc53e8633001a05f48e987130bea469422091cd0dd600120bec59d006e4e043d287a32492486438485d90ae216cc3069345207d03763eb8a1a807f05f47c88383007e03745d087a3243218cc4228f7a807f07842f68f8d007e21820cec00b010d00fe01480dd07aa00fc2d4819d1eb20d7412587a90f8209144a842e380861df2122c0dd048a3a0c1fe8f7a848b03741ea8f8902b624620cec0dd07aa09140ce87991ad629f2122cbf303c30fdc53e80dd9f1206747b980dd244a3e340a18f7b0b6e10447418f8f07ee3dac09a86750b5e2ecc7a687531eb20b8c34186530062326c12240dd9ee63ce40ce85af0f32353c7c68e830b3a3dec530805729323d64a758f4d05e203720cecf9102fb3e3c3738f6a81bb3dcc01d82490f521d843d0859d00d216bc1d58f5929d63d341d8807724ca05f40bb81e10f9233ac09083cd033a037428143b18b9a29821d5c59d0b9a01a4530949887071e647c641e1a8be3e1a055c0710156086207cc0b301f207840c781fa86eb0ea424b43738a6a113a1a9c62f0bf10cb61d785ec864702cc3e140f5994203d218cce8f01f6258a182c8ff15d10bfe5c28b7508e626fa17bc4e50b350bd692784e885df0c641738b2685bb4b3c40a42d9934a27a446189f6858b4f941a2401182be0584008418d898612dc7f9417b9bc23bd202dca1f10ea13440bd404f808a123a005c2b1001617b402780750019013e02780d1001603dc02d818d07aa050c7c6806919a20b143d4876b19fe11048d2418d809e063407b954923110636027800b07aa050c07b818d2a923fa20c6c04f01a203dc0c695491ef5063602d859701ee2b9c6b381c11ac1016e00580d107aa050c0c6804f00d20344005805a831b0b648e9405b8286382c15885531309013e068804f0016050c07b818d1d26) (ReplayFast.packedGroup 6 0x3ba47548edf0bee01d49ad8eda825f0a14055c29306720ad41b083bf078238ecb2d80aa82430fdc063812e800b00142d7907928be3ae40908ee0826700140998eeb0ea641e4449829e82670b84002830905e60a7c47b8eb8825f0fdc01b80b3000a3ba407d810d2b461ea40049456821b1674a5294631cfd041e73f81c31afa13040834109a44a3b8a083c7991dd503e61ad802881d3316c1474095812a31542928c4c81cf089c5d487e7112a20f43c287ed0651029609a817701f1025e2208ec8810b000cb128d73034a0b841538107010a0a1405280e7012e15e42bd89ef04be0984198801d05020e2c38c846707c9025e00182b103924bac6f5828505620ab400585e9012e0a242304097812e002c0018075208252a41d6818481cf021415380a5050a041c15680e706d6000c6b9834b2c4a0694158831f06624b6c3418db7026a21c44278783009657d40a9826109aa0fdc20e8ca50222160c2d992c12caa0a042a8836f01fe00a446a810901d22bbc33c91e9233e04cc7974109801603dc03a8d910b3a18f46b3912481d3002c07b82e10b4603a4084863d090e207c41087c910ee0afc92b8f4a8213002c00180f705c23e4c7a787c7036503a600582e1021218f40744109801603dc243881f0f920afc373815881d3168c005800301ee0b847c981b3005a03a490987cb213903a6373860919660562073c0a5010a000c15382ad2c4a35cc0d285790b5e09844388db6814b021405280e701d100961408025109e3172074c28500060a9c15696251ae6069400582b106d61244a4280e901fe00a4084800b000603dc03a863d0ba2140477494ad205903a61538285290a0ac42f385ad1925039e1428003054e0ab4b128d7301ce08dc158836b064a12442fe40e7800658946b981a501ee0dac24880e723ba01d477495492239039e15880ff001618f48ee8074814b0214142810700060a9c1569625039215e42c180a5046e1a9c2fe40a58b0615e4142834b00060a9c15696251ae606940e486a70b0615e400582b10392521414080e9089e323c42788b3147a2ab456a874c810b041c0528799010a15e42c181c9000658942e28e0115da17045f180e7062a0c7415682b1050a38e413d87250482012c95f8742814b021408382ad050a043409780032c4a35cc0d285790b06072470080a5252a0a241f08e532c9102960019295056203fc00580a523e247fc2368aa507362d62097c0030af2160c0e496251c020ab46b981a5039215e4975812e821b0a1404285830af2041c00182a72c4a35cc0d2800b056203dc2e3810d046e2df420d83e11a7d04be26382b101fe002c981920111660d8a086c5fd255e244a052c2b101fe002c00192ef08da11dc95e92951d2902160838003054e58946b981a5039202949db8593010a097c130887119f5021615680032c4a04142ca80032c4a35cc0d282e1021a02142d780e3a5ca0c72042c00b00060214730935701c504362ca800b00060ac407b85ad0bda0fdc27c8c69109a12c2052c28500060a9c15696251ae60694a4280a50af617f452f8281046e00741308155021a0d1c38e8465025d055600182a7050a15ec14080152c4a35cc0d287992c91029600182a7050a521408382ad2c4a35cc0d282b10392179c074810d014a27bc087812f80160ac4014844f1166533c28e8aad15aa28f46848b60814b0c7c15885e7000658946b981a5001603dc07f91dd00ea140431e8ee9205a00c4052410d80160ac445180ff23ba47c2084c44f11662b52083c0031ae627cc2c58585054e0ab4b128107050a0a0400e82611b3d041e1428003054e35cc4f9858b2c4a06941408015004a5834333964881c7002c0018f551d8a407c2c690cc810b000c73190cf000603dc76a950d204d013e3b98f52808b18242b54003825e011404b804500064c2c604815500d20ac4b2c80ff14662d5c39c8227077a1f9c3c2804f1672058c0c181350109013e02280031812055415880851bd25514273817c808b000c9858c09021a002c0278207008a0f9c1fc835309d6038a022c109088204340278003008a1bf449989890ace041c3878be3008a4854273857b251a143421f4109821a013c0c780031812011437e92452ce224cc985810902aa002c1588d8d089e0f9c29d8535126e06dc6a4891d062e0b9c52186170bfe0144338846d179a292c38a8abc82ab04246048003261606340aa82a7025e0674976845309d614ec2739545012e234a0cec93302aa002c1f38ac7257d06360aa8c0902fb166c1568003025e025cb2c4155800650e2083c10d008a1bf400196710e3a1c442b3922909ce14d446b928c814b34b466c40958a562a0a03ac095000a01d204ad13f1b76041c2d180951dce00c489680ff02aa0a0c82e82470f421ff40528bf108ea51d4221912282ab44b44268f70820f126c8874095a27e3b9c04a8f71050641742fb8872814b015c88d4095816644fc7b8912d00ea00147738dbb109901d603a910e80ff025403f82af04a50256279807f00be0ac40e484151aaa0abc48086ff012a188ca018467188202948a78bed0412080402188790a3a1a1c29f92cd24da0b9c46d4095856213cc37f841101b20b74142407f80fe0ac46f482a918ca1bfc1899345286a0a142c182c7050101fe67a807f012a010c15886ff0b3621ec13e8d551269))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4c9ab824b1e921b847ba42fd992a4a4c9ab824b07b24012131c36d06160b841b5815b244a18cc06c804710e2213c18982a9022a4d0426185f123ba001401893572216444208ec64f042a17842f1815b244a04dc08e82fd0ac213a42b8411d84c60472274c1290f9a13a22b8cca5130515869d284e485fb08540ad9225026e17844388560842b0abc10a836d06160dac27384eb049e05cc2e289ef05fa2b2c9df42fd842a0db4185824f0c9e21c415486ca84c744d43128e11067a5634a4b8260842b056c91281370b8a1e6427384eb04c60854023817903ba4efa131c73d0112525c995898104c508562e296bd05520a1412f82612ae657720e4c1c906060bf485d41c99fc20854028412f8d3a185425a41078392041a001c003025d02ae00180aa85b3000c16c456b8006274a17fc00305fd03d600180f48acf000c4d745638006271a2a9c1c9260d153e0e488ca8a97000c49745278006208a1c2c0030709146e0e4867e8a2f000c33b437d80060df2264c00309911456001865a8773000c1dc411b8006046a287c1c9116114160e486f089fb000c4fe432183920c82235c1c908d513e60e4857e89e7000c57b43ed80060fb2278c003102513b60e4880e89d30724282409f8006027a069c1c901a5136e00187f88603000c18044d583923182000c00300010e4e0018392897f000c25f41cf8392073a269c0031111133e0e4905e8743000c1d044c383923882260c003134102060018080896f07244a144b1839233ba252c1c9235912760e4875c8937000c739449780062652117c003045d123e00186b6891b000c31d447183922ff214ec003053911860018ac488b7000c4c5443980062f2a15cc003057110b6001897c884f000c24e441780062772209c1c91a5510360019176881307248a74405839243aa200c0030d550ff60e4895687f3072461143e9800618c21f3c0031b890f6e0018bf4869b07241a643d18392136a1e6c0031b2d0f260018dd6876f000c67343b18392146a1d6c0030a950eae0018e96870707245334381800634921b1c00314e90d6e0e48d6286a7000c54a43438392386a19bc00312010ca600192ba8627072472b42f383923472177c1c912b90bb60018e2a85cf000c33142dd8006269a168c1c9117d0afe00189468037072400d42b783921b320d7c1c9035d0ad600189988563000c4ef42ad800655aa153c00313210a8e0e489168543000c15a428f8006230211dc00304750a2600189d484fb000c4e7426d80062742132c0031395096600189d6848b000c4ed42418006263a11ec003138108e600189b0846f000c4d94231800626d20fac003133507a600189b883c3000c4db41db8392164a0e2c0031379070e00189e88367000c4dd41a7800627da0d2c003141d067600189f4831b000c4df4185800627820c1c00313d905f600189c482df000c4c64159800626720aac0031359054e001899e8267000c4d2412b80062332087c00313e104360018a12820b000c4ec40d18006270a066c00314290216014867910de04ec4728aa88007034400182ad010a0db204ccbad06b220ba005c04702f1000e15680d1050a04145f68003021a02240668050800704145f6809900160ac4343810f000602242ff81f50c2e36cc23882a1157a14c49b1410f8d0e026400582b123e62ca2001c00304620f4483288f705b9043600194d6820b034404240e58b42071204cc0d1054e0ab404c823700064a546b98913160604142b180e5021a0ffc04284e705da1a12086c00b056259648ce846d1ca9039608280990006043c4f785830af2589411b82a71ae6244c71480e5252a557c2558517087e113a082c0990006043c4f78237054e35cc489806316060414635841d0b9208f411b800307c24a741688cc2820b026400182a7046e35cc58182ad010a2fb41ff853b0d09030e2cd8213130e04b40bf40b196762ddc552869f16f1026605880c3056203fc15680291146034404c8105021a2cdcae58aa0821b343c3f38895021a1a5cacf410daba22a72082c0030b02043a04cca31145a19e411c809901ef286c7f1880481870ac407f80c300521cc438793190a3a551434782ad00060344153959d0a6a4a54b128b130cf203dc678920d1132226c42087e10fda343c2938aa081ef00a433c80dd020a15045a78b4d145e24ec5a440b184da02c2061d5ad018502c60058003056203dc07f8c63055a04ac0e48a3716b6343c3f1928701a2043c08680db08da374c21c8b6904ce0f7c1f081330a7602c4553413380520ac407f8a371a1e1f8c39c8c63075218541b184cf17021a540d186db07dd02c60588535167a2e0c0b182648257166c06882b101fe002c0019295021e0434072846d16d2103c19292be821b000c94a8b748187000c1a1834702de04ac0614109a01e3a6480683ad1e7d041e2d7945f158e1d42043c003010d00160028ed9185229f2002cee9000a1e64775810d1cfe3b7c2d18037000a042414f888706121ea46b281071ad904260848004821b3ba400287991dd6111c3728ee4800b05640be8edf02a6055415482831dd239fc01b80750b3a04343d08d650f923b74099948508820dbc77280050dca3baa0becec300ea3b7c0a981551dd218f41418e7f024207a43588eeb0b5e47640de415980ea3b7c774863d01fd055624d8ed882a7) (ReplayFast.packedGroup 6 0x18e3cc805b055e028c5f6405b80b6018c0de82a90426355406c887107b9084e02d8283006a0ffc2218633101224920dec05b00c60abc141844707fe036422184cd23fe0f7c0de86c880c74c9c2cd405b855204dc031825f0c9a193c3cc93410426101c00f898700b6166a12fc06304be16c422c425f826e398c6b48063055e0aa4729868704be33ec20d860080c704dc15480470876018c729868704be0984187801d1aaa45a221dc11d0b35018e09b82af05520a0c031826101b221c2031ce631ad204dc31985830b0a171c2e483dd003a018c12d80d911ea32b46c18467087e11ac433843b087911ae29e873d0ca10f76023825d01920f7222cc63312922bd44d142138426101a21ec0350c66433c6e690d924f22a34881879921fd10ee82890010dce4342203c0351b6610ec20390d10dce42c2203d39b080e00fa21dd0cf1b9a4e6a21bc381245e11cc72a4435a45e11e41c0442f8cde003c17b442ba3222a3478f44278f6210ba1ecd19922fa237c83343d3987e4ff4087409981322eb44ad8a628137026c281425185420a4c128437ba59e0a12184d4e905410396072859b0f323d8c91280510612103c9128799063a2c9a072c7991ec600d47b08f5501ca1fec3d5929f1ea5056e01a832702b6166a193c03505d6021c063d0cd219e0fdc00680c71eaa0a0c82785f726b6430a175c0350b3610440434035806a3b2a04bc6eb000900d600280351da21bac76a403586f63b1476a83d3088e1e6473e8ed30b2e18f41758051006a00140e08643012d0bae002837b1d8a0f4c2208ec917663adc2238e7d1daa0bac19343d39dae0f3476a437b86f63b521e6c6e700090dee1ea8ec5000a1b9c76b87991cc639649ab42bda6d217b20ccc7290d2a23740f98971261220e431a88908023185406f83a9045a55640aa8ad1132e0a9c429885f00d601b494392a5114a17dc048801102a306640a889668023151c24a8cd900221eca0a8c0df032a064438040778bee024401680770e921d6c3af87b70f3e1da415e815084fb09f49d2808914ca16ac5dd427d977a0dec5db803f04fa11cc23e8bb900362efa1bdc3cd007d0d6e38383d2868b2c841c9800486871ccc3ed42fd86be2512056c8ab01590886077822085f300fc15042ef8af6153a038c1ff00e1082e112820a85cb0adc2a442038b1613e20c1c20303050b5600d84ea83e71ca40f94123884e11dc09142a788fa1e6c638427f94ba0a9c23e82f884c7152c51e423f944e11ec16e420d9666096413e8289048255fc0d14171979e17945e6416b87862fb20aac47d19fa156a0a5c4ab25720c6a091c47902a901361f0804c823727cc9db81da8217591c959410985ba16aa076d3e505cd0236046800c81cf0ea406f842a818700fc00d9545055e01ce26383db042e4802010c021001e006c20d829b126e24cc328873f04760aa49a2849b0b0a394c06184588043003c03f841a801f1784007840f082a04dc4c185e30bc226043548262801f178c9f4800f004201cca2f80e7252e10f4451837b00a1039e9f4801b007e039c157811a81cf00841548ad70a6e04da039c2a915ae04dc2f1849d09b2135c0b8816d07c201cc72240218bc6178402f893314ae01fc327864d09da09c4010835b09ae010438b8453259e152429e40218c9e178c32684ed04e2006c52b805f066e178401086d3047e2312010c5e3086e12b2007c5e30bc20084007807f10e100861548ad7026e012c010849d06b6135c039c27f08760d0a010c2a915ae04dc02595f5069a4b1c350810a8037188c01080730036039c172841c81cf006c073862300420b5403f86692db24ac2073c07300363d1c6e3401b80360abc1b59267075e083c52c80e68103442c8f2401b855e01cc00d85e30c4600842cd887b17da03b4040866908a503b601083e1041a05ac204401b80361104620401b8c46008403985e3010231043cc864f066e006c08482af01d904264b684ed156903b650f814a8103083409b407380e6021454240738c463d1cb6c96831aaa006c0108455007e18cc1fb80ed0102499c62093e509ca14fc1048201088210c421983e10226577c21a82ef159a50bc60f850f068a493c1a5836d05c247b4084812305fa39a407d80731052120a17ec459235e04ecb2e41238c663ca46f18eb081db3d1cb6c8d550c46008429f8c7d188206fc03f86691682114a00dc6230042003c076801b0e7e1c3c311802105fa012c21a8123024e107443d83af06910bf6076801b0c9e107a00dc0ed0e7a1c3c3118021023a14fc09494f10812006c0258c7c85ab188c0108137055231aa076c0ed0c46194401085e3041a0abc08e800f0832012c17e40ed85520abc31186510f32178c2f0836d07b211ac05192671882129414280ed0c0a0b52235c6230ca20474010800f08310f663118651023a0084007804b08310bf693384a5041e049c1a0887a81cf178c2358270810b1e642f185e1023a021468080e709ca134418d95df04c70adc39140e79a0202143cc811d09c22482042cd010c9a1be408e864f0f320c6c2f185e107ee0d2c1b08ca52caa0cd436782b70c664e946788029010a2d6c5c0891f01cd04763cc803f0c6648940ad821507ee17842f182af023a0db41b582e106160c7c131864f0c9a13a4b2a8551192a4a4c17e83d901f6121c6a8882887b3)) (q (ReplayFast.packedGroup 6 0xb1c14282a9127a028c00a828105de0eda051c03f011e042c1db407d8086302c04784eb006f0c7c17080130c6602847428f2300fa00dc6f182c7127a3aba03ec0130c6602847428f231d7a4bfc01b910b1bc61e842ba8eaf0f920b041b7893c809f00a42b383c511da05f2021c08f009e01f402180e324c21cfc05140e3811e0edc01f40a386da55143c5404380fa013c0478013007e355402186870146114c22780db24c21cfc071810f080247f4b3f410fa48a01d4002840b164d038e03e8013089e036c930873f06da47ca06dc01301b5028e3438043007e023c05184411e26136c8f98ab30a9a012c15480f48147004c22680a301b70aa41a740a380fa013c04792610e7e0db417a825280871a1c051807d011e00fc26d92610e7e09f43938f130866188c027833d049a004c9f2846701b6080414280430bfa4bd41338a2508020eec3f19287051a2c22051c04f066200fc0478db3055e010c27e95070741010e009828500fa0aa4093804f0662023c31180d529e21024169804300964b1c12184eb014501f601f864f00fa046431085ad0116369cb5e804f011e0edc009838308ce10c4107851b050901f6027808f00fa021c2258a1680fb023c157965906da19ba027c087007e023c02782c5076d013e08780e3007e01f40478013076e498439f830102260de40274113806a175c20586872375043e01f80e3011e2ccc26d92610e7e0c0413e8b2f046e22f459340e3807e01f40478da70f3206241578301010e149c01a408f855e04b404780870226038cb6d92310726310401a844106da351c77a40e38e7a044c93096bd01c6047427340e38e7a044c9308215011e021c009845324620e4c0718034811f021c39e811324c25af43cc803f0026043c096808f042a139c08e8318811f1cf40478112825b1cf40898133011f023c914410f810e1cf408992611b4e5af43cc93dd0c46115401f93a50aa2004c319848510521eac087812d258e577c43a801702da5a84226842105b204cc1e885df02f6165460e8f3d0ade092a099c73d022649849ee862310ea005cb5095df010e0cb41278136825b043c08983810e7a4984b5e8799002625b410a811d08a6038c4c3411d8c46144c09687ce821f0e04043811327ba4e9462084e7023a5b6c2208a16819b069408780cd091613c2096c6a907f20dac475411d838604cc0d381d50339044e01f93a5022604740fa846f1549047608982af010e00fc08e839303060e6c002411d823a11bc09684bf2ba22dfa096c46f146904760b783812b7212fa089d3a515460abc01f84bf005228ccae88b68814748f457d92f68143004c3198f231d0a3c242fa945481071cf4328801b118e235203cc0130c663d5c5468f5e80c71e6415481370b8a4acc505872301060cfc08e831680b70a14009c013010e004c02d805f00360fdc157803f086e004c0348a7d02b5016e643801280670cd43354013855e016c019801300c6021420c40638066016c3cc80a306d9004e0198013264e0abc06c80330c9e193402d8013023a1e6403c851706da0dac224831b05920cd42858c330726018a03cc0790066004c08e805b0f320db41b5831b06660b1c1648335014208640db87230a12144422440798066016c009811d040201e415e82af01c75af46d3879906da0dac18d82c7066a1c8c29a86d680f313ac0094063800a04743cc82af06d6559424c40138026038c50b401385520abc0198063075e00fc1db803300c6016c19c87230506193c2e2862725660cc49a0801f00261e64b6d922925925a8425781fd070e01e2031c2af00c5038eb51803280c7016c1b6836b00661e6403195fd058e0c6c023828306261752031c03300b6018c071803e80cf019c72240e38f320db4051834b01b2130460d406380b600cc3cc873d2db648a4964844703fa07fcb5e836b06da1244031831b2c7a285c03cc9750689018e19a87230a6a36a2019c2af01b25a0c02d80790506038c198803300c6107c5e083890c6625d40028075151a446203cc03300c6107c5e0805b01c60abcb418d5506da4ce417086012cd900ce0318919083601e4089873d0ca2183c02d8f7d05064e94b6c968306960abc06b803312ea0b3469c4033855e00fc319800500ea04b40198a8d220901e6089873d0ca2183c02d8f7d05064e94b6c9683007e018c1a5824d00f2106c48c8389055e25d4096c9190836158c5889289097d044e031841b007e0b541db40eb8856478a031c0d9088e03ac9b481fd00c60abc141805b0c660db417091dd000a01d45468031223a378c82d40eb81920abc071804905065a0c223844300b603ac00f8113025a14641b382092b2a0db479d8db70c5a0b7a096c01f0216132415196831aaa00fc4f58dff1b3e181c1ef83b68227012407180c905460abc14196831aaa016c1c483311831042e1fe867c81d703ac311811281d7038c02480c91c8a016c26482a9007e027c0968ca511fa0eda071c6f900b5018eb41857680b7042c024806300b60abc6aa80d90192084c39e865111462fb48b480eb01c5084e08584430192018c6aa803f0092016c15780b3037a59641db862308ca3c4c06d893500523a5443182b0837b006c21b410b80c6016c157810b08365962085c91900c7016c15782a90f32018c09b81bd2cb2042c50b41bda242042e08e810b17d9) (q (ReplayFast.packedGroup 6 0x1e08681191e523bfc31e8006821b465c8da907d08ae0434408411987b22a347e384752a91044e529824108fa00da077c0ef0039043e13c8628821b0a1c00e410b86464dba083c227077a1f9c3c28955265103fe0618aad08fa07d2076c50101850026004825081d7002418440e5801208fa071c00904fd036e00480ec8007002400140ab801202aa06ac0090ad5033e004837c8187002407f40bb80121de2056c00909e5028e00482da8143002493d40958012033a047c009028d022e00482aa810b002422f408380121182040c009087101fe004812280fb002420b40798012312a039c00907d10196004836280c70024594405f80120d4a02dc00914b5013600482e6807f00241924039801217b201bc00914a90086004812a803f0024086401d80120a8200dc6e700e90056004919c800f2a3469780071e15004e25e81290641003e00480ff047a11f45c64009855e0054007801d0e7a3df432886210c3e004c02f841b07aa0f7c0ed801f064e002400d401f914630045f6401b801e01e2004c015003a154401f83f70c6600b407d848710521d8c3b680bb00125b22009c015001e06fc20d8015003a0dac1b6873d001e194430f86212d0600dc1f083df03b60b2c00986a32bea0c6a009c01d0e7a00dc00a800f00260db41b586510c42187c1ef81db0596006c06d844f037e517c00f85172d0600e4098818f0a3a0dcc6528b8b0cea0b841a584d3010600a4678872900422bbc1d6804d1b16016c09d93171e822ffc79b405b806e2a84b098aa8809b00dc01f801301f623cc91581c1155100860078015007e004c0104039802a003c00e873d0ca218841b5836d0c3e0f7c0ed82cb28be006c06d8ca507c2355401b803f00262b6c46a91dd004336440908074803f00e400a401d802a00740078c2d003a00dc00a801f05ee0084061401f802a06f401f401d803a147400a8037007e006c21b91af042e0f6a00ec013002a113c00e83df1bbe006c06d401d802a0f840079683006e00fc00d801d003e08ec21b848d2bea202c1758505052a307c007803f002618cc87c8f5d21f643f482b85991219007e00e8037047600541f0800f1aaa00dc00d836b109e1234b15880b053212c200ec015007e006c21b801d09ca005400f8039801e107200fc3d5001e01a40df8326803b007400a801f08224fa200fc015001e107400e8013002a113c1ef83e1001e355401b823b003e0db401c80271bfe38dcacb921d127a0b9201cc01507c2007401b823b1b6e007e65281730026113c00796831aaa0d1c4c093e30a1a019426a401d802a00dc01f801b00e5003e15780150bc2178c007836d010a00742b481fd02361e641b582a92db614d439e82e1037e00dc319864d003e016c019831b109e0a042f880a1006200e4885913a807300dc8ee401f802a003c042801d0bc2178c1b6856903fa046c0099330803b00542f085e3001e1e641b6808506d6004c01c801d041227bc08d8d9f266200542f085e3006e004c227853d07624fa40a5401d801e00541b68039006e08ec00d801304320074185880b01b6113200ec00f002a17842f1879906da00e415481bf06d600dc00991ed009a5594031801d003e06dc15b8723066a0c6a031c01506da0b8404280370c664d040d78d9f0a7a307c13885f1010100e601b823b002a1e640df808506d617842f1803f0036083c19d81730e46106415b880b05fe14f4403400f801e01f42178015002611342f18037007e006c1fb805f0072018c1dc80fb01c901f600a8013001e11342f1803f00362fb421b805f00c5003e00a85e3007e006c009840f14ae0aa403e96db001e11042cd8bed11460e049188c010d0600a446a8679040901f600a840f007e006c0474037802a00fc00d93a5006e01f41578437085d01f69d28015006e00fc00d82af086e01fc03e863312924e9400a803f00360bc417f407d802a00dc03e83df07aa4e94009803f00360abc21b815b0d061a1c167808b020e02548fe408b855e022c43d40958a3a01e407d848e81170054b418037274a00fc00d808b055e023e21b859a811700dc00a807d07be0f849d284e52a8a32944c08539069a4f8c250825b1c8900de157808f00fa4e940df80371e760dacb2a8094806f0db400a8037011e5a0c9d2801300360dac27295b12caa05cc142893d089e55dcaef831b004e0a745654037811e06fc43d80372d0656c41a593a5002600fc142893d089e1474045848e812b107400a408f802a4e9403e840f055e0dac9f4879906da08bc52b85e10b9a0d2c1ef81b9007e006c1fb86330c9e193401b8b6b011e03ec05e87671042121c04a832926c6411c1e940958a3a10b40d58552811f004c6a5408b81f6352a03ec0150026113400d84530a7238f4142404381f6334a00ac043002a023c3374043855e59640478435007d005637c8043011e004c00a844d055201f43cc830d2d060a1406d8acd158e458c958407d8026005422684530086023c14292cf127a02bc16381b5015a559429e814f05a247dc1d79260802b023c01f83b7002a010c605807d0146022c56f84410726023c2758431012a369c3cc8ba3094e12ca04ac0a3055200540218c0b01163554b418349040e2b3402d408b8882023c275808b01b6035477e80950c6603aa051c08f007e31041db4015811e010c01f80130592) (ReplayFast.packedGroup 6 0xf444589f92d261fac3f187e90eee207444283b5267653643ee802d00ae1774a3285b70eca1d1c1f9869503d6068a040c3b300c614ec3438145007a3f8c05d407b80f62cca03ec0e10c261ce411583a30fd61f8c3f48777103a22141da845d0c8e01ac2db860b0c124f342ed86c110d60fbc3a3869907e501ee0618739046e00f403d96930fce1fa444a8885164e174ca698707165655fc359407b964e08dc061803d10762532031c063165501a61d4855b132e215c42981eb112a4832031cb2f00c62c9403480c3007a2fb445a4063854a018c584407181b208cc9de8ce102ae012c1528d9b050901a62958b2e80c7030c01e8b2f046e240c0088a2a80bf173c3088dce80bb1ba4b544043914a0154048802d02a100ae01a802b010d00f6599804300ba096401e8289048255fc0cc81050a6a1afc106405d808600f4144805f09c209b412085d300ba258459282b5044e01a202ec05d011216aa02fc043007a0a24b4b929702b22c94ae88240807b010c12280810512017c082851f007a0f541f083df0d8a55fc03182590d2a122c4b884c525f620dc31e889905d1018e031854f29e212dc2448113098a20cc0cd403d807a010c144824500be041428f957f022606640cd8d2104b2215c13288352a62329201ec07b084201c40dc804300be0414122828900fa0a3c39880830d0e1b14abf808b0c7a18dc3058609007a37b47bc854513ca02f201ec135007a4a8409e87fa81171b1428f917925f612e445487e114e5020e06c807080f7346c038c0430512091402f81050a3e1cc4041916b032e088c429885510864a040388421089a02cc16e81ca80e3065c122851f117213dc12c8489194a044c07192fd04c9017e02182450512018c218805f089a112429c83ed0c361d5c084405f8102018c21880f10c5609141ea83e107be06bc15982f3080a020c28e848922d655fc42b88350989010e021805e80b325c44239309112a01ea021c0b100e201649ee808b0086031c5288211143a078c52740c78bca2b044b58bde808701c411583b300b24f740458731151229345eb8abf17b2010c82940b1964a026e4b080998d0e1c7a02cc08b08ea2f3c02c851d0a7614d455e8bd1179a1b140cb848b03da292a02cc08b08ea2f3c35f8b251496026403885e502ca01641e7408b88ea022cb4c8d5709c22c94b4b8abd179a5744525408b88f610a49ee8bc701162c944b080890ce216ac5e2408b88f60ecc0388d39157614a4627868880f718f435940718e720e8c23a8b3300e25a5c03d84e10c7a18dc04586950136068c37388ce8137292cac193dd0a8a1b14528408b9666293c5eb92e92afe5a3203dcb3303721ce4b4b84e100f6292cac18a4d149e4f7434a835514a101ee599873925d257b43f2887f00f6584c2f2893f179a047c9f28b9e80f72f3c5eb93dd2afe4c245ef407196661ce41d1847b14920354b2b95ed27ba1f8c3f28bc710fe1b1403886390c7a0fbc3569309178901c65998c4f2d1901a6599961d2afe0a2202ec0e50ce101665e6813915d100964bd83c3050a0094152836a80831854483402b8b360006208807b0056104420a8001009a13841e180590186235423a838080034f940158411066e007402e804101b20a0c94c800108120ff425e83c30e221c642fc9627088a019407f927d2cbe07f40e4838d00be5a2c18e405da7ca0074015841108a60b8c1e1805d08ce27ec958405d87861c44a6a92b0805706fc1df80c3066e24cc4718411082a01a41fb8a7d001a0a9401580d701b20a0c059866907ea24dc02e818f00e2013458984e10d7e14d4045851d01364a440c6409b809a1384061834b01361a1c1b080b108ea05bc98b81f481372b7431e856c80e3119c25e96270e3211140db86bf071232b4032819f186500ae20883f7082a00ac53e800d22ea030c229844d05c63cd412387a10e8e0a140308455206a18f48a38e4b20650186711804c805724cc47181bf082231946f4806111c20a6c36783e527ca119c1629345005601c400189fb040615e4345871e812f0d74906405987ee29f40634049a7ca0be2017c4ff293a12a42c594c8800f001c0248d4f005e0f5405f8cd0805f01246a78007088e00bc78c80971e2900be08d80490c820fdc6a780070f3219d42218447016600bc1a5907909c601642d191490f421ea43d187470ec2486408e809b230a1bac88b409ba936594c112809a823b473437580748137555c66e94412972038434a920d2d22040202ccffb1c5e469c8e99189214a4c341e5824900ae100c08b87a10e8a08940bb8059013500be08e8ffb23a64624873802f03020c0c201411d823a1bac69d8ff71272461208ec29f222e24e485b411b87aa001c05f4049800e111c0a140078092110c08680070233030c067847b08da0712086c4690039012600384470d7e01ca003c443088e0a0c06c8007009a0124223844305060f7c06c8007097a0e0ca1784e4800f103c20886bf1f5e13840038119021a01d401894a50b3a1e843d487a50f461d1c3b09249243252ec88e92572229043608d86eb233646e483f8457060a0434457411b8dd6046c01894a50b3a1e843d487a30f6e1d1c3fe8761243252ec8bf8e7528ce425c27784ab2319046e837906908ae3f1a08cc0050dd63c3c7818457060a043445786eb1d6904361b783911821)))) (q (q (ReplayFast.packedGroup 6 0x45c002801f0abe3c5c010816f246e11ec96e903105063aca010c0ed0d72226c3f6889907ee021c74d80670042324402b4021806a3a6c01d82e11e56168c12587a70fbe1e843e483b306c20e7c36383710e523acc0558ea50042169423d931b0aea442a010c08d0f2e0aec2f986370b7600843cf408d82a60a940ef40678f0e0fdc0438035014604ec0e08d0b0316082c02b816306c2061201ec03d0046030c280802900ce015c4bb816f045611ec33d808c80cf026c00f403d803e0d2c0b5401f87ee00e407680871886007c027802901da030c152845b04c601bc0be8cf70471007e1fb804f005203b400e801f245e00f41fb8066803f015c00f968124ea01fe1cd80dc803f015c1fb807f086a0edc23b8479266a4d8c291801e811b0d6c35a404f809e03b41fb82a500ce030c039826300de05f411c861507f5019e01c80871885013e1fb803901da00540438c43007b01cc027402f805e0284033828500674f94152802f00ce0a5414b8293011a00cc02583e3007a0d941b6836b05963162019c06727ca0a5c1498295054a00bc04684e100020f7c05c8e3d089e15742af853b185e00f41b5803306c902e644b80b9082612acafa836500f502e638b870d08e102360008f3b084e0f84386855d0826356a017c40f0b9a019c27082a500ae1cbc01780c32462125c5fc87e70fd622543f0844d08a614d429d8421154e25e446196b118f500be15293e5007e103c3cc85cd00ce015c2708001089a114c95f85350a7600bc269884f011a0c641c080cd0cf25872033c0670f3202e2033c0d9054a035c064828300ce0224aca81ad23ba0a9400380d70192019c000817906d60c7c04482e12bea58ac94983f7000a00c41259357058502e600380a18002106a033c001007a36dc1b6836b06260c6c164801900cd0216061805701820f24a6c8b7a802b0284042834b1146005427584e7112e260200ac015010a59641c0847b0172021401c808712dd021602b80f90046228c050814d029e02140e880c503ae034c15180ef04310216063805701f2008c050814f2462228c042834b019647f48fd958d003a29dc1a0810f12d230e41ef81c68197015c07c80230142228c00e814f029a006456582a304ee0a12063c05701f2008c05088a3010a0d2c27280d90a76053c00e8235153e20ac12b40a181b2079c29d805701f2008c0f3851d114600744068015070248bc23e934d005225645824085802a228c1c093e909c20004917847d0ab6216490288a30696493c16495450702005402b810b0176034c11091b280bf184c90840598cf2066202bc05716c2016402f889716bd017e02b8b6100b228c4042802901865a5c5ad84e10cf206645ae40599542015c5b0808501962d7427080c716be2d6c02c804916b2030c02f86c503d2038440b82f9050e00a433c91c92396182c72980a1238e173c06a86910f7e41c4535827516910356042805716c2030c0658b5d09c200a45ad867900b2387c0638b5f00922d6430981e901c20be410f87310d8a017c1f785410ede2d2408082752921032e06180c716be2d6c02c804916b2184c01481f314610166014805716c22d6c33c80c716be0214061873103d211d45ac842916ba1a5402c9310818f02141fb8a7d00ae2d8429a8a31018607a49ee8b5908ea017c05f80cb1fed017e02f8aa10a622d6a02fc05716c203645ad8525275a2d7a02bc0570a562d6a02bc0c303d211f402b84211352031a02bc05715420364014805f018607a4116873116b619e4ac78a0880bf28c402b8aa1005204d42a880c301b23384937853916b62d7c33c81991a422d7459b86a91302137490e8009004d015e07181b923ba03546c18b5f0d8a030c0f4847d0052035402f8d8316be243c3e88b0f25462164442920510ae1f4c116808507ee1cc44a58149084212242348b5901c2184c50087dd282e494c212842300ae174405b849307d61d6c5ae8803293632941978b3681c7030c0f480e52546215443f80e3169203ac5af802904de2d6a072c0e3169203ac2908b5e81c700a40f486c712a62d6a06ac26703d2030c13a80bd161d02160f480c316ae11ec04280390ace021c78b40cb82762d6a063c04916b102f65fd855a817729dc00e40b384f64edc25b40b1804602240a085aa8147087c10e816e81231ca40c695cb0de608c419581e0811753c41778e490d4a106c1ef83e103b612dc2518e44810704645198b6711b206ca03dc31523e6008a031c8f1004500f66d9831d004500de34a84ca805b155442a887f2502214c3ea852f0d8e0e5c3c7941f19c64a9c30e80238132018c01189611649008e59580630d0e022c01b92e9166601ec04187e70f0a030c01e802d0bca032cae980231581022e0168089006e2ccc061803d046e4ba40fb86f702ee059403d80631fea13842d58bd68107030c39c8237005a0ecc7029692806f2ccc01b803d00c61a1c0168237143a084452695830a621a248e8853514a1020635683ee805b01ec1d98063005a10a459980812b062cb2040c06300f600b4974872f166610a422a81b907ee08dc1d980a301022f5cabf8b2c810308ac1de87e7112a20f43c28165267e5ac40d182fd28260f3c02b806d0b9e0fc43bd9240805b00b40318a4b166601ecb4b84e102e100b6599872f010206e403d83f7046e08ac1d180e10186) (ReplayFast.packedGroup 6 0x28f44688615001a11f4014854b0ab6055415380bd262a165c2e78853250e1f545e4805500ed00c60228764804f002c3a092970b7a4ccc2708a1b146e02c44bd80c3005228ec51c8869145900962cd800100a1006633d8df9012d005e1d1847d045a1cb433c95670a560f1434682552d52214c35786df0c6a0fba006c22d045205ba005c01d00162c6c01480c3001a16f46ab8b19162e28a402c8b14801b0084588400b803a2c54514800b15320034011808907ad003611c800b1532030c23e822d001a2c2c195802d1619003611c800b153214b4061873708fa04ec116855910ae1e141bf802880172c54514819b0a56215c429883d108600a46908b0b11762c64005803706c2260458b400b805234845858239045a030c39b80230d0e566409f8b1700024fa2003d33d0fd61f843c9839b0a621b142df8cbf097607e2001c2e30006001c005841b0065000e0198017005200344388003007a002c1fb82e30a3a00041708135050a099c01282a5004e55cc12e80190116013481d804b07be127cafa80b2804f00cc001803d001a04d428e8017005200941528871109e000437d85830b160984aa28ac715d900660619195003205bc05e8a28804b007402b8a772a8a01e496f9362803300a4061919505da0d5c05e8b0a802f00cc001803d09c9000e006800b00660b8c00083110a2e000c27085351b26005c017844d00960f7c190848c802f110420d40038002003400b84e510e2213c28b800b00660b8c29e8fab054a000c142828101160f9c405837a802f00041858033003a02ec0178026801b00040a6814f001a007400c8acb02ba03cc02b853b0a3a04d4142804d04ea09dc04682a300f23464901400d800205340a781d9001a49f438884090a760134000814f05160764006927d029a1c442048539050a38f4226400d8a76139429c853b00160b8c01980010006022c1428e3d089a0f5402680be80170b8c000922500160c2c006814f03ba14ec22684e5008e009c1528285290a279c96084cf10922322006c033002e00bc00e800b00b6138495c82e3244a1544427803f00020c2c3cc83f705c200c464a8025257e0dbc22a8035001a0b849ab929305c2092c3d48827090203ec7a48f750f963d9201acc95252600149ab8ebb0f963bca018c001002e00cc017800b09c20b8c912887118d6154428b830b06961e642e683f70a3a0b8409a8283088a4a6408a85ef013e044422a800d00624d5c7768ea11d5602747774031878e4a4c9ab803104961e843d48747104e40d4240847f0c7e20b407e80351a0e40a480b90190cb240da01ac03100d600a46ac95cd169a2aa458b826912fd005e0058871109e145c01f805b00020c2c91284e5006a009c030807b002e1bbc0b48717039e019a03dd2250016016c000830b09ca00d401383c100c22b7c438884f0a2e4a6403d85c30b821c9429f83e480f71134272803f00ce01ec0ba92b1054a023a03dc4df04321c7428392f080cf082410784df0e2e0e2c37d4061825258f43f9403590e2145c02d922711c2171426f89ef025205fa005c033007a00d40238799244a139400588712d72379465240478b8a27bc0ec81d3159613940b98c2a806b00d43cc807b00b630ec47c4035a44a000401a8047029e0a149588060806b1e6403d812705c600d4141827b1c8a018472484e480c3489401983f700020b842268061001b4d5c0064035850a360c0ee853c8037030c04a864500365aa2019c4eb0042030c3958001026a139c01a8b69005219e4019830f249e019a01ac02101861cac2af8001026a00d403fc97b00cf2da401481b314662ce433c88e8806b0004185801d049e0a6405d8009184900ce1e180212cb2030c01c90e9220218f48814013804206ca000c0890066362401980d90ea600d400e82330002012c07a815708820f7c009400180660da403f80d9003a32841e08285292e13940b98ca500022b7c10187f1258e1b549bb40018066036401a82850002019a03fc033003a0f0499940678436106a019c035006600f601780ac806700cc01a80890002008c01e801d04661a1c8f9841b00b648e40c481a9160630ea01ec6870046022401982a500ae036c03381350b6247cc093807f050a29dc13c827522de30e40ae808d06b2291401e408d81860f141e78a3c80ff0a0c06982d705f6095a033c79906a100ce01a8023000e23dc142807b210609cc01980da807b015c92180db24e900ee8a28b7a806b022401a800714320494275853b248d00d60438023006a1a1c01c80d92526325450182850076001488680750fde5b143fd403b8732114402b8605015e172a01ac53b09d5008600f83f7007200f401080c30a0200a401a8057007605bc1c082272c3a19e41c9403b803e00f401083f70072030c2808029006a00ec02b847b21ca005406e839b00e900ee02b8029018614041a581e502de089cb0e8679070900d60618731054a0f0c03a897b069600d411882390d2e18543cb86df0d7500d6061873100de11ec5148a2d075248fc30a86971106162444a86dc804300a407683f70072021c7958021079a3cb2010c3f7010e007c010834b0786001402b801500fd008633a80ed007a0fdc0438039006a0c441868f2b000a3afc5638f2100421bac793402187ee00e404380ed007a3a6c01d82e11e56168c12587a52492)) (q (ReplayFast.packedGroup 6 0x240008005155a001c5c2802900262d446fe82a50cf224ac0be80c30e560ab4005861501be22ec5c9852500b206845c6854316861aa40b980170c12182c00d92a7072a008c00ec3611301006e06f83a5115222840fd92870a66058445286930d221d6200bc0c30e561bb445487e10d7a122426f401380520ab406180d91176000c6458b93026a0164831803d1719000e11980d9277a000c6454001800e001400081b90a2a05f4061872b055a00240c692e1027621549408ce303c2004c1ce8023065620fc11840138186001c00280010012063409d81b90a2a0ab40be872b25c221549408ce303c20a94005861510a64a1c3258c3103e203a40684001800a000400480c30026013423e82a50016006c06f8016803706e40c78197032a2e4c5a884310daa0e2c9db862b1062186c23180f1071a1284ac880a71c8a0f7c06b92b0802f06e400280c30026131c23e8b85057e001c15680090752185400b864b0f1a4a1c24a829102c605941268b43001e26ac0584017818618540dc82ad072e46ac5a8832b003a2d0c5c981630a8e1b141ba884b2739004e061872b0372001c00282ad00020024009892b002a002c30a80df002e006c0168b930d8a007c5a8802123560cac5a185430051008606182ad12561b1400f80df0c2a0ea439583f71f7a02d405b802700421e3444088a1039a1924a1992a724661e242da86090d5a19549e6402181be18541d492871086125495284fb02be17ec380401f81be18541d4872b072e007c081876f0ee24a1c3ea8533092a21fc1488161004100b606f892b055a030c00e8b511bfa0e5c00f80278f2204ec5c2401f872e037c30a83a90e5601ac00f87c50fb222a40548291004348cc135401f8f2607ec0bb8ce2803b037c061861503720ab46c18267008a0dd43e281630f262d0c5c2832b2356192a00dc0df000a24ac00382ad0186065c0c88193032a2e4c5a88d83008a1f149438777110204040819433016e01ac3a287a12ce9005e0dc84c6802b0a94004401387ee030c01680350aaa2164442920510a64a1c297872b0c2a01044b2830701be4a94a1982910b2e16e4a2287b90f5e486466c85db06ae1a5c0344005802a005c0098009000a000400380a300360bc494b802912f62cf434b83a701861cc4017869d0016185425a85bd0d8a2e0a00dc1b912f60f0c1a5851d018600a4398801d0de62a5c09d801b166a13840d88fab201100760148091078625ec1a580c3167a4a5c34b81630e6200bc34e95b7241a002c453889b0dea06ec07340178012004c4bd83c30696030c01487310002001c00b801501464a5c2de82a509c2002c30a801b031a2cf45c18b8101be1b143ff401b81861cc454b813b29422cfa00ac007001200a40008741252e16f499984e10029005e0048741002e0bc49998aa6802f00240098029000e028c33c897b018600a43988b3d0db20e9c34b82a5025e002a00ac0c315562a9c02c8aa88027026c00440058d7e0022000c009000a0084000809916d225ec5f74005800e0ab40008009003e01cc0618b6f03662a8c48a8555005a005c5a540018002001402781b2800b000400380870072004c002807500de0252009c0010072030c014802116de025402e801a80030084004853b0aca030c014873101b247ac09a807f0001002600a8013002a001c0148009003a015c0fa95d1031900560048015004e0076b4b802f0039009e00a8009046a00a40038057018657b43f488850fca21fc3f5881d0eee1f9c3c287e3125a0d7c1138739074614ec7f18b4b004e033c0418b670c264514a6c83b500be14cc049806d014a1a541bb815f030d009e7f186010052030c9ee8b6d04de2da200ac029000e015c06195ed0fce22544968009002a2a8c55386790bca34d4554955f15390056014800700ae030caf687eb0fc21f9c44a892d06be00241138739073657445b4801516ea4f742148b831702334c461875505fa414cb5880b500a500563f4888501861ce423a861300be2a2c36887e510fe1f8c1d186c501022142004c00700ae002400a8aad005257445c2401580ae00541af8028802b015c11380c317f21fac42d802703360632004c05701860054018817d2022303c06c8009071e1f8c9438045050900261a580091d2900c602b8007006225640144031802a015c061847d00ca0eac295839926c6008c1a582b10013002464b401580ae030c018801508fa31e40c6401580622e1402680150186015c0038227265a1f9443f87eb0fc21f9c3c2810d018610842188b930d8a501c29284fb09ea07bc9cb4031800e06e400a80490792030c02b8739020e01b403792751256089c99687e9110a1fac40e83a3010a2dec01d888b13f2017c30994650c1601f42db80308077030c01d817c808b099c13a92a5001500ce003802906ae030c1768033007f2414008403da7d22d0a01bc00d006b0a94005400d818607d447380ff0021001e0068006802f0a940b3800a800f00a402b8007147a05bc0618017146d001e003800d854a003401b400781861cac0b78057045600f4b498035143600fc51d8007146d00fe061816f0a6a4f745458a34806b015c0b780c30e5600f4b4987e510fe225c0148035146d00f602b839b01ed00de0108a32806b09bc51d4033818611f48ca4027898e4a8a006c02707ee002c0b780df0186) (q (ReplayFast.packedGroup 3 0x11f4032840d001d004606181e108fa0042001c0c3001600a401180630cf601c428e855715f20d0c42b8855072a225443f86b9003218f4008800327d208f449187d08023030c0f08909002100060098007001200140008036801b00340098007000a0ab400480c30052005c011806306d20ae4152802b004a11f42ad800b02ee2b4457888530752185406f80bd092a1824482928700860a9a00bc013000e00a40028009006a030c00b847d00ca348411840178186164401f8230801b004c0008007000a0024152800b005200cc006823301b222ec9de8003191614742cd813506d21c84167950f02ba55b496393728027) (ReplayFast.packedGroup 1 0x30c0038009000a0ab43958013001a00a400080150016185445d800306560d8400e82f70022003ca8a963710a61abc299400f8186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32248 : (runProg 6 (evenMask 217) (s32248,get4 s32248 0) p32248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h44 h62 h76 h82 h84 h86 h88 h94 h99 h102 h104 h106 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32248 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,Z7159,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z4879,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1825,(R Z5633 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2743 113),(R Z6588 u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3826,(R Z7567 u94 94),(R Z189 u76 76)⟩,⟨Z1075,(R (R Z5034 u76 76) u124 124),Z1075,Z1075⟩,⟨(R Z2052 u38 38),(R (R Z5845 u106 106) u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2989,Z6721,Z2989,Z2989⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4198 u20 20) u84 84),Z7686,(R Z377 u24 24)⟩,⟨Z1304,Z5183,Z1304,Z1304⟩,⟨Z2327,Z6091,Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R Z6853 u99 99),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z579,Z4694,(R (R Z7776 u99 99) u104 104),Z579⟩,⟨Z1491,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z6410,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,(R Z7009 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R Z7334 u99 99),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R Z4911 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,(R Z5710 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R Z6634 u44 44) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R Z7614 u104 104),(R u65 Z225 65)⟩,⟨Z1174,(R (R Z5062 u20 20) u84 84),Z1174,Z1174⟩,⟨Z2122,Z5931,Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z6769,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4228 u20 20) u84 84) u106 106),(R (R Z7707 u44 44) u94 94),(R u1 Z426 1)⟩,⟨Z1343,(R (R Z5222 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u62 Z2351 62),(R Z6135 u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u127 Z3260 127),(R Z6875 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4756,(R Z7797 u104 104),(R u15 Z634 15)⟩,⟨Z1553,(R Z5452 u124 124),Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R Z6476 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,Z7067,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R Z7382 u104 104),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1955 102),(R Z5761 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2876,Z6660,Z2876,Z2876⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3995,(R Z7642 u94 94),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1257 u17 17),Z5109,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2155,(R Z6011 u44 44),Z2155,Z2155⟩,⟨(R u63 (R u62 Z3125 62) 63),Z6817,(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩,⟨⟨Z478,(R Z4396 u106 106),(R Z7733 u99 99),Z478⟩,⟨Z1388,(R (R Z5242 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6162 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3300 127),Z6898,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z688,(R (R Z4778 u20 20) u84 84),(R (R Z7821 u104 104) u118 118),Z688⟩,⟨(R u88 Z1650 88),(R Z5540 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2621 113),(R Z6522 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,Z7114,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R Z7446 u104 104),(R u65 Z117 65)⟩,⟨(R Z966 u84 84),(R Z4991 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5818 u106 106),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u113 Z2940 113),(R Z6688 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4104 u76 76),(R (R Z7668 u44 44) u104 104),(R u15 Z309 15)⟩,⟨Z1288,(R Z5150 u106 106),Z1288,Z1288⟩,⟨Z2273,Z6062,Z2273,Z2273⟩,⟨(R u62 Z3190 62),(R Z6833 u94 94),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4564 u106 106),(R Z7754 u44 44),(R u15 Z517 15)⟩,⟨Z1421,(R (R Z5264 u20 20) u84 84),Z1421,Z1421⟩,⟨(R Z2501 u104 104),Z6278,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3357,(R Z6980 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z719,(R Z4831 u106 106),Z7841,Z719⟩,⟨(R u102 Z1751 102),Z5574,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2679,Z6555,Z2679,Z2679⟩,⟨Z3613,Z7133,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R (R Z7165 u44 44) u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z4885 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1834,Z5647,Z1834,Z1834⟩,⟨(R u62 Z2755 62),(R Z6602 u104 104),(R u62 Z2755 62),(R u62 Z2755 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3831,(R Z7578 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1141,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1141,Z1141⟩,⟨Z2083,(R Z5855 u124 124),Z2083,Z2083⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6729 u118 118),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4207 u20 20) u84 84),(R Z7691 u94 94),(R u88 Z391 88)⟩,⟨(R u18 Z1308 18),(R (R Z5208 u20 20) u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2331,Z6106,Z2331,Z2331⟩,⟨(R u63 Z3242 63),(R Z6858 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4714 u124 124),(R (R (R Z7780 u99 99) u104 104) u118 118),(R Z589 u44 44)⟩,⟨(R Z1495 u94 94),(R (R (R (R Z5296 u20 20) u84 84) u106 106) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2533 113),(R Z6430 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3445,(R (R Z7017 u44 44) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z7343 u94 94),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),(R Z5715 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),(R Z6639 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R Z7623 u44 44),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5067 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2131 u106 106),Z5954,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6782 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4238 u20 20) u84 84),(R (R (R Z7713 u44 44) u94 94) u104 104),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z5227 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u62 Z2358 62),(R Z6142 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u63 (R u62 Z3265 62) 63),(R Z6879 u118 118),(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4763,(R Z7802 u104 104),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5510,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6494 u94 94),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3495,Z7095,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R (R Z7390 u44 44) u118 118),(R u65 Z68 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z4969 u76 76),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5766 u124 124),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z2884 u24 24),Z6669,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4028,(R Z7647 u44 44),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1264,Z5116,Z1264,Z1264⟩,⟨(R Z2162 u44 44),Z6019,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3137 63),Z6821,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z484,(R Z4444 u106 106),(R (R Z7739 u99 99) u118 118),Z484⟩,⟨Z1393,(R (R Z5247 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6167,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,Z6961,Z3319,Z3319⟩⟩,⟨⟨Z692,(R (R (R Z4782 u20 20) u84 84) u124 124),(R (R (R Z7825 u44 44) u104 104) u118 118),Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5547,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6530 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R Z7118 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R (R Z7459 u99 99) u118 118),Z141⟩,⟨Z1037,(R Z5008 u76 76),Z1037,Z1037⟩,⟨(R Z2029 u99 99),Z5824,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u113 Z2952 113),(R Z6696 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4124 u20 20) u84 84),(R Z7672 u104 104),(R u79 Z335 79)⟩,⟨Z1292,(R Z5165 u106 106),Z1292,Z1292⟩,⟨(R (R Z2293 u76 76) u124 124),Z6070,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u62 Z3196 62),(R (R Z6837 u94 94) u118 118),(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩,⟨⟨(R u15 Z531 15),Z4632,Z7758,(R u15 Z531 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z5270 u20 20) u84 84) u106 106),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R Z2505 u104 104),Z6302,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3375,(R Z6984 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z723 u94 94),Z4849,(R Z7852 u118 118),(R Z723 u94 94)⟩,⟨Z1782,Z5598,Z1782,Z1782⟩,⟨(R Z2696 u84 84),(R Z6562 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3617,(R (R Z7138 u99 99) u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3668,Z7169,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z752 79),Z4894,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1859,Z5655,Z1859,Z1859⟩,⟨(R u63 Z2811 63),Z6616,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R Z7590 u104 104),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R Z5048 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,(R Z5866 u124 124),Z2096,Z2096⟩,⟨(R u63 Z3019 63),Z6740,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z406,(R (R Z4212 u20 20) u84 84),(R (R Z7695 u94 94) u118 118),Z406⟩,⟨Z1330,(R (R Z5212 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2341,Z6120,Z2341,Z2341⟩,⟨(R u127 Z3250 127),Z6862,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4738 u76 76),(R (R Z7787 u44 44) u99 99),(R u15 Z619 15)⟩,⟨Z1503,(R (R (R Z5301 u20 20) u84 84) u124 124),Z1503,Z1503⟩,⟨(R u113 Z2538 113),(R Z6443 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3455,(R Z7021 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3706,(R Z7357 u44 44),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z786 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),Z5728,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,(R (R Z6646 u104 104) u118 118),Z2855,Z2855⟩⟩,⟨⟨Z244,Z3882,(R Z7633 u94 94),Z244⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2141,(R Z5986 u94 94),Z2141,Z2141⟩,⟨Z3086,Z6789,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4246 u20 20) u84 84) u124 124),(R (R Z7717 u94 94) u104 104),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z5232 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u62 Z2367 62),Z6147,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u63 Z3269 63),Z6889,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4769 u20 20) u84 84),(R Z7808 u44 44),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5519 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6506 u94 94) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3501,Z7106,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7426,(R u1 Z89 1)⟩,⟨Z935,(R Z4974 u76 76),Z935,Z935⟩,⟨(R (R u102 Z1975 102) u118 118),Z5775,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6676 u44 44),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R (R Z4055 u20 20) u76 76) u84 84),Z7651,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1273,(R Z5131 u106 106),Z1273,Z1273⟩,⟨Z2218,Z6030,Z2218,Z2218⟩,⟨(R u127 Z3164 127),Z6825,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4470,Z7744,(R Z506 u76 76)⟩,⟨Z1398,(R (R Z5254 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2454,Z6246,Z2454,Z2454⟩,⟨Z3323,Z6970,Z3323,Z3323⟩⟩,⟨⟨Z702,Z4816,(R Z7829 u104 104),Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5561,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R Z6541 u104 104),Z2658,Z2658⟩,⟨Z3572,(R (R Z7123 u44 44) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3799,(R (R Z7469 u44 44) u104 104),(R Z162 u20 20)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5016 u76 76),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2038,Z5829,Z2038,Z2038⟩,⟨(R u113 Z2958 113),(R Z6702 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4160,(R Z7678 u44 44),(R u79 Z344 79)⟩,⟨(R u18 Z1296 18),Z5169,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2313,Z6078,Z2313,Z2313⟩,⟨(R u62 Z3200 62),(R Z6841 u104 104),(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4656 u106 106),(R Z7762 u44 44),(R u79 Z556 79)⟩,⟨Z1452,(R (R Z5274 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z6322 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3393,(R Z6989 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z732 15),(R Z4857 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,(R Z5606 u124 124),Z1788,Z1788⟩,⟨Z2700,Z6567,Z2700,Z2700⟩,⟨Z3632,Z7151,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,Z7322,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R Z4899 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5688 u106 106),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u63 Z2821 63),Z6627,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3863,(R Z7604 u99 99),(R u1 Z211 1)⟩,⟨(R u88 Z1161 88),(R (R Z5058 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2107,Z5895,Z2107,Z2107⟩,⟨(R u63 Z3030 63),Z6744,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4222 u20 20) u84 84),(R (R (R Z7700 u44 44) u94 94) u99 99),(R u1 Z415 1)⟩,⟨(R Z1338 u82 82),(R (R Z5217 u20 20) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2345,(R Z6127 u94 94),Z2345,Z2345⟩,⟨(R u127 Z3254 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4749 u76 76) u124 124),(R (R Z7792 u99 99) u118 118),(R u15 Z630 15)⟩,⟨(R u62 Z1513 62),(R (R Z5307 u20 20) u84 84),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u49 Z2543 49),(R Z6458 u99 99),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,(R (R Z7029 u44 44) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R (R Z7363 u99 99) u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z794 79),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1906 102),(R (R Z5736 u106 106) u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2865,(R Z6654 u44 44),Z2865,Z2865⟩⟩,⟨⟨(R Z268 u22 22),Z3886,(R (R Z7638 u44 44) u94 94),(R Z268 u22 22)⟩,⟨Z1236,Z5104,Z1236,Z1236⟩,⟨Z2145,Z5998,Z2145,Z2145⟩,⟨(R Z3095 u44 44),(R Z6807 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z471,(R Z4344 u106 106),(R (R Z7724 u44 44) u94 94),Z471⟩,⟨Z1376,(R (R Z5237 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u102 Z2383 102),Z6155,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3273 63),(R Z6894 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,(R (R Z4773 u20 20) u84 84),(R Z7815 u118 118),Z671⟩,⟨Z1629,Z5534,Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R (R Z6514 u44 44) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3519,Z7110,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R Z7432 u118 118),(R u1 Z101 1)⟩,⟨Z961,(R Z4980 u76 76),Z961,Z961⟩,⟨Z1989,Z5783,Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R (R Z6683 u44 44) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4092 u76 76),(R (R Z7658 u99 99) u118 118),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1283,Z5140,Z1283,Z1283⟩,⟨(R Z2237 u99 99),Z6042,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u62 Z3182 62),(R Z6829 u94 94),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z510 u106 106),Z4500,(R Z7750 u104 104),(R Z510 u106 106)⟩,⟨Z1406,(R (R Z5260 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2478,(R Z6258 u99 99),Z2478,Z2478⟩,⟨Z3328,(R Z6975 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z710,Z4821,(R Z7833 u44 44),Z710⟩,⟨(R Z1735 u38 38),(R Z5567 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2670 u20 20),(R Z6550 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3595,(R Z7127 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3813,(R Z7479 u44 44),(R Z167 u20 20)⟩,⟨(R u86 Z1053 86),(R Z5030 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2048,(R Z5835 u124 124),Z2048,Z2048⟩,⟨(R u62 Z2977 62),(R Z6711 u118 118),(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨Z354,Z4176,Z7682,Z354⟩,⟨Z1300,(R Z5175 u106 106),Z1300,Z1300⟩,⟨Z2318,(R Z6084 u44 44),Z2318,Z2318⟩,⟨(R u63 Z3232 63),Z6847,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z568,Z4676,(R Z7768 u118 118),Z568⟩,⟨Z1470,(R (R Z5287 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z6338,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3399,Z7000,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z737 15),Z4864,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1819,Z5614,Z1819,Z1819⟩,⟨(R u49 Z2718 49),(R Z6579 u99 99),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3639,(R Z7155 u104 104),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7160,(R u1 Z4 1)⟩,⟨(R u79 Z745 79),Z4880,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1828,Z5638,Z1828,Z1828⟩,⟨(R u113 Z2744 113),(R Z6591 u99 99),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3828,(R Z7571 u104 104),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5037 u76 76) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2053 u38 38),(R Z5847 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),(R Z6724 u104 104),(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4199 u20 20) u84 84),(R Z7687 u118 118),(R Z378 u24 24)⟩,⟨(R u18 Z1305 18),(R Z5185 u124 124),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2328,(R Z6094 u118 118),Z2328,Z2328⟩,⟨(R u63 Z3238 63),(R (R Z6854 u99 99) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z586,Z4696,(R (R (R Z7777 u44 44) u99 99) u104 104),Z586⟩,⟨Z1492,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z6422 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,(R Z7011 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R Z7336 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R Z4913 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,Z5712,Z1885,Z1885⟩,⟨(R u127 Z2840 127),(R (R Z6635 u44 44) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R Z7615 u104 104),(R u65 Z226 65)⟩,⟨Z1181,(R (R Z5063 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2125,Z5939,Z2125,Z2125⟩,⟨(R u127 Z3057 127),(R Z6772 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4231 u20 20) u84 84),(R Z7709 u94 94),(R u65 Z434 65)⟩,⟨Z1345,(R (R Z5223 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2352,(R Z6136 u99 99),Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R (R Z6876 u44 44) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z643,Z4757,(R (R Z7798 u44 44) u104 104),Z643⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5492 u106 106) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6482,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3489,Z7070,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7387,(R u65 Z63 65)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R Z4966 u76 76),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨(R u102 Z1957 102),Z5762,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2881 u24 24),Z6662,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z276 86),Z4004,(R Z7643 u99 99),(R u86 Z276 86)⟩,⟨(R Z1259 u17 17),Z5111,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2156,(R Z6012 u44 44),Z2156,Z2156⟩,⟨(R u63 (R u62 Z3126 62) 63),(R Z6818 u94 94),(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩,⟨⟨Z480,Z4400,(R (R Z7734 u99 99) u104 104),Z480⟩,⟨Z1389,(R (R Z5243 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6163 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6900,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z689,(R (R Z4779 u20 20) u84 84),(R Z7822 u104 104),Z689⟩,⟨(R Z1655 u94 94),Z5543,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2622 113),(R Z6523 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3540,Z7115,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R Z7448 u44 44),(R u65 Z126 65)⟩,⟨(R Z967 u84 84),(R Z5004 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z5819 u106 106),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u113 Z2943 113),Z6691,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4108 u76 76),(R Z7669 u104 104),(R u15 Z320 15)⟩,⟨Z1289,Z5152,Z1289,Z1289⟩,⟨(R (R Z2290 u76 76) u106 106),Z6063,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u62 Z3192 62),(R (R Z6834 u44 44) u94 94),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u15 Z518 15),Z4574,Z7755,(R u15 Z518 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5265 u20 20) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2502 u104 104),Z6280,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3359,Z6981,Z3359,Z3359⟩⟩,⟨⟨(R Z720 u94 94),(R Z4836 u124 124),(R Z7843 u44 44),(R Z720 u94 94)⟩,⟨Z1754,Z5577,Z1754,Z1754⟩,⟨Z2685,Z6556,Z2685,Z2685⟩,⟨Z3614,Z7134,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R Z7166 u44 44),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z4886 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1837,(R Z5648 u124 124),Z1837,Z1837⟩,⟨(R u62 Z2764 62),(R Z6603 u104 104),(R u62 Z2764 62),(R u62 Z2764 62)⟩⟩,⟨⟨Z194,Z3832,(R (R Z7581 u94 94) u104 104),Z194⟩,⟨Z1142,(R Z5042 u76 76),Z1142,Z1142⟩,⟨Z2084,Z5857,Z2084,Z2084⟩,⟨(R (R Z3016 u106 106) u126 126),Z6736,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4208 u20 20) u84 84),(R (R Z7692 u44 44) u94 94),(R u88 Z393 88)⟩,⟨Z1317,(R (R Z5209 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2338,Z6110,Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z6859,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4733 u76 76),(R (R Z7781 u99 99) u104 104),(R Z590 u44 44)⟩,⟨(R Z1496 u94 94),(R (R Z5298 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6432 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3446,(R Z7018 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R (R Z7348 u44 44) u94 94),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),(R Z5725 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6640 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,Z7629,(R u65 Z237 65)⟩,⟨(R u88 Z1218 88),(R (R Z5068 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2133 u106 106),Z5958,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3068 u124 124),Z6783,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4239 u20 20) u84 84),(R (R Z7714 u94 94) u104 104),(R u65 Z446 65)⟩,⟨Z1356,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1356,Z1356⟩,⟨(R u62 Z2360 62),(R Z6143 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u63 (R u62 Z3266 62) 63),(R Z6881 u118 118),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4764,Z7804,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5511,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6495 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3496,(R Z7096 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,Z7422,(R u65 Z70 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4971 u76 76),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5769 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2885 u24 24),Z6670,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u86 Z285 86),Z4032,Z7648,(R u86 Z285 86)⟩,⟨Z1265,Z5122,Z1265,Z1265⟩,⟨Z2189,(R Z6022 u118 118),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z6822 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z485,Z4448,(R Z7740 u99 99),Z485⟩,⟨Z1394,(R (R Z5248 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z6963,Z3320,Z3320⟩⟩,⟨⟨Z693,Z4813,(R (R Z7826 u44 44) u104 104),Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5548,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2645 u99 99),(R Z6531 u94 94),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3557,(R (R Z7119 u94 94) u99 99),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z146,Z3793,(R Z7461 u104 104),Z146⟩,⟨Z1038,(R (R Z5010 u76 76) u124 124),Z1038,Z1038⟩,⟨Z2035,Z5825,Z2035,Z2035⟩,⟨(R u113 Z2953 113),Z6698,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4140,(R Z7673 u44 44),(R u79 Z340 79)⟩,⟨(R u18 Z1293 18),Z5166,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6073 u104 104),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u62 Z3197 62),(R Z6838 u94 94),(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩,⟨⟨(R u79 Z550 79),Z4636,(R Z7759 u44 44),(R u79 Z550 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5271 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2509 49),(R Z6306 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R (R Z6985 u94 94) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z727 15),Z4851,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,Z5600,Z1783,Z1783⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6563 u118 118),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3618,(R Z7144 u99 99),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,Z7171,(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4895,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1860,(R Z5656 u106 106),Z1860,Z1860⟩,⟨(R u63 Z2814 63),Z6619,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3859,Z7596,(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),(R (R Z5049 u76 76) u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2102,(R Z5869 u124 124),Z2102,Z2102⟩,⟨(R u63 Z3023 63),(R Z6741 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4214 u20 20) u84 84),(R Z7696 u94 94),(R u1 Z408 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5214 u20 20) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2342,Z6121,Z2342,Z2342⟩,⟨(R u127 Z3251 127),(R (R Z6864 u44 44) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4740 u76 76),(R (R Z7788 u44 44) u99 99),(R u15 Z620 15)⟩,⟨(R u62 Z1504 62),(R (R Z5303 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u113 Z2540 113),Z6446,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z7024,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,Z7359,(R u1 Z39 1)⟩,⟨(R u79 Z787 79),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1900 102),Z5729,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,(R (R Z6647 u104 104) u118 118),Z2859,Z2859⟩⟩,⟨⟨Z247,Z3883,(R (R Z7634 u94 94) u99 99),Z247⟩,⟨(R u88 Z1228 88),Z5091,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2142,Z5990,Z2142,Z2142⟩,⟨(R Z3092 u44 44),Z6790,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4247 u20 20) u84 84) u124 124),(R (R Z7718 u44 44) u94 94),(R u65 Z452 65)⟩,⟨Z1370,(R (R (R Z5233 u20 20) u84 84) u124 124),Z1370,Z1370⟩,⟨(R Z2370 u38 38),Z6148,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3270 63),(R Z6890 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4770 u20 20) u84 84),(R (R Z7810 u44 44) u118 118),(R u79 Z659 79)⟩,⟨Z1606,(R Z5525 u106 106),Z1606,Z1606⟩,⟨Z2594,(R (R Z6507 u94 94) u104 104),Z2594,Z2594⟩,⟨Z3505,(R Z7107 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R Z7427 u104 104),(R u1 Z90 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4975 u76 76),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5776,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z2912,(R Z6679 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z290 86),(R Z4072 u76 76),(R (R Z7653 u99 99) u104 104),(R u86 Z290 86)⟩,⟨Z1274,Z5133,Z1274,Z1274⟩,⟨Z2219,Z6031,Z2219,Z2219⟩,⟨(R u127 Z3165 127),Z6826,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4484,Z7747,(R (R Z507 u76 76) u106 106)⟩,⟨Z1400,(R (R Z5255 u20 20) u84 84),Z1400,Z1400⟩,⟨(R Z2475 u44 44),(R Z6250 u94 94),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3324,(R Z6971 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z704,Z4818,(R (R Z7830 u104 104) u118 118),Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5562,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R Z6542 u104 104),Z2664,Z2664⟩,⟨Z3575,(R Z7124 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z163,Z3800,(R Z7471 u104 104),Z163⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5017 u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2039,(R Z5830 u124 124),Z2039,Z2039⟩,⟨Z2961,(R Z6703 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z346 79),(R Z4164 u106 106),(R Z7679 u44 44),(R u79 Z346 79)⟩,⟨(R u18 Z1297 18),(R Z5170 u124 124),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2314,Z6079,Z2314,Z2314⟩,⟨(R u62 Z3201 62),Z6842,(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4658 u106 106),Z7765,(R u79 Z557 79)⟩,⟨Z1455,(R (R (R Z5275 u20 20) u84 84) u124 124),Z1455,Z1455⟩,⟨(R u49 Z2515 49),Z6326,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3394,(R Z6994 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z733 15),Z4860,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1789,Z5609,Z1789,Z1789⟩,⟨(R u49 Z2701 49),(R Z6570 u99 99),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3633,(R Z7152 u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z7331,(R u65 Z23 65)⟩,⟨Z758,(R (R (R Z4904 u20 20) u76 76) u84 84),Z758,Z758⟩,⟨(R (R Z1867 u99 99) u104 104),Z5694,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u63 Z2824 63),(R Z6630 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3864,(R Z7605 u104 104),(R u1 Z212 1)⟩,⟨(R u88 Z1162 88),(R (R Z5059 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2108,Z5903,Z2108,Z2108⟩,⟨(R u63 Z3031 63),Z6745,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4224 u20 20) u84 84),(R (R Z7702 u94 94) u99 99),(R u1 Z421 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5218 u20 20) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2347,Z6130,Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R Z6868 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4751 u20 20) u84 84),(R (R Z7794 u99 99) u118 118),(R u15 Z631 15)⟩,⟨(R u62 Z1516 62),(R (R (R Z5308 u20 20) u84 84) u124 124),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u49 Z2544 49),(R Z6466 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,(R Z7030 u44 44),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3718,(R (R Z7365 u44 44) u99 99),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z810 u76 76),(R (R (R Z4932 u20 20) u76 76) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1907 102),Z5738,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2870,(R Z6655 u44 44),Z2870,Z2870⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z3907 u20 20) u84 84),(R Z7639 u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨Z1248,Z5105,Z1248,Z1248⟩,⟨Z2146,(R Z6002 u104 104),Z2146,Z2146⟩,⟨(R Z3096 u44 44),Z6808,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z472,Z4356,(R (R (R Z7725 u44 44) u94 94) u118 118),Z472⟩,⟨Z1377,(R (R Z5239 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u102 Z2389 102),Z6156,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3274 63),Z6895,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z677,(R (R Z4774 u20 20) u84 84),(R (R Z7818 u44 44) u104 104),Z677⟩,⟨(R Z1630 u24 24),(R Z5535 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2607 49),(R (R Z6516 u44 44) u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3521,(R Z7111 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R (R Z7435 u94 94) u99 99),(R u1 Z104 1)⟩,⟨Z963,(R Z4986 u76 76),Z963,Z963⟩,⟨Z2001,(R Z5784 u124 124),Z2001,Z2001⟩,⟨(R u49 Z2927 49),(R (R Z6684 u44 44) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z300,(R (R Z4096 u76 76) u106 106),(R Z7659 u99 99),Z300⟩,⟨Z1285,(R Z5141 u106 106),Z1285,Z1285⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨(R u62 Z3183 62),(R (R Z6830 u94 94) u99 99),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4502,(R Z7751 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1407,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1407,Z1407⟩,⟨(R Z2479 u44 44),Z6262,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3351,(R Z6977 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z712,Z4822,(R Z7836 u44 44),Z712⟩,⟨Z1736,(R Z5568 u106 106),Z1736,Z1736⟩,⟨(R Z2671 u20 20),(R Z6551 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3596,(R Z7130 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z174,Z3816,(R (R Z7481 u44 44) u118 118),Z174⟩,⟨(R u86 Z1057 86),(R Z5031 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2049,(R Z5838 u106 106),Z2049,Z2049⟩,⟨(R u62 Z2978 62),Z6713,(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨Z366,Z4178,(R Z7683 u118 118),Z366⟩,⟨Z1301,(R (R Z5176 u106 106) u124 124),Z1301,Z1301⟩,⟨Z2319,Z6087,Z2319,Z2319⟩,⟨(R u63 Z3233 63),(R (R Z6849 u99 99) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z573,Z4678,(R (R Z7769 u99 99) u104 104),Z573⟩,⟨Z1471,(R (R Z5288 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z6343 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3413,(R (R Z7002 u99 99) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z741 15),Z4865,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1821,(R Z5615 u124 124),Z1821,Z1821⟩,⟨(R u49 Z2719 49),(R (R Z6583 u44 44) u99 99),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R (R Z7156 u104 104) u118 118),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7162,(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z4881 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1830,Z5643,Z1830,Z1830⟩,⟨(R u113 Z2745 113),(R (R Z6595 u99 99) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3829,(R Z7573 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R Z5038 u76 76) u106 106),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨(R Z2054 u38 38),(R (R Z5848 u106 106) u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3013 u124 124) u126 126),(R Z6726 u44 44),(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4203 u20 20) u84 84),(R (R Z7688 u94 94) u99 99),(R Z379 u24 24)⟩,⟨(R u18 Z1306 18),Z5187,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2329,(R Z6095 u118 118),Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R Z6855 u99 99),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4700,(R (R Z7778 u99 99) u104 104),(R Z587 u44 44)⟩,⟨Z1493,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1493,Z1493⟩,⟨(R u113 Z2531 113),(R Z6423 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z7015,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7338 u44 44),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R Z4917 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1886,Z5713,Z1886,Z1886⟩,⟨(R u127 Z2841 127),(R (R Z6636 u44 44) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R (R Z7616 u104 104) u118 118),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5065 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2128,Z5943,Z2128,Z2128⟩,⟨(R u127 Z3061 127),Z6776,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4234 u20 20) u84 84),(R (R Z7710 u94 94) u118 118),(R u65 Z437 65)⟩,⟨Z1349,(R (R Z5224 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u62 Z2354 62),Z6138,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u127 Z3263 127),(R Z6877 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4758,(R Z7800 u104 104),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5501 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6486 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,(R Z7075 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z7388 u44 44),(R u65 Z65 65)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R Z4967 u76 76),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨(R u102 Z1959 102),Z5764,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2882 u24 24),Z6663,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u86 Z281 86),Z4018,(R Z7645 u104 104),(R u86 Z281 86)⟩,⟨(R Z1260 u17 17),Z5112,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2157 u44 44),Z6016,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 (R u62 Z3127 62) 63),Z6819,(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨Z482,Z4428,(R (R Z7736 u44 44) u99 99),Z482⟩,⟨Z1390,(R (R Z5244 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨Z690,(R (R Z4780 u20 20) u84 84),(R (R Z7823 u44 44) u104 104),Z690⟩,⟨Z1659,(R Z5544 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2624 113),(R (R Z6526 u94 94) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3542,(R Z7116 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,Z7450,(R u65 Z128 65)⟩,⟨Z969,(R (R Z5005 u76 76) u106 106),Z969,Z969⟩,⟨(R Z2027 u104 104),(R Z5820 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6694 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4122 u20 20) u84 84),(R Z7670 u104 104),(R u79 Z328 79)⟩,⟨(R u18 Z1290 18),Z5153,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6066 u99 99),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u62 Z3194 62),(R Z6835 u94 94),(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4624 u106 106),Z7756,(R u15 Z519 15)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R (R Z5266 u20 20) u84 84) u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2503,(R Z6286 u118 118),Z2503,Z2503⟩,⟨Z3372,(R Z6982 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z721 u94 94),Z4838,(R (R Z7844 u44 44) u118 118),(R Z721 u94 94)⟩,⟨(R Z1762 u106 106),Z5581,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2694 u124 124),Z6558,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3615,(R Z7135 u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,Z7167,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4890,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1844 u44 44),(R Z5650 u124 124),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6610 u44 44),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R (R Z7583 u44 44) u94 94),(R u1 Z195 1)⟩,⟨(R Z1150 u24 24),(R Z5043 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2089,(R Z5858 u124 124),Z2089,Z2089⟩,⟨(R (R (R Z3017 u106 106) u124 124) u126 126),(R Z6737 u94 94),(R (R (R Z3017 u106 106) u124 124) u126 126),(R (R (R Z3017 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4210 u20 20) u84 84),(R Z7693 u94 94),(R u88 Z396 88)⟩,⟨Z1318,(R (R Z5210 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2339,Z6112,Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z6860,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4734 u20 20) u76 76) u84 84),(R (R Z7785 u99 99) u118 118),(R Z591 u44 44)⟩,⟨(R Z1497 u94 94),(R (R Z5299 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2535 113),Z6436,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R Z7019 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,(R (R Z7351 u94 94) u118 118),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),Z5726,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6643 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,Z7631,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5069 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2134 u106 106),Z5959,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3073,(R Z6786 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4242 u20 20) u84 84),(R (R Z7715 u94 94) u104 104),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z5229 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2361,(R Z6144 u104 104),Z2361,Z2361⟩,⟨(R u63 (R u62 Z3267 62) 63),Z6882,(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4765,Z7805,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5517,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R Z6502 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3498,Z7097,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3742,(R Z7423 u94 94),(R Z87 u82 82)⟩,⟨Z917,(R (R Z4972 u76 76) u106 106),Z917,Z917⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5770 u106 106),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u88 Z2892 88),(R Z6674 u44 44),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u86 Z287 86),Z4039,Z7649,(R u86 Z287 86)⟩,⟨Z1267,Z5127,Z1267,Z1267⟩,⟨(R Z2212 u44 44),(R Z6023 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),Z6823,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z491,Z4452,(R Z7741 u104 104),Z491⟩,⟨Z1395,(R (R Z5252 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6234,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R Z6964 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z694,Z4814,(R Z7827 u104 104),Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5559 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R Z6535 u99 99),Z2647,Z2647⟩,⟨Z3559,(R Z7120 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z152,Z3794,(R Z7463 u44 44),Z152⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z5013 u76 76),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2036,(R Z5826 u124 124),Z2036,Z2036⟩,⟨(R u113 Z2955 113),Z6699,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4142,Z7674,(R u79 Z341 79)⟩,⟨Z1294,Z5167,Z1294,Z1294⟩,⟨Z2295,(R Z6074 u104 104),Z2295,Z2295⟩,⟨(R u62 Z3198 62),(R Z6839 u99 99),(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4642 u124 124),(R Z7760 u44 44),(R u79 Z551 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5272 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2510 49),Z6310,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,(R Z6986 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z730 15),(R Z4852 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,Z5603,Z1786,Z1786⟩,⟨(R (R Z2698 u84 84) u124 124),Z6565,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3619,(R Z7145 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R Z7172 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z4896 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1864,Z5660,Z1864,Z1864⟩,⟨(R u63 Z2815 63),(R Z6622 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3860,(R (R Z7598 u99 99) u104 104),(R u1 Z206 1)⟩,⟨(R u88 Z1158 88),(R Z5051 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2104,Z5879,Z2104,Z2104⟩,⟨(R u63 Z3024 63),Z6742,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4215 u20 20) u84 84),(R (R Z7697 u94 94) u99 99),(R u1 Z411 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5215 u20 20) u84 84) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2343,Z6122,Z2343,Z2343⟩,⟨(R u127 Z3252 127),(R Z6865 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4744 u76 76) u106 106),(R (R (R Z7789 u44 44) u99 99) u118 118),(R u15 Z621 15)⟩,⟨(R u62 Z1507 62),(R (R Z5304 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2541,(R Z6450 u94 94),Z2541,Z2541⟩,⟨Z3458,Z7026,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R Z7360 u118 118),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1901 102),(R Z5730 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2860,(R Z6650 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z249,Z3884,(R Z7635 u94 94),Z249⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5102,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2143,Z5991,Z2143,Z2143⟩,⟨Z3093,(R Z6791 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z459,(R (R (R Z4248 u20 20) u84 84) u124 124),(R Z7722 u94 94),Z459⟩,⟨Z1371,(R (R Z5235 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u102 Z2376 102),(R Z6150 u44 44),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3271 63),Z6891,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4771 u20 20) u84 84),Z7812,(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),Z5529,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2596 49),(R Z6510 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3506,Z7108,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7429 u44 44),(R u1 Z91 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4976 u76 76),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1977,Z5779,Z1977,Z1977⟩,⟨(R u49 Z2914 49),(R Z6680 u44 44),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4076 u76 76),(R (R Z7655 u44 44) u99 99),(R u102 Z291 102)⟩,⟨Z1280,Z5134,Z1280,Z1280⟩,⟨Z2225,Z6032,Z2225,Z2225⟩,⟨(R u127 Z3166 127),(R Z6827 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4488 u106 106),(R Z7748 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1401,(R (R (R Z5256 u20 20) u84 84) u124 124),Z1401,Z1401⟩,⟨(R Z2476 u44 44),Z6254,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3325,Z6972,Z3325,Z3325⟩⟩,⟨⟨Z706,(R Z4819 u106 106),(R Z7831 u104 104),Z706⟩,⟨Z1712,Z5563,Z1712,Z1712⟩,⟨Z2668,(R Z6543 u104 104),Z2668,Z2668⟩,⟨Z3589,(R Z7125 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3810,(R (R Z7472 u104 104) u118 118),(R Z164 u20 20)⟩,⟨(R u86 Z1051 86),(R Z5018 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2040,Z5832,Z2040,Z2040⟩,⟨Z2965,Z6706,Z2965,Z2965⟩⟩,⟨⟨Z349,Z4168,(R (R Z7680 u44 44) u118 118),Z349⟩,⟨Z1298,(R Z5173 u106 106),Z1298,Z1298⟩,⟨Z2316,(R Z6082 u44 44),Z2316,Z2316⟩,⟨(R u62 Z3202 62),(R Z6843 u44 44),(R u62 Z3202 62),(R u62 Z3202 62)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4660 u106 106),(R Z7766 u118 118),(R Z562 u76 76)⟩,⟨Z1456,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1456,Z1456⟩,⟨(R u49 Z2518 49),(R Z6330 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,Z6995,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z734 15),Z4862,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1791,Z5612,Z1791,Z1791⟩,⟨(R u49 Z2706 49),(R Z6571 u99 99),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3635,(R (R Z7153 u44 44) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R Z7332 u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R Z4907 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5700 u124 124),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u63 Z2826 63),(R Z6631 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,Z7609,(R u1 Z213 1)⟩,⟨Z1167,(R (R Z5060 u20 20) u84 84),Z1167,Z1167⟩,⟨Z2109,Z5907,Z2109,Z2109⟩,⟨(R u63 Z3036 63),(R Z6746 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4226 u20 20) u84 84) u106 106),(R (R (R Z7703 u94 94) u99 99) u118 118),(R u1 Z423 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5219 u20 20) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2348,Z6131,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z6873,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4754,(R Z7795 u99 99),(R u15 Z632 15)⟩,⟨(R u62 Z1519 62),(R (R (R Z5310 u20 20) u84 84) u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6470,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3465,(R Z7034 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R (R Z7378 u44 44) u104 104),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5747,Z1911,Z1911⟩,⟨Z2871,Z6658,Z2871,Z2871⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3980,(R Z7640 u94 94),(R (R Z271 u22 22) u38 38)⟩,⟨Z1254,Z5107,Z1254,Z1254⟩,⟨Z2153,(R Z6003 u104 104),Z2153,Z2153⟩,⟨(R Z3097 u44 44),(R Z6813 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z474,(R Z4394 u106 106),(R (R Z7726 u44 44) u94 94),Z474⟩,⟨Z1381,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1381,Z1381⟩,⟨(R (R Z2397 u106 106) u126 126),Z6158,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3298 127),(R Z6896 u44 44),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z680,(R (R Z4776 u20 20) u84 84),(R Z7819 u104 104),Z680⟩,⟨(R Z1631 u24 24),Z5538,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2609 49),(R Z6518 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3524,Z7112,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7441 u94 94),(R u65 Z115 65)⟩,⟨(R Z964 u84 84),(R Z4988 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2002,(R Z5786 u124 124),Z2002,Z2002⟩,⟨(R u49 Z2930 49),(R Z6686 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4098 u76 76),(R Z7662 u44 44),(R u15 Z302 15)⟩,⟨Z1286,Z5144,Z1286,Z1286⟩,⟨(R Z2240 u99 99),Z6054,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u62 Z3184 62),(R Z6831 u94 94),(R u62 Z3184 62),(R u62 Z3184 62)⟩⟩,⟨⟨Z512,Z4504,(R (R Z7752 u104 104) u118 118),Z512⟩,⟨Z1410,(R (R Z5262 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2492,(R Z6266 u104 104),Z2492,Z2492⟩,⟨Z3352,Z6978,Z3352,Z3352⟩⟩,⟨⟨Z715,Z4823,Z7839,Z715⟩,⟨(R Z1737 u38 38),(R Z5569 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2672 u20 20),(R Z6552 u44 44),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3601,Z7131,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z180,Z3817,Z7483,Z180⟩,⟨(R u86 Z1058 86),(R Z5032 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2050,(R Z5839 u106 106),Z2050,Z2050⟩,⟨Z2981,Z6719,Z2981,Z2981⟩⟩,⟨⟨Z371,(R (R Z4194 u20 20) u84 84),Z7684,Z371⟩,⟨(R u18 Z1302 18),Z5178,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2321,Z6088,Z2321,Z2321⟩,⟨(R u63 Z3234 63),(R (R Z6851 u44 44) u99 99),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z576,Z4680,(R Z7772 u99 99),Z576⟩,⟨Z1473,(R (R Z5289 u20 20) u84 84),Z1473,Z1473⟩,⟨(R u113 Z2527 113),Z6346,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,(R (R Z7004 u44 44) u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z742 79),(R Z4866 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,Z5628,Z1822,Z1822⟩,⟨(R u113 Z2738 113),(R (R Z6584 u44 44) u99 99),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R Z7157 u104 104),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3660,(R Z7163 u44 44),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),(R Z4884 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1831,(R Z5645 u124 124),Z1831,Z1831⟩,⟨(R Z2750 u118 118),(R Z6599 u99 99),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3830,Z7577,(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5039 u76 76) u106 106),Z1129,Z1129⟩,⟨(R Z2056 u38 38),Z5853,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R (R Z3014 u106 106) u124 124) u126 126),Z6728,(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R (R Z3014 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4206 u20 20) u84 84),(R (R Z7690 u94 94) u104 104),(R u88 Z385 88)⟩,⟨Z1307,(R Z5188 u124 124),Z1307,Z1307⟩,⟨Z2330,Z6098,Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R Z6856 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4703 u124 124),(R (R Z7779 u99 99) u104 104),(R Z588 u44 44)⟩,⟨(R Z1494 u94 94),(R (R (R Z5295 u20 20) u84 84) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2532 113),Z6426,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,(R Z7016 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,(R Z7341 u118 118),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R Z4918 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),Z5714,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6638 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R Z7617 u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5947 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),Z6781,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4236 u20 20) u84 84),(R (R Z7712 u94 94) u104 104),(R u65 Z440 65)⟩,⟨Z1350,(R (R Z5225 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2355,Z6140,Z2355,Z2355⟩,⟨Z3264,Z6878,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),(R Z4761 u106 106),(R (R Z7801 u104 104) u118 118),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5509,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6490,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3493,Z7081,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R Z7389 u44 44),(R u65 Z66 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4968 u76 76),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u102 Z1968 102),Z5765,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2883 u24 24),(R Z6667 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4024 u106 106),Z7646,(R u102 Z282 102)⟩,⟨Z1262,Z5115,Z1262,Z1262⟩,⟨(R Z2159 u44 44),Z6018,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 (R u62 Z3128 62) 63),(R Z6820 u99 99),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨Z483,Z4440,(R Z7738 u99 99),Z483⟩,⟨Z1392,(R (R (R Z5245 u20 20) u84 84) u124 124),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6166,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z6927 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z691,(R (R Z4781 u20 20) u84 84),(R (R Z7824 u44 44) u104 104),Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5546,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z6527 u94 94) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,Z7117,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3773,(R Z7457 u99 99),(R Z139 u99 99)⟩,⟨Z1023,(R Z5007 u76 76),Z1023,Z1023⟩,⟨(R (R Z2028 u99 99) u104 104),(R (R Z5821 u106 106) u124 124),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u113 Z2947 113),(R Z6695 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4123 u20 20) u84 84),(R (R Z7671 u104 104) u118 118),(R u79 Z331 79)⟩,⟨Z1291,Z5154,Z1291,Z1291⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6067 u99 99),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u62 Z3195 62),(R Z6836 u94 94),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩,⟨⟨(R u15 Z524 15),Z4628,(R Z7757 u118 118),(R u15 Z524 15)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5269 u20 20) u84 84),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R Z2504 u104 104),Z6290,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3373,(R (R Z6983 u94 94) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R Z722 u94 94),Z4844,(R Z7845 u44 44),(R Z722 u94 94)⟩,⟨Z1770,Z5587,Z1770,Z1770⟩,⟨(R (R Z2695 u84 84) u124 124),Z6559,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3616,Z7136,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3666,(R Z7168 u118 118),(R u1 Z14 1)⟩,⟨(R u79 Z751 79),(R Z4892 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1858,Z5653,Z1858,Z1858⟩,⟨Z2806,(R Z6612 u44 44),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z199 1),Z3854,(R Z7587 u94 94),(R u1 Z199 1)⟩,⟨(R Z1153 u24 24),(R Z5047 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2095,(R Z5864 u124 124),Z2095,Z2095⟩,⟨Z3018,Z6738,Z3018,Z3018⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4211 u20 20) u84 84),(R Z7694 u94 94),(R Z401 u104 104)⟩,⟨Z1324,(R (R Z5211 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2340,Z6118,Z2340,Z2340⟩,⟨(R u127 Z3249 127),(R Z6861 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R Z4737 u76 76),(R Z7786 u99 99),Z618⟩,⟨Z1499,(R (R Z5300 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6438,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R (R Z7020 u104 104) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,(R Z7355 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,Z5727,Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R (R Z6645 u104 104) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R Z7632 u118 118),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5070 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2135,Z5982,Z2135,Z2135⟩,⟨Z3080,(R Z6788 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4243 u20 20) u84 84),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u65 Z449 65)⟩,⟨Z1366,(R (R Z5231 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u62 Z2364 62),Z6146,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u63 (R u62 Z3268 62) 63),(R Z6883 u118 118),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4766 u124 124),Z7807,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5518,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z6505 u94 94) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,(R Z7100 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3746,Z7424,Z88⟩,⟨Z934,(R Z4973 u76 76),Z934,Z934⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z5772 u106 106) u124 124),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u88 Z2903 88),(R Z6675 u44 44),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4052 u76 76),(R Z7650 u118 118),(R u102 Z288 102)⟩,⟨Z1268,Z5128,Z1268,Z1268⟩,⟨(R Z2214 u44 44),Z6027,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),(R Z6824 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,Z4456,(R Z7743 u44 44),Z502⟩,⟨Z1397,(R (R Z5253 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6242,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3322,Z6968,Z3322,Z3322⟩⟩,⟨⟨Z695,Z4815,(R (R Z7828 u104 104) u118 118),Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5560,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,Z6538,Z2652,Z2652⟩,⟨Z3561,(R (R Z7121 u94 94) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z159,Z3795,(R Z7466 u118 118),Z159⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5014 u76 76) u106 106),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2037,Z5828,Z2037,Z2037⟩,⟨(R u113 Z2956 113),Z6700,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4146,Z7677,(R u79 Z343 79)⟩,⟨Z1295,Z5168,Z1295,Z1295⟩,⟨Z2300,(R Z6075 u104 104),Z2300,Z2300⟩,⟨(R u62 Z3199 62),Z6840,(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4652 u106 106),(R (R Z7761 u44 44) u118 118),(R u79 Z555 79)⟩,⟨Z1447,(R (R Z5273 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6311,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R (R Z6987 u44 44) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z731 15),Z4855,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1787,Z5604,Z1787,Z1787⟩,⟨(R (R Z2699 u84 84) u124 124),Z6566,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3620,Z7146,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,Z7297,(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z4898,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5680 u106 106),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u63 Z2820 63),(R Z6623 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3861,(R (R Z7603 u99 99) u118 118),(R u1 Z207 1)⟩,⟨(R u88 Z1159 88),(R (R Z5054 u76 76) u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2105,Z5883,Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R Z6743 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4216 u20 20) u84 84),(R (R (R Z7698 u94 94) u99 99) u104 104),(R u1 Z414 1)⟩,⟨(R Z1337 u94 94),(R (R Z5216 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2344,(R Z6126 u94 94),Z2344,Z2344⟩,⟨(R u127 Z3253 127),(R Z6866 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4747 u76 76),(R Z7791 u99 99),(R u15 Z622 15)⟩,⟨(R u62 Z1510 62),(R (R (R Z5305 u20 20) u84 84) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u49 Z2542 49),Z6454,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R Z7028 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3713,Z7361,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z793 79),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1905 102),(R Z5733 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2862,(R Z6651 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z258,Z3885,(R (R Z7636 u94 94) u104 104),Z258⟩,⟨Z1235,Z5103,Z1235,Z1235⟩,⟨Z2144,(R Z5995 u99 99),Z2144,Z2144⟩,⟨(R Z3094 u44 44),Z6806,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z462,Z4320,(R (R Z7723 u44 44) u94 94),Z462⟩,⟨Z1375,(R (R Z5236 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2378,Z6154,Z2378,Z2378⟩,⟨(R u63 Z3272 63),(R Z6892 u99 99),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,(R (R Z4772 u20 20) u84 84),Z7814,Z669⟩,⟨(R Z1628 u24 24),Z5532,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6511 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R Z7109 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,Z7430,(R u1 Z92 1)⟩,⟨Z960,(R (R Z4977 u76 76) u124 124),Z960,Z960⟩,⟨Z1978,(R Z5781 u124 124),Z1978,Z1978⟩,⟨(R u49 Z2920 49),(R (R Z6682 u44 44) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4080 u76 76),(R Z7657 u99 99),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1282,Z5138,Z1282,Z1282⟩,⟨(R Z2236 u99 99),Z6038,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3175 u126 126),Z6828,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4492,(R (R Z7749 u44 44) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1404,(R (R Z5258 u20 20) u84 84),Z1404,Z1404⟩,⟨(R Z2477 u44 44),Z6255,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,(R Z6973 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z708,Z4820,(R (R Z7832 u104 104) u118 118),Z708⟩,⟨(R Z1733 u38 38),(R Z5566 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2669 u20 20),Z6546,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3591,(R (R Z7126 u94 94) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3811,Z7478,(R Z165 u20 20)⟩,⟨(R u86 Z1052 86),(R (R Z5029 u76 76) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2047,(R Z5833 u124 124),Z2047,Z2047⟩,⟨(R u62 Z2966 62),Z6707,(R u62 Z2966 62),(R u62 Z2966 62)⟩⟩,⟨⟨Z353,Z4172,(R Z7681 u44 44),Z353⟩,⟨(R u18 Z1299 18),(R Z5174 u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2317,(R Z6083 u44 44),Z2317,Z2317⟩,⟨(R u62 Z3203 62),Z6845,(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩,⟨⟨Z567,(R Z4664 u106 106),Z7767,Z567⟩,⟨Z1467,(R (R Z5286 u20 20) u84 84),Z1467,Z1467⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6336,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3397,(R Z6996 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),Z4863,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1818,Z5613,Z1818,Z1818⟩,⟨(R u49 Z2707 49),(R (R Z6575 u99 99) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3637,(R Z7154 u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,Z7333,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R Z4910 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1870 u104 104),Z5709,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6633 u44 44) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,Z7611,(R u65 Z221 65)⟩,⟨Z1168,(R (R Z5061 u20 20) u84 84),Z1168,Z1168⟩,⟨Z2121,Z5915,Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6747,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4227 u20 20) u84 84) u106 106),(R (R Z7705 u94 94) u104 104),(R u1 Z424 1)⟩,⟨Z1341,(R (R (R Z5220 u20 20) u84 84) u124 124),Z1341,Z1341⟩,⟨Z2349,Z6132,Z2349,Z2349⟩,⟨(R u127 Z3259 127),(R Z6874 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4755,(R (R Z7796 u99 99) u118 118),(R u15 Z633 15)⟩,⟨(R Z1521 u22 22),(R Z5424 u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2546 49),(R Z6474 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,Z7056,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3721,(R (R Z7381 u104 104) u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5748 u124 124),Z1923,Z1923⟩,⟨Z2873,Z6659,Z2873,Z2873⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z3982 u20 20) u84 84),(R (R Z7641 u94 94) u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1256 u17 17),(R Z5108 u106 106),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2154,Z6007,Z2154,Z2154⟩,⟨Z3124,Z6815,Z3124,Z3124⟩⟩,⟨⟨Z475,(R Z4395 u106 106),(R (R Z7730 u94 94) u118 118),Z475⟩,⟨Z1382,(R (R Z5241 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2401,Z6159,Z2401,Z2401⟩,⟨(R u127 Z3299 127),Z6897,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z685,(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z7820 u104 104),Z685⟩,⟨(R u88 Z1649 88),Z5539,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2610 49),(R Z6519 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,(R Z7113 u44 44),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,Z7445,(R u65 Z116 65)⟩,⟨(R Z965 u84 84),(R (R Z4989 u76 76) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2019,(R Z5817 u106 106),Z2019,Z2019⟩,⟨(R u49 Z2932 49),(R Z6687 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4100 u76 76),(R Z7665 u118 118),(R u15 Z308 15)⟩,⟨Z1287,Z5149,Z1287,Z1287⟩,⟨(R Z2241 u99 99),(R Z6058 u94 94),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u62 Z3186 62),(R (R Z6832 u94 94) u104 104),(R u62 Z3186 62),(R u62 Z3186 62)⟩⟩,⟨⟨(R u15 Z513 15),Z4542,(R Z7753 u104 104),(R u15 Z513 15)⟩,⟨Z1413,(R (R Z5263 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2493,(R Z6267 u104 104),Z2493,Z2493⟩,⟨Z3353,Z6979,Z3353,Z3353⟩⟩,⟨⟨(R Z718 u94 94),Z4827,(R Z7840 u118 118),(R Z718 u94 94)⟩,⟨(R u102 Z1750 102),Z5572,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2673 u20 20),Z6554,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3602,(R Z7132 u44 44),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3823,(R Z7486 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1059 86),(R Z5033 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2051 u38 38),(R Z5843 u106 106),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u62 Z2984 62),(R Z6720 u94 94),(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4196 u20 20) u84 84),(R Z7685 u118 118),(R Z374 u24 24)⟩,⟨(R u18 Z1303 18),Z5179,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2326,Z6090,Z2326,Z2326⟩,⟨(R u63 Z3235 63),(R Z6852 u99 99),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z577,Z4684,(R (R Z7774 u99 99) u118 118),Z577⟩,⟨Z1490,(R (R (R Z5290 u20 20) u84 84) u124 124),Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R Z6406 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,(R Z7008 u99 99),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z743 79),(R Z4876 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1824,Z5629,Z1824,Z1824⟩,⟨(R u113 Z2739 113),(R Z6587 u99 99),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,(R Z7158 u44 44),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32248 ok32248)
