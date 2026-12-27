import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37930 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277107) (lf 11140382756) (lf 90117)) (node (lf 1826971) (lf 1080977173353726030) (lf 120959433146436) (lf 1826971)) (node (lf 113812943986823) (lf 1134992876326813724) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255283307) (lf 118760075100216) (lf 8255283307) (lf 8255283307))) (node (node (lf 79791760533807327459983364) (lf 3342685) (lf 6567806593440074252326) (lf 79791760533807327459983364)) (node (lf 1400973) (lf 702640712344371216) (lf 1400973) (lf 1400973)) (node (lf 100949364644900102929432590) (lf 1135006070466052148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 801715503818375176) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 927848735286345744) (lf 129753781469226) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 927827290380009496) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 109959216529480) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 666609713080860684) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330320810210796666888) (lf 107214061338670) (lf 120958627840056) (lf 10330320810210796666888)) (node (lf 67624059232299) (lf 1135030259721961496) (lf 67624059232299) (lf 67624059232299)) (node (lf 778327) (lf 1135030259722158176) (lf 778327) (lf 778327)) (node (lf 141304157569248) (lf 9002758786880050085908) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1204363) (lf 3440961) (lf 101159096746020) (lf 1204363)) (node (lf 10805813393) (lf 138551552344148) (lf 120959567364166) (lf 10805813393)) (node (lf 1477220814650114056) (lf 7600959373956556062766) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68727060930667) (lf 1062957271447494724) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033517067) (lf 3285391) (lf 101166210285606) (lf 5033517067)) (node (lf 11745419407) (lf 8043591143241168617488) (lf 11745419407) (lf 11745419407)) (node (lf 62127843434513) (lf 8855274924974350483510) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306159701) (lf 93467615510536) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570453523) (lf 107214463729688) (lf 945853783786258482) (lf 5570453523)) (node (lf 134152566751380) (lf 98961684070424) (lf 134152566751380) (lf 134152566751380)) (node (lf 67626072694859) (lf 1008919572671791182) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180253) (lf 6567788564747913576460) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698111123) (lf 98966986227764) (lf 111056043720764) (lf 14698111123)) (node (lf 4094124061) (lf 8043591149838238384156) (lf 4094124061) (lf 4094124061)) (node (lf 1013431976714764448) (lf 945830694914506760) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326221) (lf 882786895388966932) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 120952453562404) (lf 9463472261)) (node (lf 56628540203047) (lf 119859854639194) (lf 9003002010946742485066) (lf 56628540203047)) (node (lf 12175328519691862294538) (lf 9298140893534214635566) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484325) (lf 1062964968028889170) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206980094371930116) (lf 3539321) (lf 111061815083046) (lf 1206980094371930116)) (node (lf 92484965266054652776169490) (lf 8855337954478412857360) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 133605361377491) (lf 8265042167208377647162) (lf 133605361377491) (lf 133605361377491)) (node (lf 134706416615604) (lf 945830694041911304) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46730922074117) (lf 138549404860440) (lf 118759604322360) (lf 46730922074117)) (node (lf 9076653869361651925142) (lf 1135009369000722456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 9298239990318203011150) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 9395732492) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663780156267462668) (lf 107214598504502) (lf 129756868476988) (lf 85837127663780156267462668)) (node (lf 175930450870304) (lf 900805693018800156) (lf 175930450870304) (lf 175930450870304)) (node (lf 1990887) (lf 945837291984273428) (lf 1990887) (lf 1990887)) (node (lf 3244315) (lf 9002902902068126203924) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 14496170020) (lf 13355835527)) (node (lf 162731479318536) (lf 810727101253746704) (lf 990910679370924114) (lf 162731479318536)) (node (lf 14832672909) (lf 8043681235024925491252) (lf 14832672909) (lf 14832672909)) (node (lf 16040943791) (lf 630578718649188360) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 89620667195420) (lf 8707691958588081111082) (lf 5301739535)) (node (lf 8929061900174174208146) (lf 8855401004873196158992) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045589) (lf 981886981401952314) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756623476) (lf 945830694042075144) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1237015) (lf 981891931620196380) (lf 111063023042616) (lf 1237015)) (node (lf 8120639541) (lf 119852807913496) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861204) (lf 8265123247394833252438) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1958079) (lf 129751768203276) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 1135009371618508858) (lf 8117477227315245695044) (lf 270359)) (node (lf 11953940565910645915652) (lf 1080949679992766492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 945860936517435434) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 990910675210174484) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 90119) (lf 3359031) (lf 93462515236900) (lf 90119)) (node (lf 8191210140627507527822) (lf 1135020368882270286) (lf 9003074065242245660740) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 810743596075876398) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 1098983324787834936) (lf 7181262891) (lf 7181262891))) (node (node (lf 900799099506311300) (lf 3440993) (lf 7748398214159633039398) (lf 900799099506311300)) (node (lf 15839084684) (lf 8855139796094808195088) (lf 15839084684) (lf 15839084684)) (node (lf 131405532717199) (lf 963869284357554228) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 74772159692808) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389081661512728584) (lf 981891930814890000) (lf 101167015591986) (lf 10035389081661512728584)) (node (lf 64325524299813) (lf 1080949679992307736) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798002144061571222) (lf 8265123239698251857992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 666609716033650700) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345582600) (lf 1008901984982138926) (lf 134152767569976) (lf 10330428900450345582600)) (node (lf 11585104750433446281258) (lf 6641611578635998052380) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1827031) (lf 105013293342740) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 7453286327881157722132) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3547567) (lf 101160438923300) (lf 1597587)) (node (lf 1335331) (lf 1080981569252753494) (lf 118760812445770) (lf 1335331)) (node (lf 119310502125705) (lf 900815591039369262) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639378441600868458) (lf 118760813355082) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476787339) (lf 3482023) (lf 91264834306086) (lf 11476787339)) (node (lf 131403384971431) (lf 9297969740255699828752) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192721) (lf 8265042165009354391606) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867061) (lf 7748434226463977652232) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 107214866432024) (lf 972892980178993202) (lf 14161191059)) (node (lf 11437512781245968695334) (lf 1080962874132037656) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 104575551798932480008470554) (lf 8043744299713359953998) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664527069) (lf 91268860657676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043618171440365453450) (lf 1135014320561684532) (lf 115454224498748) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 9297969746852769595420) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 1098983321566609416) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 9932603412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 107757508788260) (lf 13221601413)) (node (lf 127005338427527) (lf 1080987068958376032) (lf 14093533264) (lf 127005338427527)) (node (lf 13893197963) (lf 8264961099116549947444) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 1827032) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940485) (lf 3391869) (lf 990910676418134054) (lf 9731940485)) (node (lf 102816619602099) (lf 7896134284241535614992) (lf 102816619602099) (lf 102816619602099)) (node (lf 981902380672499858) (lf 8265069188806141919290) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147507) (lf 1098953083654209544) (lf 8121147507) (lf 8121147507))) (node (node (lf 83418980840616371656237074) (lf 819744752848519196) (lf 1098979471933276216) (lf 83418980840616371656237074)) (node (lf 3825655861) (lf 1008916274136809496) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956382669815962) (lf 1080981565829988436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 107761535320076) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230797) (lf 927848738104918074) (lf 15838576700) (lf 121506572230797)) (node (lf 581699) (lf 8855337961075482624028) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1062954525352886292) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 111060607123476) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 118761349333028) (lf 7305658333200028598407)) (node (lf 58827831894059) (lf 927820693310210064) (lf 9003002015344788996178) (lf 58827831894059)) (node (lf 129755929673868) (lf 9298059832039456702516) (lf 129755929673868) (lf 129755929673868)) (node (lf 8855513644349823500462) (lf 8117197971152999383048) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 107212047581200) (lf 990885382684377130) (lf 9731956875)) (node (lf 31339638579237) (lf 981863891657768976) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509879316) (lf 1135009369001230394) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693423836756607032) (lf 1098953083654373384) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 5838659603) (lf 1080971123422527516) (lf 990893079265935416) (lf 5838659603)) (node (lf 466969) (lf 138546787287064) (lf 466969) (lf 466969)) (node (lf 123709890977949) (lf 1008923972329013334) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 81367887282196) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 963880284506996808) (lf 118760409792580) (lf 221199)) (node (lf 15369543813) (lf 8265105201110486532124) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 11409285162) (lf 1892455) (lf 1892455)) (node (lf 3522857) (lf 120956211920916) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 828760191729549348) (lf 1138821)) (node (lf 270365) (lf 123156241842260) (lf 945864778902536262) (lf 270365)) (node (lf 8486430125394151096454) (lf 6863008546213539004462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 120952655151164) (lf 15906726059) (lf 15906726059))) (node (node (lf 109960827576452) (lf 3539297) (lf 801731997163995174) (lf 109960827576452)) (node (lf 61026049810447) (lf 783705505637187600) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071978770998050958) (lf 981883682867068980) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 9127100424) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 1080971122617221136) (lf 990889780730888242) (lf 9731940489)) (node (lf 101716973740181) (lf 819750793317302296) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687688) (lf 8855446071655795523656) (lf 123159866687688) (lf 123159866687688)) (node (lf 68726792364093) (lf 828739301008506892) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 107214061633582) (lf 107757508788284) (lf 6107144219)) (node (lf 138001260109995) (lf 783712102706954268) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600452128) (lf 115461539487826) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3318163) (lf 9002812830075578630164) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 12348489764) (lf 2483101701)) (node (lf 417827) (lf 1135024766928781398) (lf 972892981789605962) (lf 417827)) (node (lf 110514207752328) (lf 981880382318870574) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980484331) (lf 14497079376) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 3277173) (lf 1062940778772791334) (lf 13624500363)) (node (lf 16174669969) (lf 837748701165731856) (lf 16174669969) (lf 16174669969)) (node (lf 12396716473473078722576) (lf 927841586850152502) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 112434676557187077582389300) (lf 8707664918298619166728) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161240211) (lf 117658683621400) (lf 9003001997752602951730) (lf 14161240211)) (node (lf 101717107957911) (lf 900819985864507416) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 9298122896727891165262) (lf 121510733439179) (lf 121510733439179)) (node (lf 1139548161054703836) (lf 828739302619283468) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537050976269) (lf 100066497560630) (lf 129749620490300) (lf 33537050976269)) (node (lf 68723570810909) (lf 7379535384781250838556) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 118760074739724) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 882786896194338836) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 13153894436) (lf 2617319431)) (node (lf 1035923583015338118) (lf 1135030264486920288) (lf 129756868477008) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 7379535397975390371892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 1098999268176199772) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187981) (lf 3539325) (lf 129753513033766) (lf 1187981)) (node (lf 133603213615283) (lf 927820696129224720) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995625029) (lf 1080966172667183162) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 9002893888271801679880) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626131) (lf 900809546141335580) (lf 8117450199120411656248) (lf 99516339626131)) (node (lf 466999) (lf 113255335444504) (lf 466999) (lf 466999)) (node (lf 53332555816989) (lf 119854821228628) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 118756651696140) (lf 2105535) (lf 2105535))) (node (node (lf 121506572181645) (lf 981886984287633466) (lf 972886384317087812) (lf 121506572181645)) (node (lf 1630403) (lf 7896134290838605381660) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 12818284580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 990873288056635412) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133315338247) (lf 3391835) (lf 120960775323684) (lf 40133315338247)) (node (lf 10994736881380117200906) (lf 1008885487810838544) (lf 1098999269853921372) (lf 10994736881380117200906)) (node (lf 1695823) (lf 8855364995867386429492) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 7231790284410349322248) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706443) (lf 878297594512916496) (lf 107763548586026) (lf 13892706443)) (node (lf 33538661834773) (lf 9298167898639304491024) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426780905495) (lf 8265069196502723313736) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255266907) (lf 14496628744) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 972892980581646392) (lf 14429642899)) (node (lf 12416630964) (lf 117655797940248) (lf 12416630964) (lf 12416630964)) (node (lf 16980386013) (lf 8855446081551400173658) (lf 16980386013) (lf 16980386013)) (node (lf 8658034785) (lf 118757188206612) (lf 8658034785) (lf 8658034785))) (node (node (lf 10551960966120767406094) (lf 1135017068199903304) (lf 972892981386952772) (lf 10551960966120767406094)) (node (lf 56630151028807) (lf 8855419025868775440412) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 801731996492808228) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3326269) (lf 118759201587236) (lf 1138823)) (node (lf 6509830169) (lf 131954482479188) (lf 115462009143366) (lf 6509830169)) (node (lf 44535120453701) (lf 7600896323561772761134) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846250155) (lf 118760409915460) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3539303) (lf 97867675353126) (lf 2885787659)) (node (lf 1360147563759845390) (lf 7379508356586416799760) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 62127843434569) (lf 9298167918430513791028) (lf 62127843434569) (lf 62127843434569)) (node (lf 16309182643) (lf 91268592222216) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 1135014318145765392) (lf 972885283597484082) (lf 1204243)) (node (lf 101167217918100) (lf 95665565057048) (lf 101167217918100) (lf 101167217918100)) (node (lf 123159866687688) (lf 9298239987019668127816) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672121417788) (lf 76971182948364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 98961684070435) (lf 13153894460) (lf 10537361547)) (node (lf 1126004372998078618) (lf 7379508363183486566428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345474265) (lf 860288693024784392) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195149) (lf 7748461254658811691028) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 108856349261860) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 1080983770423492698) (lf 990910678834053194) (lf 10773348927598900822020)) (node (lf 58829979639883) (lf 1135002771931168814) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980517101) (lf 118761349439570) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 8707745999584586399782) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 7600959357463881646096) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222141603906) (lf 8265123229802647207990) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461493) (lf 101164197019656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46730922074131) (lf 123158389325848) (lf 891813885987225656) (lf 46730922074131)) (node (lf 100617327796375) (lf 100063611633688) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 8855446074954330406990) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 76971183144972) (lf 1056879) (lf 1056879))) (node (node (lf 85835946946058649289785356) (lf 1008906383028650038) (lf 14093533244) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 8855274910680699322396) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 860280997248581652) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 107762072190996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 111056043720740) (lf 10134560903)) (node (lf 2617548809) (lf 138549404860536) (lf 1098999263142838352) (lf 2617548809)) (node (lf 15906611403) (lf 837768494790950964) (lf 15906611403) (lf 15906611403)) (node (lf 16175194343) (lf 1099008064269221996) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286285) (lf 3441023) (lf 7453313361573549899818) (lf 1286285)) (node (lf 133603213598867) (lf 1008885487811330064) (lf 133603213598867) (lf 133603213598867)) (node (lf 46734814781461) (lf 8265105217603160948794) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 972888579313844232) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703378) (lf 89620667334684) (lf 8117459206319666413624) (lf 98966516703378)) (node (lf 8120639543) (lf 1080977167783411736) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057749) (lf 1135030259721961556) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 990910674673303564) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084556) (lf 1080966176089964602) (lf 9002902928456405270596) (lf 990879889489084556)) (node (lf 11953940565910847266882) (lf 9298086840443081441308) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315693605) (lf 12819152934) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 972892978165727252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1677860873) (lf 3539291) (lf 14764703780) (lf 1677860873)) (node (lf 12550758539) (lf 6641530507245635469328) (lf 134156257230956) (lf 12550758539)) (node (lf 61028197556295) (lf 981883680853753908) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200706640) (lf 8117233999950018412552) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 7600842263877932630150) (lf 837759150552727568) (lf 11409162282) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 783712100156669976) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248573974) (lf 963880277192114248) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 8707854069482969071624) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 837765199141748782) (lf 990910677626093624) (lf 963870385950048390)) (node (lf 1515702) (lf 119854821228568) (lf 1515702) (lf 1515702)) (node (lf 1135030266232520860) (lf 9298239996915272777818) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056865) (lf 7231871355800711905300) (lf 1056865) (lf 1056865))) (node (node (lf 1564833) (lf 981897981551394894) (lf 990910678431400004) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 1008892086491807772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 105015708975160) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 909818389160312868) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 1062940778772611108) (lf 155653)) (node (lf 1237135) (lf 113260637388878) (lf 9003002007648207601732) (lf 1237135)) (node (lf 127008023060679) (lf 6715425586424339398702) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 122610043519032) (lf 7315742795) (lf 7315742795))) (node (node (lf 110510650499207) (lf 3318163) (lf 765703200144965670) (lf 110510650499207)) (node (lf 1941675) (lf 7895909104260166680592) (lf 1941675) (lf 1941675)) (node (lf 100949364644899552838074382) (lf 8043744285419708792884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679251) (lf 828737101985251336) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907356971112272592904) (lf 89619862028304) (lf 828760191998033970) (lf 82209907356971112272592904)) (node (lf 64325255864357) (lf 85767544340504) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441649815) (lf 1135017065582329928) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 6124985642184786214924) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598996) (lf 963877534318641198) (lf 8707854095871248138296) (lf 10330428900450345598996)) (node (lf 32439015923739) (lf 131949449314328) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 1135039055815180400) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 93468420816916) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3473729) (lf 882806686598234148) (lf 1335435)) (node (lf 15100813469) (lf 981902379597906006) (lf 129755660517446) (lf 15100813469)) (node (lf 1477224663142154248) (lf 900815588623450158) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 68727060930661) (lf 1098986074036666436) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9597722763) (lf 3375473) (lf 8707691956389057855526) (lf 9597722763)) (node (lf 16040452263) (lf 8264952072126085890064) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 9297996782744185028662) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329415253) (lf 7231925392399170682888) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10134659219) (lf 100066497314840) (lf 118759201833010) (lf 10134659219)) (node (lf 134152768102548) (lf 963869282075574296) (lf 134152768102548) (lf 134152768102548)) (node (lf 50033349713947) (lf 1080977167783460942) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224719085) (lf 6789149493632830849036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627467) (lf 107214464286772) (lf 118760812396604) (lf 12550627467)) (node (lf 8389107771) (lf 8264952078723155656732) (lf 8389107771) (lf 8389107771)) (node (lf 9445746397716005191840) (lf 118756383383560) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375377) (lf 81369229656084) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 491556) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1135026963804553306) (lf 129755928952906) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1008901982096457774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941733) (lf 1098993770618060882) (lf 1941733) (lf 1941733))) (node (node (lf 9731940491) (lf 3187075) (lf 8707773021182350671910) (lf 9731940491)) (node (lf 92487031319406406334308386) (lf 900799098364952592) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 120410953375891) (lf 8855337977568157040698) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 118756383096840) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801155093) (lf 138551552344088) (lf 990893079265771576) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 927851479636181016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 1135020364117508174) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 1098955282677465100) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736230924) (lf 1135007172595253302) (lf 134154915053628) (lf 85837127663781805736230924)) (node (lf 175930450837536) (lf 7896107269240841109532) (lf 175930450837536) (lf 175930450837536)) (node (lf 1892547) (lf 118760074805268) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 909808493958610964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 120952453726244) (lf 11208417415)) (node (lf 162731479302152) (lf 819734300642705424) (lf 14497235026) (lf 162731479302152)) (node (lf 15906414733) (lf 8265042163909842763828) (lf 15906414733) (lf 15906414733)) (node (lf 16040911055) (lf 7231754255613330292744) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154239499) (lf 13086916643) (lf 882798990016872490) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 963849493148254224) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 8855446063959214129210) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 990866690986868744) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677910023) (lf 1008895937198424092) (lf 8707773031077955321912) (lf 1677910023)) (node (lf 3825639449) (lf 123151745450008) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861148) (lf 981902374564741206) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445859000902036996286) (lf 747678904554389524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 1135014320964337722) (lf 111063828348996) (lf 270351)) (node (lf 15369576645) (lf 85769960718364) (lf 15369576645) (lf 15369576645)) (node (lf 15906676933) (lf 118760074985514) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 14496727060) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 93463857414180) (lf 155659)) (node (lf 1318945) (lf 117660831105108) (lf 7748542346939895201862) (lf 1318945)) (node (lf 118211393151111) (lf 8264952088618760306734) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 107758515421244) (lf 16040960235) (lf 16040960235))) (node (node (lf 900799099506311300) (lf 3473761) (lf 8117333095634495160358) (lf 900799099506311300)) (node (lf 1433647) (lf 702640714760290320) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 9298122882434240004148) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 945830694041714696) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512712200) (lf 1008895936393117712) (lf 9002839868166017318962) (lf 10035389081661512712200)) (node (lf 64325524299797) (lf 85769960259608) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061472918) (lf 8855419050058031251528) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 81373255860236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 9003074058645175894072) (lf 1269787)) (node (lf 11585104750433446281242) (lf 6862972507520915324956) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1827023) (lf 105014769737770) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 801722102901522452) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 945857082320945188) (lf 7158066364012550996100)) (node (lf 303139) (lf 1080981571400237142) (lf 990902974870585418) (lf 303139)) (node (lf 119310502109321) (lf 927837186387722286) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639378441399517284) (lf 13557555274) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624270987) (lf 3506545) (lf 118758396362790) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 819734302656217104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078771784) (lf 8855337975369133785142) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 66528306045013) (lf 972875385174114312) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013723795) (lf 109964249595928) (lf 115460666966066) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 98964099989528) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 104576584825608357357961242) (lf 8265105228598277226574) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975724) (lf 9002758782482003574796) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1286173) (lf 837769597188259894) (lf 14496170044) (lf 1286173)) (node (lf 4094074909) (lf 6863008536317934354460) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 860268902083624972) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 1098959680723976212) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 945863679390810148) (lf 13221666949)) (node (lf 127005875298439) (lf 123156242038880) (lf 1098993765584617552) (lf 127005875298439)) (node (lf 15772377291) (lf 8855256909476329340980) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 129756869156972) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 3416479) (lf 14496874534) (lf 9731940485)) (node (lf 100617462112403) (lf 8043708236831480463376) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089988771729391762) (lf 8855364999165921312826) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147495) (lf 7748515291257270468616) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840614172431630340) (lf 878301993364799516) (lf 882806687403638840) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 1080973869248479256) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 1135024762163740756) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 9002893890470824935436) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 102265520816186) (lf 16375513148) (lf 88521223348365)) (node (lf 614467) (lf 900805695434719260) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1098983322371915796) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 9002920916466635718676) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3490135) (lf 990907372917112868) (lf 1122313)) (node (lf 10994520702000933650442) (lf 79170474541072) (lf 129756465823826) (lf 10994520702000933650442)) (node (lf 129757137682572) (lf 927840484922605620) (lf 129757137682572) (lf 129757137682572)) (node (lf 1974385) (lf 76974940848136) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 734172510832263184) (lf 11408998442) (lf 9731956871)) (node (lf 31339638579221) (lf 9298140877041540218896) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262509764628) (lf 927851480038883400) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056315) (lf 8117513223126915891208) (lf 2056315) (lf 2056315))) (node (node (lf 5838659591) (lf 89620667629596) (lf 12348686392) (lf 5838659591)) (node (lf 991289) (lf 981902372551442456) (lf 991289) (lf 991289)) (node (lf 16980353243) (lf 9298167937122211463254) (lf 16980353243) (lf 16980353243)) (node (lf 8658067553) (lf 882786895388770324) (lf 8658067553) (lf 8658067553))) (node (node (lf 778267) (lf 1008916278633300040) (lf 990899676335702084) (lf 778267)) (node (lf 1026930679425286276) (lf 963856090218020892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 1062954526829281322) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 9003001981259928535060) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 97860561813540) (lf 1204357)) (node (lf 6509830173) (lf 123158389325908) (lf 990900775847329862) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 819750795330633774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 1564732) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3162467) (lf 7231925408891845099558) (lf 1138699)) (node (lf 1360112928808026126) (lf 8264925050528321617936) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1071978770998018190) (lf 9298140896832749518900) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 1098953083654012936) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 89619862323216) (lf 11945869362) (lf 10805715085)) (node (lf 134702591025331) (lf 837765192095219736) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159866687688) (lf 1008916275747618888) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658419804) (lf 76969840771084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 1135002774548742190) (lf 945863679390810172) (lf 6107389979)) (node (lf 138001260109979) (lf 8264925057125391384604) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 120959097626716) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211529) (lf 828743699323617300) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 1062950674377408548) (lf 4630585349)) (node (lf 1368227) (lf 1008926174237950042) (lf 8117513259410799607882) (lf 1368227)) (node (lf 118760746303624) (lf 1008901980485746734) (lf 118760746303624) (lf 118760746303624)) (node (lf 16980484331) (lf 1564752) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 7748515307749944885286) (lf 7453250302387237781643)) (node (lf 1974417) (lf 8264979093723850162192) (lf 1974417) (lf 1974417)) (node (lf 1728595) (lf 981884780365381686) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 9002812823478508863496) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161436819) (lf 117660831105048) (lf 129754318340146) (lf 14161436819)) (node (lf 135802102669491) (lf 927841584031383576) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 8265123242996786741326) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609204256988) (lf 972878683977482252) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51129237020685) (lf 107214598209590) (lf 134148203872316) (lf 51129237020685)) (node (lf 11658900734477227950108) (lf 837755298235498524) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 106994141370981130044981282) (lf 12818939916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 7748515297854340235284) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 1098986069003108388) (lf 4764803079)) (node (lf 1035927981061849222) (lf 131954482544752) (lf 134154915053648) (lf 1035927981061849222)) (node (lf 14832722117) (lf 837768492375031860) (lf 14832722117) (lf 14832722117)) (node (lf 7449927727) (lf 15839256684) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537246853) (lf 3359103) (lf 134151559610406) (lf 10537246853)) (node (lf 102816619585683) (lf 9298086833846011674640) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045651) (lf 102262635135034) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 108860778528776) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 900805692213452828) (lf 107764488110136) (lf 99516339626117)) (node (lf 3825655833) (lf 963883575726948376) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605909) (lf 1135026961187029076) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 990868890010124300) (lf 2056439) (lf 2056439))) (node (node (lf 720662262378037388) (lf 981891933633462330) (lf 8117459212916736180292) (lf 720662262378037388)) (node (lf 1663171) (lf 8265069172313467502620) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 14497079332) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 9932767252) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271621) (lf 3440987) (lf 1769508) (lf 13745036271621)) (node (lf 12550791339) (lf 1080943082922508304) (lf 15839461484) (lf 12550791339)) (node (lf 44535523139655) (lf 927840487338524724) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657386792662171728) (lf 7453151213295266594824) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11745222791) (lf 810727101253836816) (lf 909820588586516522) (lf 11745222791)) (node (lf 64325524299827) (lf 1080943083460100112) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248672326) (lf 8855365006862502707272) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255135803) (lf 1062968268442927112) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 810743601377476654) (lf 8117513249515194957880) (lf 12282159239)) (node (lf 12416630964) (lf 1135024762163740696) (lf 12416630964) (lf 12416630964)) (node (lf 15101304989) (lf 1008926171352268890) (lf 15101304989) (lf 15101304989)) (node (lf 1056889) (lf 990873288056274964) (lf 1056889) (lf 1056889))) (node (node (lf 1319067) (lf 113260637093966) (lf 8117513256112264724548) (lf 1319067)) (node (lf 56630687948871) (lf 981870488727535644) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 118760075051058) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 828753594659684388) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 990889780730806308) (lf 1204359)) (node (lf 270353) (lf 10939727956) (lf 9002956972751445442630) (lf 270353)) (node (lf 40136939708425) (lf 837765193840148526) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 13154902084) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3178861) (lf 828753594928267302) (lf 5033271307)) (node (lf 11745452199) (lf 7600869285471334072336) (lf 11745452199) (lf 11745452199)) (node (lf 44535523123217) (lf 1080962874669400116) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 7231889363602151653384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 89620666875928) (lf 107764085456946) (lf 3422724115)) (node (lf 134152768102578) (lf 819754091852234776) (lf 134152768102578) (lf 134152768102578)) (node (lf 15034163400) (lf 1135017065582624840) (lf 15034163400) (lf 15034163400)) (node (lf 114852675792886373586534460) (lf 118756651335692) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550643867) (lf 98961684193332) (lf 1098986069003108412) (lf 12550643867)) (node (lf 1126004372998013082) (lf 7600869292068403839004) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890961569) (lf 882780300131205128) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244301) (lf 8117396136133673811988) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 111055640952868) (lf 2483200005)) (node (lf 1368103) (lf 119854821228579) (lf 14497169482) (lf 1368103)) (node (lf 12175328519692063694914) (lf 9298122879135705120814) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980517101) (lf 990907379560972370) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206973497100812292) (lf 3424633) (lf 9002893904764476096550) (lf 1206973497100812292)) (node (lf 32439150206995) (lf 900799095949033488) (lf 32439150206995) (lf 32439150206995)) (node (lf 102158438002440724053245970) (lf 981884782378696758) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554908754148) (lf 8707691939896383438856) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 15944596496389) (lf 131952334995480) (lf 909828284765143096) (lf 15944596496389)) (node (lf 135801968418983) (lf 102260219002904) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 1008919574282502222) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056863) (lf 945832893065166860) (lf 1056863) (lf 1056863))) (node (node (lf 85837127537679366701088780) (lf 1008913531129298998) (lf 1098993765584617532) (lf 85837127537679366701088780)) (node (lf 175925887434784) (lf 837755300651417628) (lf 175925887434784) (lf 175925887434784)) (node (lf 1876163) (lf 860285395295158292) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 9002893894868871446548) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3293523) (lf 118760812396580) (lf 11208302727)) (node (lf 3825524745) (lf 138551552344184) (lf 15838576720) (lf 3825524745)) (node (lf 14832722061) (lf 9297996781644673400884) (lf 14832722061) (lf 14832722061)) (node (lf 16175194319) (lf 5460866824533992112136) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 3506559) (lf 828755795293700138) (lf 1171471)) (node (lf 6863008549520194945170) (lf 1080943082922999824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327135158293) (lf 9298122885732774887482) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 8117477194329896861704) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966046916740) (lf 107212853379100) (lf 108863999754296) (lf 98966046916740)) (node (lf 66524279136281) (lf 113257751363608) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767837) (lf 131949449314388) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 14496661516) (lf 2023663) (lf 2023663))) (node (node (lf 990878240020267148) (lf 1080971125435793466) (lf 909834882237677636) (lf 990878240020267148)) (node (lf 11953868501719538221060) (lf 963856087936303132) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852564549) (lf 860288695306485802) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 8117513229723985657876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852274697) (lf 3178845) (lf 1098999263142838308) (lf 40133852274697)) (node (lf 15772115115) (lf 6862891436130552741904) (lf 15772115115) (lf 15772115115)) (node (lf 61028197556239) (lf 1008905279020630068) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194349) (lf 81372987424776) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 878304191582781456) (lf 9002956957358282653738) (lf 1187857)) (node (lf 33538930286629) (lf 810733698323546136) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 981894675970031688) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 9003001974662858768392) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 927837191689322542) (lf 14497022008) (lf 13745439023113)) (node (lf 1515700) (lf 1135026961187029016) (lf 1515700) (lf 1515700)) (node (lf 1826911) (lf 1135026961187274842) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 7748380189865518874644) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 1008919577168183374) (lf 14497120324) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 9298167905236374257692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 882810542673657912) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522863) (lf 91264834125860) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 1098969576328445988) (lf 286725)) (node (lf 1564823) (lf 113262784872526) (lf 129755526299716) (lf 1564823)) (node (lf 118210990497927) (lf 6862999539014284247086) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 12819300408) (lf 7315742763) (lf 7315742763))) (node (node (lf 110510650499205) (lf 3375457) (lf 7231889380094826070054) (lf 110510650499205)) (node (lf 15906201741) (lf 8043483056850111528976) (lf 15906201741) (lf 15906201741)) (node (lf 131405532717255) (lf 8265105214304626065460) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 882780298319003656) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389073414974177288) (lf 107212048072720) (lf 828760193340211250) (lf 10035389073414974177288)) (node (lf 64325255864341) (lf 981870486713761816) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 8265105225299742343240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 6789068428839538032652) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428896601853558792) (lf 981880387217866798) (lf 9003002001051137835064) (lf 10330428896601853558792)) (node (lf 67623924949035) (lf 1135039055815114776) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843423) (lf 105012488036360) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 6789203541226405904404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3506497) (lf 891813885987192868) (lf 1597579)) (node (lf 15100813457) (lf 1008923975214694486) (lf 134153707094086) (lf 15100813457)) (node (lf 119310502125765) (lf 8265042160611307880494) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788193594314408036) (lf 13289119814) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 3441009) (lf 882796790993616934) (lf 11476770955)) (node (lf 16040452239) (lf 8855247882485865283600) (lf 16040452239) (lf 16040452239)) (node (lf 53331750363153) (lf 7600959378354602573878) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867109) (lf 7453286321284087955464) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 107214597963800) (lf 11946033202) (lf 10403094675)) (node (lf 1499191) (lf 981883680853491736) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 113257751412814) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719069) (lf 747674507984289804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111115) (lf 1135006073083625524) (lf 990902974870536252) (lf 14698111115)) (node (lf 33539064504349) (lf 8855247889082935050268) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 12818907144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408145) (lf 118757188403220) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 129749620326436) (lf 13221568645)) (node (lf 100617059360903) (lf 1135026965952036954) (lf 118761349333072) (lf 100617059360903)) (node (lf 14698537163) (lf 6863008549512073887796) (lf 14698537163) (lf 14698537163)) (node (lf 2072813) (lf 120960776134748) (lf 2072813) (lf 2072813))) (node (node (lf 10537246859) (lf 3219847) (lf 11140726822) (lf 10537246859)) (node (lf 92487031301390908245950482) (lf 9298059812248247402512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605092909203) (lf 9298059835337991585850) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908639412) (lf 990866690986704904) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 46732801187861) (lf 783715955829489692) (lf 12348522552) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 109956800512024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 981902372551442516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 972885281047347212) (lf 974943) (lf 974943))) (node (node (lf 86322065875085) (lf 1135014320695902262) (lf 14764703804) (lf 86322065875085)) (node (lf 1597507) (lf 8043681221830785957916) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 118757188689940) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 7748542319452104507412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 655396) (lf 13355901063)) (node (lf 1400875) (lf 837748699420622864) (lf 1098997070428012626) (lf 1400875)) (node (lf 129757137682628) (lf 8855337974269622157364) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040911023) (lf 630578719991365640) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239495) (lf 123156241842243) (lf 909820588183748650) (lf 3154239495)) (node (lf 1482805) (lf 9298122862643030704144) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 9298167921729048674362) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693419988264583224) (lf 9127460872) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3691192343) (lf 1008913529384468508) (lf 945857082321141816) (lf 3691192343)) (node (lf 8120639541) (lf 131948912214040) (lf 8120639541) (lf 8120639541)) (node (lf 15101305051) (lf 9298140915524447191126) (lf 15101305051) (lf 15101305051)) (node (lf 2105473) (lf 801722100888141844) (lf 2105473) (lf 2105473))) (node (node (lf 778273) (lf 927851485340483656) (lf 9002920942854914785348) (lf 778273)) (node (lf 13490495621) (lf 1134992876326518812) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 990896932791222314) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 1062968269248233492) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 118758664650788) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 119857706909780) (lf 111063962566726) (lf 2214830105)) (node (lf 8486466157489772093634) (lf 810743598491795502) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 115455096930364) (lf 16846266603) (lf 16846266603))) (node (node (lf 109960357789828) (lf 3490145) (lf 93469628776486) (lf 109960357789828)) (node (lf 25841409253391) (lf 9297861653864642740240) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998051014) (lf 8265123228703135580212) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 118756382900232) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956877) (lf 1008913528579162128) (lf 97861904072754) (lf 9731956877)) (node (lf 64324987297813) (lf 1134992876326060056) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 981894677983346760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 9002677717688710758412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378251) (lf 1080959579020197934) (lf 891820483057057852) (lf 1946378251)) (node (lf 11585104750433446215706) (lf 7379481341585722294300) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1843297) (lf 105015306608690) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 972875385979420692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3195205) (lf 118759604289572) (lf 872488965)) (node (lf 319523) (lf 117660831383638) (lf 13556645962) (lf 319523)) (node (lf 118760746303684) (lf 9298086850338686091310) (lf 118760746303684) (lf 118760746303684)) (node (lf 1639378441600868452) (lf 13556768842) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11476885643) (lf 3539313) (lf 990883183661121574) (lf 11476885643)) (node (lf 1433745) (lf 8264961079325340647440) (lf 1433745) (lf 1433745)) (node (lf 12396644407632502259728) (lf 8265069186607118663734) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 66528305913909) (lf 8117369107938839773192) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 113262784528408) (lf 14496972850) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 1135006070465789976) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357895706) (lf 8855401038958056620110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975708) (lf 97865930522636) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15944730714125) (lf 878304194132918326) (lf 120952453726268) (lf 15944730714125)) (node (lf 8389107765) (lf 819740899725983772) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 860288693293219852) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 7305793440084505690132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 882786900221427845) (lf 3539279) (lf 118760409694244) (lf 882786900221427845)) (node (lf 819750800901554310) (lf 123158389522528) (lf 120960775323728) (lf 819750800901554310)) (node (lf 14698504331) (lf 819754096281436212) (lf 14698504331) (lf 14698504331)) (node (lf 7449960527) (lf 134154915668084) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537279629) (lf 3441021) (lf 120957419880486) (lf 10537279629)) (node (lf 133602945179827) (lf 8265069165716397735952) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970752647314) (lf 981886979388637242) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 8117450172732132589576) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840616371454885892) (lf 837759151358033948) (lf 7748515317645549535288) (lf 83418980840616371454885892)) (node (lf 31339772813337) (lf 109959216431128) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555817045) (lf 1008926169741606996) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105583) (lf 108861046964236) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 107214866645050) (lf 891820483728162884) (lf 121506840682645)) (node (lf 680003) (lf 9298059818845317169180) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 105015306240036) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 945837291111841812) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13745036271623) (lf 3539287) (lf 14093533220) (lf 13745036271623)) (node (lf 10994736881380318601250) (lf 963849490866044944) (lf 134154512400466) (lf 10994736881380318601250)) (node (lf 1062970471896088716) (lf 7896134304032744914996) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129856946257) (lf 666607514057605128) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13892722831) (lf 878287698908119056) (lf 882798990822244394) (lf 13892722831)) (node (lf 64325255864371) (lf 8855446040869469945872) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 7896134315027861192776) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 115457848393736) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 107212853674012) (lf 1062950674377605176) (lf 5838921751)) (node (lf 8120639513) (lf 1008923970718318616) (lf 8120639513) (lf 8120639513)) (node (lf 14832853149) (lf 1080981566367072342) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 81369229459476) (lf 1056893) (lf 1056893))) (node (node (lf 188431) (lf 1080973872671359048) (lf 13153992772) (lf 188431)) (node (lf 1630279) (lf 9298122869240100470812) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1098983323848310826) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 134150351650836) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 882803388063301668) (lf 1335429)) (node (lf 2214797329) (lf 131952334995540) (lf 13288210502) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 8264961095818015064110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 778300) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3309923) (lf 7453286337776762372134) (lf 1006739467)) (node (lf 1360147563759878182) (lf 6715425569931664982032) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 8781650092016033906830) (lf 8855446060660679245876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 747672308961034248) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715081) (lf 107212048367632) (lf 1098976173398392882) (lf 10805715081)) (node (lf 134702322573461) (lf 95663149137944) (lf 134702322573461) (lf 134702322573461)) (node (lf 15034163414) (lf 9298167929425630068808) (lf 15034163414) (lf 15034163414)) (node (lf 114852675792889672658419772) (lf 882782497342259212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85232590957988797898440714) (lf 1135014320159031342) (lf 118760409694268) (lf 85232590957988797898440714)) (node (lf 855786745484361882) (lf 6715425576528734748700) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 106390194929471084095471648) (lf 1564767) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326217) (lf 7231952420594004721684) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1098979471933243428) (lf 1409392645)) (node (lf 1400995) (lf 1008926176385433690) (lf 115462277578826) (lf 1400995)) (node (lf 118760746287240) (lf 1080959575597416494) (lf 118760746287240) (lf 118760746287240)) (node (lf 1941739) (lf 778320) (lf 1941739) (lf 1941739))) (node (node (lf 1155085) (lf 3342709) (lf 972885282792177702) (lf 1155085)) (node (lf 16107552912) (lf 837748703581650960) (lf 16107552912) (lf 16107552912)) (node (lf 50033618231379) (lf 1080963973643927606) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 828737102253850632) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7748434236364146507923) (lf 119859854393368) (lf 134152364916786) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 981884780365135896) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 981897976518230094) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 8117396131735627300876) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 981884785264377910) (lf 118761349333052) (lf 51131384569877)) (node (lf 1564859) (lf 7896044218846057807900) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 9396019212) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 972885281584218132) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 118760543928356) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 1135039058432458864) (lf 14764703824) (lf 8486322024707295297670)) (node (lf 15906463941) (lf 8264979113515059462196) (lf 15906463941) (lf 15906463941)) (node (lf 7449731119) (lf 15838576735) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246853) (lf 3383707) (lf 801734197529428010) (lf 10537246853)) (node (lf 133603213631667) (lf 963849490866536464) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 1135009369000935482) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 909801896888844296) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 927831143905607708) (lf 8707746009480191049784) (lf 810733704834072708)) (node (lf 8120639543) (lf 981897974504865816) (lf 8120639543) (lf 8120639543)) (node (lf 51133398294557) (lf 1080987063388209236) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 9395896332) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 1008908582051905594) (lf 108864805060676) (lf 8117288054694580748428)) (node (lf 1728707) (lf 8855364982673246896156) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1564708) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 1062930883168305172) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1140924421) (lf 3473755) (lf 129756868476964) (lf 1140924421)) (node (lf 11745452171) (lf 79172890460176) (lf 16376332404) (lf 11745452171)) (node (lf 61028331806795) (lf 9298086853637220974644) (lf 61028331806795) (lf 61028331806795)) (node (lf 13577380161132323242064) (lf 666607517010395144) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892706439) (lf 810727102260609040) (lf 118758664962090) (lf 13892706439)) (node (lf 29140480991253) (lf 9298239956233342550032) (lf 29140480991253) (lf 29140480991253)) (node (lf 12617996332616565440534) (lf 927851482454802504) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599027) (lf 1098997065461956616) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 819750800632234030) (lf 115461069619256) (lf 14429642887)) (node (lf 12416630964) (lf 1008926169741606936) (lf 12416630964) (lf 12416630964)) (node (lf 139103322218653) (lf 9298167939321234718810) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969249) (lf 9932406804) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 113262784577614) (lf 115461874925636) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 9298140883638609985564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 12819251250) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 91263491948580) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 11945787428) (lf 1335431)) (node (lf 6509830161) (lf 13087211604) (lf 990910678565617734) (lf 6509830161)) (node (lf 44535120453641) (lf 8855274920576303972398) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 13154115652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033287691) (lf 3244397) (lf 972878685722312742) (lf 5033287691)) (node (lf 11745452175) (lf 810727103401459728) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192783) (lf 9298239976024551850036) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 972870987127537672) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 107212852920344) (lf 108863597101106) (lf 5570207763)) (node (lf 1098979476296319124) (lf 900818886352863256) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 963883575726997582) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 9395535884) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698127515) (lf 107214463991860) (lf 990900775847247932) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 810733700471226396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345441441) (lf 891787499385962504) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260685) (lf 101165002326036) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 5369200676) (lf 4630683653)) (node (lf 3691372583) (lf 119857707155546) (lf 1098997069891141706) (lf 3691372583)) (node (lf 12175256455500754599946) (lf 8265123225404600696878) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974509) (lf 14093639762) (lf 1974509) (lf 1974509))) (node (node (lf 1206980094371930122) (lf 3449251) (lf 108862791794726) (lf 1206980094371930122)) (node (lf 32439284424723) (lf 8043681215233716191248) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438020455122562727954) (lf 8855446061760190873654) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135041812513980596) (lf 9002839845076273135624) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29139004497941) (lf 131954482479128) (lf 101160438956088) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 1008908577555300376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 9298167932724164952142) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 118756651532300) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 1080963977066709046) (lf 120960775323708) (lf 85837127663781805736280084)) (node (lf 175930450870328) (lf 9297996768450533867548) (lf 175930450870328) (lf 175930450870328)) (node (lf 1876131) (lf 860288693830090772) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 7748524305053594992660) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3342675) (lf 13556596772) (lf 13355786375)) (node (lf 3825508361) (lf 702640708586242064) (lf 16375513168) (lf 3825508361)) (node (lf 15906463885) (lf 7600959377255090946100) (lf 15906463885) (lf 15906463885)) (node (lf 16175194287) (lf 630578717038575624) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973575) (lf 3539327) (lf 972878685990748202) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 79172890951696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672045637) (lf 8265123232001670463546) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 111059801817096) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 963877533110681628) (lf 8707755016679445807160) (lf 810733704834072708)) (node (lf 466997) (lf 1135020364117164056) (lf 466997) (lf 466997)) (node (lf 68725987057693) (lf 1135039055815114836) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 1098997065730392076) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489035404) (lf 102265521111098) (lf 7748542345840383574084) (lf 990879889489035404)) (node (lf 11953940559313576148996) (lf 981870486714220572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 882810541734133802) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 115458653700116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899086345) (lf 3244381) (lf 15838576676) (lf 4899086345)) (node (lf 15771984011) (lf 7379400270195359711248) (lf 15771984011) (lf 15771984011)) (node (lf 100948774286038799349235726) (lf 1080962874132299828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248952557) (lf 8707529810309797806088) (lf 17248952557) (lf 17248952557))) (node (node (lf 44531361898509) (lf 900809545336029200) (lf 990910676686569514) (lf 44531361898509)) (node (lf 33538930286613) (lf 837755296490422296) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415315) (lf 1008916274136907848) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315739) (lf 129751499767816) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143619751945) (lf 95663149137955) (lf 1062968271664152632) (lf 18143619751945)) (node (lf 1531963) (lf 1080987063388209176) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1080987063925211232) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 91269397528596) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269903) (lf 1008919579315667022) (lf 1062968272469459012) (lf 1269903)) (node (lf 118211393167559) (lf 1080949680529866780) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 909832140437930040) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 118758396182564) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 828755793682972708) (lf 548869)) (node (lf 1564815) (lf 1135020366734786638) (lf 134153572876356) (lf 1564815)) (node (lf 127007083520135) (lf 7379508373079091216430) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449960523) (lf 1062954527768805432) (lf 7449960523) (lf 7449960523))) (node (node (lf 79174032212100) (lf 3408225) (lf 7453250308979743342630) (lf 79174032212100)) (node (lf 1941645) (lf 8264843985735028801552) (lf 1941645) (lf 1941645)) (node (lf 113813078204559) (lf 8855401024664405458996) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 909801896485879816) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389081661512728588) (lf 963877532305375248) (lf 972878686527619122) (lf 10035389081661512728588)) (node (lf 33538661720085) (lf 1008892084880637976) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 8855401035659521736776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 7231790286609372577804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598984) (lf 981891932828155950) (lf 129754720993336) (lf 10330428900450345598984)) (node (lf 67623924883483) (lf 138546787581976) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827035) (lf 105012756471820) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 801722101559345172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3522881) (lf 909828284765110308) (lf 1335443)) (node (lf 123156108116112) (lf 1008923977362178134) (lf 945866977925791818) (lf 123156108116112)) (node (lf 110514274869385) (lf 8855337970971087274030) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639371844329750628) (lf 13288333382) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624254603) (lf 3457393) (lf 909818389160493094) (lf 13624254603)) (node (lf 96218744414351) (lf 810727105817378832) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843385361) (lf 8043681236124437119030) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727597867093) (lf 801715505831755784) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 102265520603160) (lf 1098976173398556722) (lf 12013707411)) (node (lf 31339772796967) (lf 1008905279020367896) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961290) (lf 1135020364117213262) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224653533) (lf 7453232280287582666764) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698373275) (lf 1135006070465912884) (lf 13556596796) (lf 14698373275)) (node (lf 68723570860085) (lf 810733702887145500) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564909216) (lf 9127583752) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457297) (lf 990873288056471572) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 134148203708452) (lf 10000375941)) (node (lf 127005875364007) (lf 1080987066810892384) (lf 990907372917112912) (lf 127005875364007)) (node (lf 15772278987) (lf 7896026217641687826484) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 1769567) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 3375485) (lf 9002956955159259398182) (lf 1155211)) (node (lf 92487031319405306755432466) (lf 927820693713305616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970954113218) (lf 927843783457488954) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 9127297032) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 810737553593761820) (lf 1062950674377441336) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 981894675969933336) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1008923970718318676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093889000144529899614) (lf 8117450174931155845132) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 121506572230805) (lf 927843788759089210) (lf 1098999263142838332) (lf 121506572230805)) (node (lf 565315) (lf 8265042150715703230492) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9932890132) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 972888580119150612) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 134148203872292) (lf 13356032135)) (node (lf 32438747488267) (lf 900799095143333904) (lf 120960372670546) (lf 32438747488267)) (node (lf 120959836651660) (lf 900818889574252596) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040714415) (lf 972854494452875272) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 138551552344099) (lf 93463857561642) (lf 5301985295)) (node (lf 33538930286643) (lf 8265123208911926280208) (lf 33538930286643) (lf 33538930286643)) (node (lf 12544200348022960848916) (lf 9298239979323086733370) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1693423836756623416) (lf 1062924286098538504) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 5838675991) (lf 1080953531236483100) (lf 118759604486200) (lf 5838675991)) (node (lf 66524279119897) (lf 8053751832) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218715) (lf 8855446079352376918102) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 828743699055018004) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 109964249694280) (lf 945863679390908484) (lf 221207)) (node (lf 125907571875973) (lf 8043744272225569259548) (lf 125907571875973) (lf 125907571875973)) (node (lf 134156258156740) (lf 12819185706) (lf 134156258156740) (lf 134156258156740)) (node (lf 3457321) (lf 1098997066267262996) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 11408850980) (lf 1106053)) (node (lf 2214830097) (lf 119859854393428) (lf 9002920943954426413126) (lf 2214830097)) (node (lf 7896134315035445444742) (lf 9297969756748374245422) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 14497079356) (lf 15906726091) (lf 15906726091))) (node (node (lf 109960827576454) (lf 3514795) (lf 8707628905994274553894) (lf 109960827576454)) (node (lf 61026049810471) (lf 6641611572038928285712) (lf 61026049810471) (lf 61026049810471)) (node (lf 999912930287337614) (lf 8855419039062914973748) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 990866690986508296) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 1080953530431176720) (lf 118759201669170) (lf 9731956873)) (node (lf 93089501971846011145191444) (lf 810743593928343576) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709622509769) (lf 9298140907827865796680) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329235005) (lf 747674506507878412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 95668451344430) (lf 909834881834975292) (lf 3959660571)) (node (lf 102816351084699) (lf 7600842270470639566876) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695248) (lf 105015709261880) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293443) (lf 97866467393556) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 990893079265738788) (lf 1409359877)) (node (lf 352291) (lf 1135024764781297750) (lf 1098989367538090058) (lf 352291)) (node (lf 972888033719779464) (lf 963865983540953134) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177963) (lf 1098989372571549770) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624369291) (lf 3178869) (lf 11140562982) (lf 13624369291)) (node (lf 1974447) (lf 819734305072136208) (lf 1974447) (lf 1974447)) (node (lf 12396716465226540187664) (lf 8855364996966898057270) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 68727329169461) (lf 97865662087176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013756563) (lf 13086916632) (lf 120958225186866) (lf 12013756563)) (node (lf 101717107957927) (lf 837769590141796376) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825607806998102042) (lf 963883578008715342) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606910172) (lf 828739301277106188) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 33537319477261) (lf 927848737836482614) (lf 655420) (lf 33537319477261)) (node (lf 8389107741) (lf 9297978754052024352796) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 945860934504169484) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 7453367392674450538516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3178833) (lf 990899676335603748) (lf 1105927)) (node (lf 1035927981531652258) (lf 1135030262339436640) (lf 1769552) (lf 1035927981531652258)) (node (lf 129207314800843) (lf 9297978767246163886132) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960495) (lf 14764728412) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537279629) (lf 3506557) (lf 8707854085975643488294) (lf 10537279629)) (node (lf 102816485367955) (lf 8855364976076177129488) (lf 102816485367955) (lf 102816485367955)) (node (lf 8929206034056095482002) (lf 1008908577555513402) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 107761266884616) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371656237060) (lf 878304192388087836) (lf 972885284000137272) (lf 83418980840616371656237060)) (node (lf 66524279136309) (lf 1135017065582231576) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 1080983764853276756) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 7748542315054057996300) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 963877535123947578) (lf 7748524331441874059332) (lf 121506840682637)) (node (lf 1614019) (lf 927827290783072284) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 105015708942372) (lf 1597603) (lf 1597603)) (node (lf 3473695) (lf 118757188567060) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1140924423) (lf 3359067) (lf 1098993765584617508) (lf 1140924423)) (node (lf 10994736874783047434250) (lf 981863889643962384) (lf 14765719644) (lf 10994736874783047434250)) (node (lf 129757137633420) (lf 8265069185507607035956) (lf 129757137633420) (lf 129757137633420)) (node (lf 13577380161132323242064) (lf 666607515668217864) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745222795) (lf 783715955024183312) (lf 972885283060613162) (lf 11745222795)) (node (lf 33538661834789) (lf 1008885489422041104) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003799) (lf 8043708267617806041160) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615675) (lf 9002956938666584981512) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 1134996726765027356) (lf 1098979471933440056) (lf 12282159251)) (node (lf 8120639513) (lf 1080981565829988376) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 9298239994716249522262) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 945837291111481364) (lf 8658034801) (lf 8658034801))) (node (node (lf 778263) (lf 109964249989192) (lf 1098986069003206724) (lf 778263)) (node (lf 47834058006599) (lf 8265123215508996046876) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012120989734) (lf 860288695843356722) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3260715) (lf 765703198936973348) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 97861903990820) (lf 1597573)) (node (lf 270361) (lf 131948912214083) (lf 1098987168514834502) (lf 270361)) (node (lf 1646665) (lf 819750797746552878) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 891820484734795844) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812045835) (lf 3342691) (lf 801731998506172454) (lf 1812045835)) (node (lf 1360147563759878158) (lf 6862999522521609830416) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 53331750412361) (lf 1008905280631341108) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 747672310303211528) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 1134996725959720976) (lf 882803388868755506) (lf 720655664502898824)) (node (lf 134702591025301) (lf 1008901980485435416) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564376776) (lf 1080973869785677896) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672658288700) (lf 909804095509135372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 837768497676632116) (lf 990899676335603772) (lf 10537361555)) (node (lf 1126004372998078634) (lf 6862999529118679597084) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12987084341976450596896) (lf 860268901815189512) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178765) (lf 828743700665794580) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 107756703416356) (lf 2483134469)) (node (lf 1466531) (lf 1080983768276009050) (lf 9002956974950468698186) (lf 1466531)) (node (lf 1663051) (lf 95665565368366) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 118761350226002) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944059559947) (lf 3252619) (lf 107763280150566) (lf 15944059559947)) (node (lf 1466419) (lf 9297996761853464100880) (lf 1466419) (lf 1466419)) (node (lf 63228026200147) (lf 8855401025763917086774) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664576181) (lf 7748461248061741924360) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 123156241842200) (lf 882806686598266936) (lf 1220629)) (node (lf 135802102669479) (lf 1080963973643681816) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 9298140911126400680014) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 101164465455116) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 981891933365026870) (lf 990907372917112892) (lf 51131384569869)) (node (lf 1564855) (lf 8264979100320919928860) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1098983321835044876) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 8117450179329202356244) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 13288128548) (lf 9597689991)) (node (lf 3825524773) (lf 1135039060579942512) (lf 1062970465587003472) (lf 3825524773)) (node (lf 13624713357) (lf 8855274923874838855732) (lf 13624713357) (lf 13624713357)) (node (lf 16175194347) (lf 16375513183) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155205) (lf 3408255) (lf 828755793951522858) (lf 1155205)) (node (lf 133602945163411) (lf 981863889644453904) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158341) (lf 8043744288718243676218) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 7748542312855034740744) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 927848736091652124) (lf 9002893914660080746552) (lf 85771907383428)) (node (lf 3825655833) (lf 1008919572671741976) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605853) (lf 123153356161108) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 115458116829196) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084564) (lf 1008913531397734458) (lf 8707755023276515573828) (lf 990879889489084564)) (node (lf 1613893) (lf 927827293198991388) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 778276) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 1098959680724140052) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1677795333) (lf 3490139) (lf 134154915053604) (lf 1677795333)) (node (lf 15772016811) (lf 1134986279256260624) (lf 134155183489116) (lf 15772016811)) (node (lf 61028331806791) (lf 963869282075836468) (lf 61028331806791) (lf 61028331806791)) (node (lf 1657395039200723024) (lf 7748299118475156291592) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13892968591) (lf 878301992559493136) (lf 990885382684540970) (lf 13892968591)) (node (lf 64324987412517) (lf 1134986279257047056) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672278) (lf 9298086864632337252424) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 120955406614536) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 878301994572759086) (lf 9002956965054864048184) (lf 14429905047)) (node (lf 12416630964) (lf 1080983764853276696) (lf 12416630964) (lf 12416630964)) (node (lf 16980353181) (lf 1080983765390327898) (lf 16980353181) (lf 16980353181)) (node (lf 1056881) (lf 1098959680723779604) (lf 1056881) (lf 1056881))) (node (node (lf 1319055) (lf 963883583041880142) (lf 9002956971651933814852) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 8855446047466539712540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 11946156082) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 882796790993436708) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1098976173398310948) (lf 1597575)) (node (lf 794657) (lf 138549404860500) (lf 14497136710) (lf 794657)) (node (lf 44535120437257) (lf 9297996778346138517550) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 1062957277017636932) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 3342701) (lf 8117396146029278461990) (lf 2885902347)) (node (lf 16040452267) (lf 7896017190651223769104) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412305) (lf 1135006070466347060) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867123) (lf 8117333079141820743688) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570256915) (lf 95668450738200) (lf 111062620389426) (lf 5570256915)) (node (lf 1098979476296319124) (lf 927840484519739416) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398278219) (lf 981897974504915022) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 6272640659568023879692) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627475) (lf 1008913530995081268) (lf 13288128572) (lf 12550627475)) (node (lf 4094124085) (lf 7896017197248293535772) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214564942040) (lf 945860934235734024) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293453) (lf 9002839851673342902292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 14496006180) (lf 4630814725)) (node (lf 30239724199943) (lf 119854821228611) (lf 120959835799626) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 981880384332185646) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 1062964973599031378) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206980094170578948) (lf 3506553) (lf 7748542329347709157414) (lf 1206980094170578948)) (node (lf 63225878470707) (lf 8265042144118633463824) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020456222074355730) (lf 1080963974181027894) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554908754100) (lf 74772159889416) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 46731190542357) (lf 13087211544) (lf 945857082320977976) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 102262634922008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1080977168320561230) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 990868890009960460) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280076) (lf 1080971125167358006) (lf 1769532) (lf 85837127663781805736280076)) (node (lf 1441222253529727008) (lf 7600959364060951412764) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1925351) (lf 882810540257738772) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 8707754996888236507156) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 115454224498724) (lf 11208351879)) (node (lf 162731479318564) (lf 783705503086870544) (lf 1099008059235991632) (lf 162731479318564)) (node (lf 15906611397) (lf 900818887158333492) (lf 15906611397) (lf 15906611397)) (node (lf 16040943823) (lf 6567671468958578475016) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 89619861889040) (lf 101166478721066) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 1134986279256752144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995510293) (lf 8855419042361449857082) (lf 51132995510293) (lf 51132995510293)) (node (lf 1112522164304265398) (lf 8707773004689676255240) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 98966516703364) (lf 981874339434151964) (lf 909828285167910968) (lf 98966516703364)) (node (lf 3825639449) (lf 117653516222488) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 138546787582036) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 120955675049996) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 107214866939962) (lf 972888583340376132) (lf 270363)) (node (lf 97926681115941660810297348) (lf 1008892084881096732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 909832139498405930) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 9002956945263654748180) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899151881) (lf 3293533) (lf 16375513124) (lf 4899151881)) (node (lf 8633913991695749628042) (lf 7600761199080276983824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 98964100251700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541484) (lf 9002677715489687502856) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44531361882121) (lf 927831143100301328) (lf 120957688315946) (lf 44531361882121)) (node (lf 64325524332597) (lf 900805692213133336) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441748119) (lf 1080973869248577608) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 134149546344456) (lf 16846315707) (lf 16846315707))) (node (node (lf 84626873552489231146975240) (lf 95668451049518) (lf 1098997068683182136) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 123153356161048) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 9298240000213807661152) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 8707610881700160389140) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564827) (lf 1080977171206242382) (lf 1098997069488488516) (lf 1564827)) (node (lf 127007486189767) (lf 9298239962830412316700) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449976939) (lf 945860937456959544) (lf 7449976939) (lf 7449976939)) (node (lf 3227955) (lf 990883183660941348) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p37930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ec644487b9917a1ee2128c5f904a14ebe2e086bc8fcb22f43f253ad8aa631fa435c88f10d5202e45e880aa7571c1464853a984e60e529d3c19b03a53e0635983df106622ca7bccf791f014e963d888b2a747019c2fc8414a74303cc077802a87bf0f1c1ef539f8afa1de42c9539d8ef2156c09f9383261e4e6a859c3a127393dee7bd84db09ae3ed27bdcfd909c647c2598c3691661132e1ea84ca9ef33de47bd84e321653de626d84d71ef14e762ad9374a73708441d09399831e06f29cbc4db23e54e5627184db23e94e4e0d280e90411219e3b88581271e12d4437887111aa232c44288670b26078427b53918ee2156c9c18213112206f43e4c8290f914dd610f9374a71f064c37984b50a554e3637d8396a7173dcc8258f6b09aa413a2cbc57d0b2d0fae02283eaa713196432b85d0a70f15f43b885930dc24e1644488bb917a22ea9c1c57d0426156c2c95381819a076a734cec71cd606c473d4e619cc239a40da81b71cb539a673c81b11cd139867378e6103663b129bfc05b26fb010c043537b9fd6480c26c926889971a64265536d86d24db28ddc199018a074a863c77b0c761caa85dc5890db2100c2854f819f02431c26c90baa3373eac8dd84d92335132e09984caa6f324fc03c8914a6ef2d3403c8ac2a6eb15f43bc859325fe0f029b9c191096a14a29b8c3d30c3617429b7c5c3003e094a1ccc3b507314db61a88b38a6d704a42665369802e007c04353678086055c9b2c01b010d4d8e2c485850a294d862c38589098d4d7e2fb85f30ec50b1611882c499a72f8c1d08cd2a6bb0f5409484caa6b71bec1cc4f73a6b63dbc2688f72a6b7137c26c906aa6b30f542654b3186a22cc29abc04301194d561a18173011947668ec91e508e647ba9a9c0df05314d46110857726990e6e1da839aa69f0ed437d839aa69b066c0ec534b8ece1aa438b5349989a4d0a9a3c22f013209aa9a2c6650cc217421edc3c707b54d0e117809904e1169e3bf85a6a68347ec20d921e989b1fac3cb4b1b86922c6c1a9836d18992c6e1a48b2b06aa2c6a99fc7690e2d4ab61e58609255a4cea99ec3b50d161a3c1cb533b845e028413853398bae0f82419c88310651ec644187b0a66f0dbc3594efb906a1ece40d87b28eaf088c3ab87490ae61692766ceeb1df6135c76653358b7e170438352978bf24a5a999c7590eaa1d4c123834504060aaa124c7590eaa092415544918b0a03b424853318c964cbe06f8296a65b1db41df532b8afa1dd42548594a6530f1c2eb83dca64f175401892e8a64b026497753238baa1c3431553218bb218141178099047209bc98ec7eb0fa9211630480a10bba00dc42292e911061f72422c3cb0f3e211498e531f814209ba98ec43f094202ea3fec8c30ff94c6e0768116899f04cc267531980660f7298bc3d100c203dc20a50d5845e08c486a42518466019c1518250a62b0cbc94b42d780564a7416b8340a62720743f9c8d50fe54c460fc8207022d4c3e44387c391961f0a37bc6f70dea1742986c6130cd14c2e1198250a52f08cc94b530983d2041a983c1910a594c163258676a607192c11e8298a56b162c07b92b4a60315f410f92fb0b2a4bfe412888d911e223297ec35125f7087c1e152f9847a192c14c81ed06594bde37981930715077634c813305bd076e0ed81f303b94bb62d992ed0c554bd62f6805507f14bce05685c50b8616fc13f819f00551e4e3eb88c50f254b6681692d922fd4bc644e87d8a5df00b407f80baa5db226c4618892847308ac01b8238a5d7180c31352e984564b9e1848238a5cb181431352e38e1a18a2970c3dd0c564b7e417889d916e227296ec30925b71c3435a478d8f1a22c435a52d98612450296bc6dd02ee0d0296ac22b047120fe41f88c310554b4e0e88156a5a3176c01e84e307c14b3e26d811d02994b362ee830d04714b2e36e81770a114b2610981f10b261f2c46a8884a58f0534962c7db0f5f22843d752c3907e230c3cb52c182ce1b3495fc1870dce057e3de888f117d056637c85448123057c0098158811f0244007808e8c5b16142d346298c5a16ac31452bda56e055295dc6030c554ae62e886690d161d8a95bc1250246082295ac66709211cce2c5866709291cc639887490e654a4e11b831525254ace2c5849090731d1c33b88d311aa228a41bc8c3107d1e163c28836800b001400182f310711fae46187eaa5631e1c42048598f1a216241cc37f0d0a0b1a400c78d10011e1e3c38838a55f0f3c1f552ad887e4aae3c887f0a55318ac953c83f1186226a3f1c8c50fc54a96093815c8f231e4442252a38ede1b8a3f0c8c30fc11fb63ff88b70fd94a8644587a791521e9a94fc17102ea00aa94ec17302de00aa94dc6f9033a151294cc0df02114a5e03382528d8b161c22284908d7f1b142dc86be86930d841a4835f16714a568a784d122e14a4e093868f05bd4a460fa81fb03b14a3e0fb81fd03b14a368c28309205d4a2e26e84d122ed4a1e1978374a50b08cc2e082d504a94a0e9429283250e411c1749114a50b4a1417f82e705f6407a944c7510e92066c1cc528785da0c0c8095283a5064a1694282f306124042942d03505de442a941d02122060bdc8a4528180be018c104527f808e057293ed27d24fe00b40188f00a4ff49f473680371cb549f601780350076397293dc21f077d) (ReplayFast.packedGroup 6 0x159c3975461831e0e840df5419875e5062a2fc0df020d5176122834328b71d6c15554598aba1dac2ca53059116229c98254578ae21cbaa2ac54b0aa21cbc37c8c90a8a71bbc1c654518efe1692a27c5e5255d51363b6944b87821c64a24c8a1103d511e41e888aa88b151c64854438f421f42a20c6f9287f0674a00543da7aa19d2a1dc5972762061aa1cc43708fd50de3be857127b950d63ef88348f471fcc3d15433877e50c69e88186a85f4a741a1542d8e0a1522a15c13f030550a631b85d0a84f0f049e981068f931f24468542583261bcc1c65423832614b2a10c437088a4b84648541f80b64c2a984d309037d507632e867ea837059c0c354198eda0f02a0bc54b0aca324463f81910dda14ac0de84db0e2d50569ed8180a82706742a3541180fa0422a07c5f9082550360fe8116a81706442ab94098dda14b2a03cba716560dec0488c7f06d204fc2af8f9aa80b206c4675403a7c24fa2a00c4450a8d4ffe2ec93fda7464bc43155307a60e4fa29fdc44525694eee11193baa7f311149fbc1a70e0a151a9fac3fd091d19e609f81bc8ce719e439c8672a7e708449f8c77707814fbe03c8b2aa7a71ea441245758aea4f4a9f6c77907814fae44687f8a7d31de41e092ff0b294f9e3d38108a7cb4f5433b53e3914e19da9f0c55b18fd4f7e32280d108dd22b641388aca7bb08942d253db8f861eda9ecc5710b494f5e1b483baa7ab22ac2cb53d3844616929e8c7bd10494f3e1598aa6a79b064437684b50a554f2e32486769157223445553c98abe31fa9e3c65505311eae08487ab0ced1f163d387c4a78b216441853c38dda14aa9e0c8a1112d4efe4508886a77b4cac9508108a77715cc2d253a9844618b29c9c8330f9d4e3e2378469088a15e29b9c7d311094db60ce8c90a6ab1054218533980ae0164104400d801a1f3a98fc1f111291eae3d588aca633196c2494f818bb63e02983c55918fd4bf632d867ea5d30ff428552e18dda22a296ec0e102114b362ae93b8a59304cc34c82e0a55b003c00d815ca5331c5c2ea871885af0edc16b48dd8afa4b2246dc3c725c1219e366886691b30edc9aa48d78afe4dca2c9c7710b2523562ee92dc91a70ed49d448cb8b0e4e4a464c57f271d231605092ac91870dac9b648bd878e4ce245bc3c7263122c6304931e915315fc983488f80764b32441c5dd25d121de3bc92fc858308c4160426d845e09b2138c22f04e109be117826e88870f2c221482984364a622cac57d0b290fe61e483f8848708b4121443f879610fa135c22f04d50b1e11882c6858708c416143dd878e0f721ecc3c707b10f861e383e089770f3425d43f587920fd21fbc3c907ed0fee1e483fa89730f3425c44bf879a12fa294c57f0a5114b62bf852c88ff160c23f45278afe149a3e5c8290f95209e41488268ff720a43fd47e990521fa23dfc8290f7d1eae41487aa83e3223c0f84863911e218a3e3c88f0f8d212e447884a9037223c43b47a9911e1ea23dec88f0f79206640d88188fbf206c3ef47a190361e823cac81b0f29201640d8804801b220c006487f910621fa3cfc8830f3d216e441885a914f22a445348499152212241ec8a910791fde45487f68fcf22a43f34861917a2182403c8bd100d21a645e88689143232c4644871919621c242fc8cb10bd204e46588128fa723543e9478f91aa1e3a437c8d510dd219646a8864908f2354423481191aa2042404c8d51011226645088b0902f228440b4195916e065243ec8b710f9210e45b88428f3722dc3cd4851918a21422d9c8c30b651e0e461878290ab230c42a474791ba1d1a44bc8d70e8d225646d8746912723643a347d391a61d1a2f7c8990bdd16ce44985b28fa3225c2d947cf912a16ca0f8c7d103e11f363e781f08f971f4c0f847c18f9a07c23c7c7cb03e106563e08194801b1e3c006478b8f1600323c4c78900191e0e3c1800ca5cf08ac2ea92e68a5f15fc297452b8afe14aa279c58109e513de2c084f689eb160427a44f98b0213e223ec58308f9120e2c184828903160c240443d879610f2220c3cb088110ee1e5843a897b0f3425e53b98afa164a2c7c57d0b1d16462be8590a73f087c9cf538d876a4e321f5c3cf07d505662c381588b4f16142d35371846a4dc29adc3b526b54d460679350a6d70f549b553158bf24c52995c21d26554ede3bc92faa677182499d424981e60922267c699099d4b461e392d0a747176411c52f587924bd294dc56f25350aae1dc82aa892b162c24a45418b0e1502228c3d308a1123e2c5848e891b162c24644938b16124a19fc3b7067d0d0e1db8342868b0edc1a244c787aa131a1cec3b507390e5e1da8396872b0ed41ca42538466094a127c233049d0956119825485b708dc16d42df846e0b7a264c3d509910936119824c88270f44209450d8b121432285c5890a1514262c48508867b0edc19e4341876e0d02171c23705c50b7611b82dc85c308dc170427f846a09fa20ac3d1082910461e88410881b0f44206440f87a2103a266c3d5099914162c485048a0f162428345a38b0a168a362c65b0d8915262c385488a8b161c2a245438b0e150a2a3c5870a8d16862c285a08b3f16142cf45a58b0a16929b7c3d127454d861ea93608b9f173c9b752cb8b124b2a0eec23703b94b5e1db92d682ab010c9b28154a76b04fc63f53b38306)) (q (ReplayFast.packedGroup 6 0x1ee43e04b2b8f921c5a553c8110f1e0e2c0b082b70681268e0c8852a934307f42a346f580720f74362c0bb0f4220d2267c4cf279e1bd45d392fb099e161464b821d094a127c6338c730cb6268c64f86c5134231640fb93f909262cac64883fd0a9e32240b3863d01b24e7c0ed846f111204dc21287b9030203fc7ac49a3974e4bec26785851e7e325a4d0cba725f65004362c3a3099e2a9c4d08c730d8a327c3bd93ac8d8b2a9c4d08c7301da133c32d92b3086e2e9c97d8585192e087c9f688251036088406786c503b24db4648818b281126865d382210dea4bec2678585192e268c4d0849718ce033c3abc1db251e07643ab8116954f2e9c97d84cf0b0a325c5538c7f1e7e327a63fcba725f6133c2c28c97154e08749f68825111a31fc2ac939e8b0b088ca2844cfa5f62e9c64d8585099e326c97d8ba70dea12a464b82230aea327c1d1940198b24f8606c934c899f326c97d8ba7099e161655382210b0a31cc07693e1192e16942d0874d092650042149403819a4c6aa00c58518e603b45d3822125f64f8464b85a50e9a124c067931b03b601749ab53e18b0a31cc5d3822125f61bd44d189a10946319c067931b03b607643abc043010652022c2cba704424bec37a849d192e4f7406785850ea2076c94792b7022e010c0ad44cfa5f62e9c37a89a30952129c2508c9718ce31cc11185750eae16942d08c9f0eca143c6448c7f04360f04412881b287e324437684b50aa646dc29588c9099e062c1cc8c58a79350c41e152fb8a962e9c2b98577192e327c3b58b2b04324bea381c70304f60e6a9d5c043267200aa7d3d339010d30369df93b8974f30347d38ba7192e08942d2877d280e327a5d3cba727c21de49e44fa7a7563e9a9f7c7b910420f0a9d5c7772756152c2b88c9727932e9c10892fba7722244413947f25f54eae5d38211193e0ebc2a5940326ea325a7d3cc9b0566303660693ab154e3e9c64d88298ef618e44144fa7974e1bd44d184a9094e128464b8c6718e61df42d2859f03e6143c5958c7f0122322409f93b51922155425a8fa71fb60e84267935b18b14ed637c9400a757303455386f50ae2325c2548c9b1e7f1dec9f74c0d993e2a9ca0b9497192e2e9c1089419104a1f1c1d78c0d19361dfc2cf8b2b27923cfc05a93b503853cfe55386f51e7e03fc762863d011e10ac2374c0da82e2e9c1089419104a1f1c40d86f5094231cc60680b527920ebc1089421037e51840c8944527563162606cba727921bd42508c73282e2e9c1089419103a1fcc412881b0eda0ebca1092b5234a11ac606861f2662512c37788c4a82f525c64b8ba70422506440f88a1104a1f1c40d876d075e505aa4bcba704225064412888d0aba4e7aa2cc401091d4116858825920894ec6109813f27624e0a9f7c6f5093e31cc9d6c65b0e9f18e433f46f58dea516411089a3134203349f793ad0aea325c3a7854b270207640218197033219149ef802b0e62179404192aea75b4eb464f549580864adc0ad5491833a15a40ec53ada922325c37a9459019a4eb2a48c6f528b20334110936d0e9d4fbe37a9459019a088408b928f0a964fbc37a9459019a088408b948f8ae64a3aa2ccc7f174e2cac1bd809106d204fc7cb54558b6e171c3605403a8321db4412881f10361f1c4509416a7af100424948298e5e1d5433f46f5a7ae036455393d70dea20a29f7cc970e9f1de4a4846f58aea325c32285770e6211bc23585e5086e31fc36086f50d1e1a34397874f0ef64a2494d8c9b18b2324437981930a9a14b4995930790e2221a414caa70436327c3b6930719360abc60693ef10521e9c411947f07854fa6111857328a14c1e9eb866b260e325c9d6c2230ae607649a6819d18b232441d193ad23594c1e3b68aa704364f5c15a9307074631640cd827307361c14648854f29214f5e5538ba7041e516464f9403016a0a1c9f48c9b0ef60abc606945f0f4e222c4119455192e15c4107872f0df6316459583a127ad51563bc94550b2952361e09489837e520e3e38824a7d35164a018281291a0a1c64f8ba701ae031c9f48c970efa15c439786fb18b22cac1bd83a106d244f29f4c777016a2a9c10789a31342523c39893e90742316437d934f271a4cf439781fd033e0b7c3a6948305554fa6553820f284e4fa40708551291231caa47c0b5154e152c22d932b256a222c63987a7291703840835403a8b2327c5538ba7041e1914a458c9728060e8462c948f292709cc1445491a8fe4c02a47d459193e2e9c553820f0c8a522c64b94030742316437d8779181a037ca468c9b0ef651543978595260215ac442888b19221fcc43787a7032220a412d935305261cfc32a88c50a59523633582b4a9171df42b8873108de1cbc2f286f50d815166a2c8ba6a9134fec6485459954e083ca0c8825111a516464b881f11421f1c40d876d075e505c9e491aca90f50d41ef45758efa15d2a42c06b0861520e12282d30055514e0c79452a903065c0cc802aa8a70ea4a29544583160644a22547f86d22caaa3ec68d26b951ee19c82dea8f3165c9d8d3b1031151de2f286c0a8eb1d2c3a9872ea8e71e8444f547184fe0a22982d305265551be36a8762a8db195423f46938d261d8aa35c655052d51a6412888d0b2d1e463c887cea8cf00e405f546580ba02229b6c54b0a9e4db40ec54638df2) (q (ReplayFast.packedGroup 6 0x9646c2830d0d6536160888d849b331a3c18982dc9b0b0edc6cc8da906260dca359c5a904b200fca8692d5022236146cf809d8d06136c08e83cd0b5208b43ea87dd0fb621543d88899097612f4967814b0d661ad436681670dda155c0c8820d0ece1b9c96088bf00a2206c0f88783013a14b2711c2570b5137eea808e23062637ea6eec2811bb9389626d868325b537e62d483b5076e327c1888df91bf7095c6fd4df9876e0ed464f82e5007e539c1db83b5193e0c442d48df91c13095c6d64df9876e0ed464f83112aa2049c949950d056e389470483b71c56230c6fc4e2b8d0223541438e529c1316a412b8e08814b0ed41dc80a49c4b011c712804709ae13749698e3a9c4b390c26892d31ca1376602081110111373e1da83b90c2202926e6c3b90569369628f844090db4bc431347878f9621b4a5d45a99bb2537c6ec8dcf1b4a00c42d495470f0e394c2318dcc8f0f36942d495470f0e386caae882f113a55a41dc86270cd6210606882b48f0f55a42d48dd92a5a38946d2805308ae38cc715841d08e621046f380a10f0e10fa420c2810b511e1e6ec83b7077221043c3955507ed551e6e795570bb2118c72945a99b4a36ccab18e532a8e16ac2d45547aac6394c6e78da500623764aa382831bce182471584551b9b373470d92d5286a55722d4cdd92a5a389402985a92aae11547198e2b083a11cc04d956507ed551eab18e531b66373c6d280311bb255acaa392d4aad73764a968e250faa1f7441b88332aba386c22a8e331c5611cc04d843eaabb373c018955d07b9558e30f9562aad318143018de72a7a38aaa83c37f2a0d559ea3992baaacb4ac421f55638ec21d441dc93110cfe0ad2ab0c3b92abf4c4415a555d9bb254b420d8e24aab71a349ac55278e22549a704c3b71c124a4c6f75559823a0ed41db950d05c61a3c72155579c36177c6ea55558bd2093aaa9c1210f0555461da83b72a9f049c171554d82ce529caa1c15f030537462f087290d75373e1db88c306f2373a6e6d54705ca550c6e68dd129c2373aaa4c797017137461738dd0aa8f0b94aa382ef05d25522aa5c00f0036056aaa4d4e11bf1551eaa18df4aa8b0ed41db83b9049a006c17185c1049d550e1da83b70772550616e82db0b82006c12a5501876a0edc71195011be10296052827eaa7f026405d553d876a0ee4a9dc61b016209faa9cc86b112954de1db88c2aa6b182421f55338b06039c0f8553186aa298aa97c85b0fb954b61db83b92a5717e40338254aa53109c1f555278bb24b5497892baaa4b0f84a728834aa471f543ee87d9106e1e7c44e843f0176128431355218fba1e7c05f551f89f6547602e8412aa3702843048440aa33026c9775517813602faa8ac3a1075e3352358c7db11321ac2a89c1d308c2075aa88c68d0d75543e1db8378aa1b0ed41db950b82661a641715509913a1892a83c001000609c43f682c6aa0b1f743cf80baaa074e8c3ec889d0bb2189a99bc6850236540c16288030ffa1ec445793370295540e1ab835902964e9435955018d1e0b72a7fc3a118b553f604c80bea9f71c2436154f986fe18149a154f78f361f62a7ac1d124fd53ce34687290d852e5e5cb83a317510fe602983f8a9e317941f554ef89f64d72a76c12902b553ae2f294e988560faaa73c8b529cb1f7c96a54e38d1a4daaa70c3b706e1537e1db83b929bb016c12654db875a4cb2a13c6ef0fa531461d683a318a12b0610d942695732b0455c8cf109422afa55cc4a9093a2ae2560cac119e6127c68854d9898a1432349c6970d25535e3778718a9ab1dfc9ee546d81ce51b2424c21d01c221242cb54d3819e08840ec54d1834e1c142a24c978ed6325aa67c0e901d600aa9ecc77d27b153369e983c2a997063ca64c6ef0715531e2b8877d298b191439754c38db60d12a60c76b0a9e1652a5fc2250c59522e10e849f291552f62ae81bea977059c36684f6a9730adc34e83208cdf222444588bb114e1b9c3a1866ea96f4a7401582cb068152662ab85551ab133d6a4c84a3093a33d2a5ac4a3092e2f52a59c49d17910cb61ad81650d9e0cb2a58c6cd294e22fc446886b0b2e52be0f084f6a95b05dc28654ab8a9e2c32a54c219030d529e36686e2825b04c40968208a94b1dc4a1dc2192875337e37786ed19bd528e3768553267d528610b83ad0eda0d7c1df549f876a066c10453d781ea196c9eb4d3f83360e6a568cad11a7e345c2508cf49a7f126c2538d3e95a32bcc5688499158552760ce844b0a8d526e692849f15b951ee2ac9374a50b4a14a3d54999a2e125c69f5497a92e35f4579849f1a7d525ea4b84a9094234eaa4bcaef093a2b42a3fc66701ee124aa22c04b02b5204e409881ea8834c4c14b53ed843e4fb2a1fc56b28815086a108aef1a76126c6895421a8422b4424b8ac2a843129424f8cf4a82f066c9ad54078d1e1b02a00c21b26621ddc3f993db903a0f0a984c20f0f521f1c984530589521dd42ad9304a5434a8408346bd8bc21af29e7c07b030d4db609e820d03794bee3768718902b20540de4f5980860222424c47f1092222a79fc2b925ed327e09382da993705dc2854c97a7724efc38b4c9187aa0f4c2a14c89889a06942a34c59888a316263fd3db037131ce3e5884c98cf06841044c598e921d342a38ba783fa4aca3e4c7c9037d20563e388148f83) (ReplayFast.packedGroup 6 0x2b3455c55b7833a1512adac2230b412b2e56584a5093634ca565cae7092e2b2a1abc07f06ae52a290cd219083a3bb2567c6fd159d56ce032840eab6307ec0fa81d4959f0674260856d0a892b365678acd0936129c69c4acd959e2b3424c8aec8c27184c2284acf894a128c24b8aceab5f15b426655ad8be21042ad5c06104113e36ad58f8d05de3dc2ad5c30705e24062ad4c22101d608228eac4dd09c63fa2769d1d51da63b3a8ead5a923aa47b2ad4c41f083648528eac41d23a93b4e77284191da536b66d685a8ab4f1a4c170458b8b1603b410455a5842e060a499c551277124c649889330ba1568e108821b042e297243ec87d10ad35a62be85811ad156861cf83a11745567e32f85d0ab3b15942228c590b4a07cc0fb85470eaa4aca950c0df09524a8499553018ef24c02240c0e109421924240559b8d1e1aea633c58718cd500e1109402ab2f0644acb4ac995921274570459191924c1c2c85599842606f2a60c21d093e5302acbc213037d51861089460ab2b1dc4a5352cf80760c3496755938d0a0b12ac8c31305bd503ea078bdeab1f219445c4da58082563a447cd231aaa127c56d44bd8a3e12f46d2422b8456223c98e88b0ab1f016cac24e07865e0b7c00d8e06ab1b0114ab4558baa1220baac4c1272b0f011c0ad55858222021aac1c049255d560630f8464aaff0d7cabec18327a20efaab9d57317fd55ee09086871bb555e60db80beaaef15746a65575865e0932ab9cd790aa235faab8c0b505110fde23983f69bc30e946f0556f80864d940ad556d8d0e0c9c1624c73843e1de41e192ff273d11fe639847eaad7010cab4c05b0119558e24e955d8eea16444558674aab302d423355578d1e049c18a82e0a74b0cbc94953638dc222ec4494d059a0a12746834e49a6c639221fbc0550bda0fda967c683274a4b3a3c5c8590f1555569dc9551a70a1b9aaa3c16704321dac9d993b8aa5b0dbc96055258162186c22855238d1e0b82a80c01908a14e969d286b49cb33964a808b750aba2deaa80c5510aae2e02a7dc68f0d8551ae073946a8b2b52d42ca54f381ce1954a2054e78eee192410d84a129c34f8c1e154db8eea12a499594b5915619daa59c77707794f8e9f18822a95b087c3bc86ed0a9e0eb4a6d94aba8921c5a9b0c68d26c1523609484c8a8970174207471b8ed61c6aa07cbe50a9e2f72a06c705034e0e6a978c76d0dda512a6cfc5d71b3d4b6e1cf82f925ed4b4e033940ea58f15f42ac86a70b264e143714e63a96a52cc5df4e59960a52ac5834e53825a4d62728c1f32819369604d8da4897b16c425e4dff808a37fc77f4e438136180ca9147af8f5e1e726ffce4309b60f940228e511bfe3bc2728c0451d21390e022804b1cf538fe3ad867e9c771be42a04e33860e06c496392d49c5f08ac4474e2b8cfe1dfc28a4e2581fe0302711c09b0175387e0ce85489c27026c301843e9c130c2c71281b111661ec49674e07865e094a702c32f05bd37fe341811d0456223c3ea8855097613b428b4dfb8ea61d2c6fcc6b90e5537d605780b1073537c636e94ac9bdf026c30192a9087d37b601b80311cc536e613c81a307291f8e09082ef058e36e496a45ad80760dfc08d82710fde1fac40087d5058e16b496a47d78fc61f5a6f5c31729c1379e346853126d5379601f85df07c137861d486b49bbf177c01f92d49bbb1dcc6e7c3bf1b7f31143714db98ffa1f526d9d4190f1e20726d5c211291902960528e128fa354cc44a40a5814a36ca136c5a9045a0ed41dc8241047e1f443c185fd012609fa052cdd5013a02946df803b1be20bbc1438e1f0bb24b543ea87eb0ffa377408d85a906fe18146ef82c0814b02946fa803f0bbe0b9496a87d50ffa1fac6e7826d050236e2136c37f1b5609b413585b11b93002c1634dab86fe0a1c6e486051b5609c400582c09b9f00fc2ef82e525aa1f543fe87eb0b52046c6e7837f05820b1c2d88ddf847a09b26e7c2811bcd372e1728dbb8bbe314e01f9524814b0ed40528dcf1b760bbc629837f1b95373e1da830718a60e8406c8b9c814b0edc0528e2306ea37ba602c6050c5502961778c051b96136427184df1b9e177c01f8ddf014a4b543ec889d1bf1373e6e78ded1bc237942f094f2814b396471f8deb0d1a37ec0524df98c0637e26efcddf2a7a0294a2a8e2e9bbf379422d8dde9bf716dc3604df98c561c2414086bf1bd9372e2ef803f1b72373c0528dc90bfa16dc2e392d50fb22274991862b29f6372a602c2ef0b520ed41db83b91809311641388c0980b0dfc602823d1889376e16388050fa12eae11e8baa9b7b1dcc6dbc6e31b5f230441383c29b5708f42d44da98ee60f0a6ccc5b70b8e1aea651c3b5076e328c1d78baa9b0f0ed41db8c4507422e52359c347063502766ea82b70b5202742ef85dd1bf502762d48df91c361acc6cc809d1b6e3614704409d9c3637e43598d991b5600fc186950d1b5e361c2d4822d013936666d48d98813b095c04e4dad84ae38126d4d50d0b5236a426c84e31c86361412b8dfe9b53543c01f85a90772095c14382b51c0e0a043358ddb0c0a367e1f092df0c4d3666711950f1b791acea9b86b29b2f0464aac46b39c3637e42d482590d6636ac0888d968d6716a401f950d045a1acc6c38daf1b5a36146db830d013b02744474d85876a0edc6cc46b38b52)))) (q (q (ReplayFast.packedGroup 6 0x2b4b714423a88e108ab7cc773077d5a8e1e896a2a24f449c1779066adef40f488682f723655bd6094815697630e8c5d856f389f610c2b78c5f108295bbe1fe8514addb1a3c16f56a387a65a8cb75c0ed091d57d63b995f4add30d5459b55f78ee657dab73d24f1de2107490f4cb78d9a1b3c65b56e597422e8c2a78ba8adc7185413f56e18aa2156c67d56df844a168a885c2f122155b768a48f9305f2440ab41c6b7218d59d6b419674adb70e7c1d583ad17795b663b987771a2d5ade64e83af1749311e3668c46abab0eb4aea548984220eaca4496b6adaf2e241d78c0ead47170cb5156d580c21042b69cb07028a2c9ab68c02102ad5b1e1ad96c6ad9f0db4b5556afad5e1ed2aedc57d2bb624cab66c3d529a22912b65c35b18054c3e2ae930f29795b264358824aa87550c37356c78ece083409f86a72d5150ae106942aa7831bb49e04b43893a2d0ab62c42b08c95b0e1a3833ead830b44aec5391827e4e42407c32b101e202444687bd1172164c0c184e10dc55afe3ad81772d7a37c41e89345046608dc1a256bd8cc219943ad83d52d024d141198344ad77212c41244f589b213d2b5cc01d08215ade10883ab077d5ad6260869aad67087424f8596acbf1564b2f561f86c2587ab58c211075e4cb4622968ead5f06443c756ad8b82171c334560b841a582c1df56ab827e085c1d7855f265a582e41088250f721f1cb0556a982ca1b3cb2b56a786820cfc0b9930aad2b1dac09e855d2d295a960b2967aad47172433456a184324b1ab4fc13f2cad5a760cd969b85920e62b4cc233046e0cfab4bd3850dc95a5610693b91112221c3dc87c32c17582c0c14897918e1c5a438c871112d5a4e2af8815a98e0ea40c78814ab3f198cacf569185a20e62b47c7670d4e1b8ab43c1772d0e37c2b46c57327b95a2e3b0875f256e055aabec35f2af9057e0af95a4aafb085cabe568982861ab4b2b56878d320d12abec13d075655f2b42c04702ad5a0e1ea83d10a095a0611b83d50d321742b3fc2cd068159f61aa80c0acf7086409f93b3270559e620a8065068959de82b841b20a159d694f850a8dd31a3436046e58dd21cdc372567387461bbcb38c6a70e2d59be2b58546acdb019c218563b8a1658ec282566b9a36340c3568c68acd315240fd850c86af05941ab5667828604fc5c456658d4e1aa45905661acc230dcb31c6af099d598635486a71811303660694d6ac9b22ec45086a92c99597e1d695dcacbb033c237565b896a492ab2cc19d0ada151a2b7c56f2825595eaa186e2acab1dc42cb565385924b5ab28c177068905b60b684f6ac9f5944b278ba4aca304f409f8c7cac9f050c5f0530fa61e4ee2b26c7150e7a1b8ab25c05d091d592620c9050ac8f1dac2ac93b8ac8b0b241905643896a13dab20c36d06a632fab1fc55d075e5772b1ec50f193558ee0b884ccac730594a1d563785924d6cb1ac1fb068958ce0b2832aac63151c2a081a126b158be1f7962d8d9a13e2b15c7750b2d31fe1068c7f030558a62b38546a6834d0477856278d9e0d6c373543d8eea50f2b12c3fd0cd11f063e08182ac4704bc10456218e221c348c2561f87565772b0ec1a7033e1332b0dc18702be1b8ab0cc1770685585e45d86e0ac2b2a9424d8c70aa1354243ec561383ea142ab08c2112c1f0ebc996560d90e2207a97dc1910f924bea0e1c13d02fd07060e081df038537e63aa874d1bf106263dc816502fd06160c481e10309582e0f381bc89d312cc2745609861a138c6dd560798e22a9424f8c94a8671dcca195605ac0a581c530834f14c5581e1ad83671529581655784cf069a29d2b01d603099e312c1ad8b28ac07580c1b3834f166d580e65f834d170558060318252a867085ca1955ff80b21432afec1a7073957ee033930aabf331141df55f7842e57d61df95f3988a1b9aaf8c6cf258d06560ca8788abdf01942818412abdb3ee48ea8fecabd7004400c808cabd31b3c0b2931eabcf016c02c8344abcb1dc410c85969d07408c741841b2049511ea2385969d0b00bc74255e387de13e2af0c12705bd577e3f588b0abbb4e7c97f927a861f0adc18755db8de64dcaaa8d5510b2d030636786e6817b030400080bca7274e4c96855d983360e62aebc8bb1149575635483612291574e1548668aba308840e955cf80ba1042ac9c11b058d55ee08d9592a6c30f34abd47e38d0e1f8a729d3611ca516b617885aca66f0c1499b5479843251e216bc5cb05ad236e2eb88daab871b54ae145918a9a1642ae6c0992af138ce01b8e32a58f1d9c9634e098baa3822712c02d1c49212624f8848a50b018c94254bd842652f2499c21312654a8610e92a0ab2f1544acb55cb80720f82ae4c5d7257552662a89498a8bf086ca2f53cd8aaa4f3246bc55511ad164e2be8592a9b3177cae44ded807e37b2a65c6d529b1531e1d494caa93b1beca6354918ada5272a0cc21128314ed61119490a53715ac9da48b1845e22c293dc77924f5161e2c3929aab9300fc1ee55c7ab8e27841d0896eab8f0e8c1d7894c98a7177c26f8c52a59f136c96755c58132181413755c38b9a172c94f802b080a142aae0c54d273d1d5e1108756ab7f1124078848eab7b010c2f28427255d56ee02e842926ad326e36e8c9aab731a3c18986c086571b3c1954acd84e65032565cacb1a122af424f8cee9573) (ReplayFast.packedGroup 6 0x5f1caffd6a322f537d66fa94370a3537e602e95fe9beb1d7c6fa82ad2f8e37e4b51d07304ae432a6fccdf90eaa1d343228df50e5e114c23080c90e120b94bb3917ca4930da41b58b669bf31d543a686450e561adc6fc8df524920acc14482ad046a1854b51842d2f6b17c42e84df58ebe020c08a8ea9021e10ac32280c9010a1d543a6875b05660ab439596a30d6e50dca21972f0a2a5f44b0c8df506315da696f83d881930acc064575b8026006c04640c98eaa1d34322872b06265d6c3af875b2bd60de4af3808d1d520324b1b82ad2dc60a22badc6452ed2199cb51875f2eb60444bd9c23505115da63af80830c8a5d7438482e50eaa1d343ad97b51d521cacbd9837902ee5bc4216846108a649ccbb3d7691eb641ccbb3923aafbb09843f28820af6b1d7c04186450eaa1d343ad872b1d5250dcbda57db945628e425a8a18afb302b41c7812f03515f5e00a801d01191e6e3cd87feafab0ff464d57d3a7ba146abe8c0432d155f3e20c919eaf9b178c1f557cb830e5f269e883baaf8f016cbc257c5815e588e29f81a89beb1d54b418df52c45306e60d83a117215e0e9ca978324da13647f657c383460e6abc1c4d709c63f729cacfb9272a481a7b7cf6f2f063dda7b7c4d709c63dba924c1110ebd486690c92488ebf0acc3af57c186d62dfa3afd4370ebd5efe112931aaf775de4734979f03623dd412c8f7cae833bdc83c825921991d7e06887550e9a5eec3228df90e561adc28d97412e6a0ab4b51875f2f7b230c8bd57418eaa1d34322872b0d6e37e40688289046a1854156875b2e6a5a8cba097b2af7719143aa874d0e565eec068875b2e6a0ab421985f12bf65eccbc557bb8c8a37e43aa874d0e561adc0689735055a5a8cbdd875f2f164ae62f9824e8ebf1d843af874d0eb65a641a1959f0be64ae414457bb8eaa1d3439586b71bf21d6cbda828904661854acf95d2af575eacba450aba1563b0c12c903e9d6b426c75a825920415ed618997b4af435e84ba457b985924e32bdbcdf10a295ed61bc96510a295ece1899770aba717ccae950d98c06181486c57b1a64a3134ae257afa1a241f412c8efcaf5b13ec09a57ab915a5cf2bd4d7a127e15e9e03f8186af4b2d0c5a557a388364892bd0c8ad2e8d54d605095349ddf13742688eeeaf3f3c7412c8f28af3b0de4bc5400d80aa0032bcdcf7904b25dd2a43cddf0bbe00fca435799848a0de2bc7d78f06f15e5e2ed907eaf2b3e547cf84d71f3150d66ef943529b15e4e191974306355e46191978f865e0c823c9c03101021e4c96a578d88c21cbabc5c25b1d223ae412b8e9884b75e2c12d825d20015e2e818825921415e262eb907caf0f17642ef9204af0b17cc9854ea98be60a8c9854e7f9cfe138c26c91769cff455c26d914c9cef046c08e8ea89ce35e147388e7709ae39fabc2d78509c6136477757859da2136c765578389b241babc0c6850d695dfe2868514aefb0d0c461577b8d061ad2bbccec7208609648575777907e10fabbad07f272a3dd2bb9c4b5027e3f32bb8c34506f15d660ab83209ff70e84bac45958eea165274bcffb1d2e3a227fdc25b04ba3feabb7d76d1dc93a5e12b8e96a11b3ee420f8e7aa01f403c12c908caedb419412c90c4ae7f3a84b9f90f8aed73b1c8cc841f235d2cce1aa8b32aed31764839530d890a4c32b41c2372d055d9e30193fc9f0300f42718f80ae271a64b895765807639c2bb1c3a113ad5d8635c85e6aebf135c6dd575b8eaa1d343958df92eb55d763aa874d0e5d5d6e35b959ea7c71ddc9f193f2aeb3063c6d5575786b65aa2baac6f30a595d4e10b836d2e9131163b98c4507855d4610f974f842e24da674d70119d15d367ed84d71f6d5d2e0c885512b315d263bb83c2ae030db4b8057478eee19d2652cca9115732ac24e8ca48ce722ac3395745997a0d4c5be5469a8d24edaba1c12702ad5d062f985d0ae7f107c87855d7abae19c2b9ec7770ce15cee222848eae731ddc33888ad27e15cdeb7a869aae33005401382372e315cd60fa8203022d13ce36684f2885f0f441e7842eae67087c10b8211160d5cc6b9883a3075e2edab98cce507422feab97c0d108d15bfe37681910aae14aab11d62305c533d667a8d7d1a7612646894ce9adfe24fa5ddcce907460ebc5dd4ce998020e8467456258be25892a23c7610ebe185413f944701520822b96c6a70ab2325ab95c6a9188a5282b94ca9b092e2a62622cc450dc95c9e9648df0a8871d543a6857729891b2636486cb288519e62af8678a59b1d9c9665725808604940ab5723a1761742b90c6b706415c7e202850c901b1fdc4064a7b87460ebc53d571d988a529ab8dc3071fad515e3229456a2073e4c88182f520415c660ab8318ae2f087c2cb57158c821742b41d62300551f163aa96830c7637e49c441038f8a040ab89c13309995c46b88835f06c229d2b88c4cf06da2982b09d6130c59515e3aa874d28ad54c60208088955f2abc1b69530955f29d41a98aaeaaa308743b884a52aa15c3eb8783ad075e29e2b87ca8d07562aa2b86c1f30b494ae630a92b8ae17102c03457098eaa1d343955707892e2b4ab82c2cd0d355c0e0a881d2acd31d543ad9668ae030d5449256ff86a627025a1d6ff16862d22b7fc4a309322d5a606c55d18195bf61648db8ac471d843af812b2c455bee13c80b2a88f)) (q (ReplayFast.packedGroup 6 0x395c0f281ef0e7661840988d4d099a138c0c087bd117e35cc35692bf2c4e32341a3967f19716186706986130ce13fc057845103fa07ecc3658679c1a160c2bf857d03ea07dc2cd8d3330ce61b6c35849310fe146a95fc74503ca07bc39d92beb0d71d6c242850cb0cf38342c1857f0afa166c69981f709f6124c72b84590eaa1d342bf857d0b3635346b986a70e5635d227fce0d30c2395c2c1857f0af615f4c3384ff30d611446998d1f002202ac2b984e32dea3624104586bb0ce13ecc3582070ec2124ac35ce0d30ce5c4c27f854b1cae15fc2bd81e503de15f4104858b091203d4c358d4d09c62dd46b986a71aea15dc9ad8bef19ba61b40c1986f868e0d6c96b8cb8b0db1edc3e1939ab0d713ec2bf857b0a1e16642b8982f099a004c04498690832107c6ce586999f6343c3538d0cb0cf614c7068e5717ba135c71e4cb38a06121c1044bdd826e152c3a2857f03d607940f7873b0afa353428785730ae233ec5b080911aa22f746a9841f03021edc3de87c3117e06f4b1386e7075232cc1a396531999614e72b8e3d1b8e135c25c885910624b42706ce571c1a614ac32c41f1b4d383629885830afa11642b2856b088a348469e84d71c821c3470658539cae160c2be845308b215942b584451c42614c69e5863802a009c0ab56d180225b42c30c44b1cae160c2bf857d088e34cc2b88d1f1a6f34d43538d36b0b70a6ca485851855a5242b6ac57f0b023512a8fc3af289953be214951ea55300dc44144438b0615fc0508609088521fe2c1857f0b0215f46b083fd1a65158e3be94be87d3395cc2d85e30ac639547238dd70b72174c2c1858107d24aa422b84531b6a393c01b85610e1638f4b6a87d50fba1f643c2879f10fe2274c28862b0c5213842d784a71b8e02eca77800907f6389ab6ace2f2746371c17294eca55338b430198610875109e02e84269103006c0ab487b890e5b522b1d85b1cae4aa46eb8db5006e178c72a85d30b0615fc2c0857d07c60fa4c3181ab30ca393c385856310f622043c287a1017e389405e80091b4e03ec1fa94651c4d61962bf857d0ada15cc68458639b6a00dc72a986308a638b472193a31c5e0b940488dc6b0c736d472a85830afe393c23585611c7a618c5df84451789618e0d996f51b8d4aa6c2d85e31caa174c72b846108ae393c716870b25514aee44d92bab0c320dc44d93231c29617e1888090b0bb004404352a98876180c954585b8c86179ac26c5830afe613221ec5830afe14c471688b7105620dc21d843d1caa026c0508de99b6a0a146f458518afe15f4c2853c587ea389a43ec4d707be4f1425cc57f0b021a0c25c45618afe160434184d30ac221f425c5859aeb6055a2b0c57f0afa1c2c2698560b0af01746ec5855814e00aac29c70d1c1561463858560b09f028c05392b28877160c2bf86030875109e213808cb09b026c21e584b825200aab91c3cf07c65c8ac24c36d2cad611e3bf859eb08b1dfc97e58438d0e0b12c20c5772fc960fe2688dbab07b180c22058398952128463754298c5e50a2a96c21500f254b2940c067307109569408254acef59dc748583b963a01e454c58398bf21042c1bce911dba39ac75085dd006e22c498e92d4b06b01fc03e8a60b0671b64285566bacd6598c62f86a91a0160c603c8afe935360c45108a5b0d5a26a2c18d663143a1aa44ce56638d4e598ac17c6950d221d8ac16c6d50ec61a54286504b89a6412a835c4d720d560ae34586890ec55c7610d87732e3a0f0ac14c6ed0aa61c4aa08c21b09365042ba5c15102a64e829e3c0e7278d380e1d7974a9c03380c7008208b04f1de410f98258786208445d9820a8d31ddc10f84a328d14f461b493d0ae2b18ccb8a58238c92128433a54a9843652a2c10c6cd0dcd4ba61fe92e90406124ac0fce232586384ac0ec21b00f252a6a668108a7a301e4a5493d1276d606e0b386cd0ee60f0c41087b910d222ecad294bb09b61b8ab16c1672c594f3e10a93ceb0334f44ba447378e6e0f0a2cbc7750b2d36be3b883611b5e5652c0bc3fd28fd60563b784a90b2e222444588bb114e1b8433bc7430ced165e10e84a90b2d604e1b693b6b023009c9ac580f875e36aac06c15301aa076ac05c60f08a160262fa8762afe73144bf9580788d6119cc02c5e3255d49b626884dd24d9600e11982aaac2b5854c008a9909322a6ac00c4a709423172b0ad61518c95ffe10d97a8a8b7516c1a257fd8ae656d2bfdc4df1fcd5fe632597f0afef086c1e057f5a9560f02bf9c39f19895fc63b78676a58b4b140a357ef84363112bf6d20109aa47d2bf5c68d098d5ae62e296b8a9cf33ac55d94e719fd5fa6045805700ba124abf3c36b188957ceaf983c2afcb191439857e383ee07f406695d12e06054ca6757e18c92126433b53e58ede128c9f257df843e51a20a7c7550e9219fa0a4c37b0681000e0a7800302915ed61e897b497ff0e8c5ff42a985525f1abe1cd711afe155c5fb578989c6521abb3cd15075e2f1ab60d16b22a610648ad52cf8bba4b3a704c0351c114a16095928490cf1534433427984f25f0aae9c6152ba55a1e2ef9788ac531be4b14567f8dae59fab19c35b2c65586636e9686abf71bfcb60456f8df215baa65c6dd2c3152462fc95fa9beb05c4a654ddb8e02524223fc58308fd1d7e1188dda81931d7c0648df5055a) (q (ReplayFast.packedGroup 6 0x215c421843b088661346f48e5487d30f4c1f4493787a61794957801507d121fe3a6874b25d121f60d0802a9063386420f8da2902b07f424385488f77141c28282030eb6124a3dbd483077d12e63be85710b3d10861ff86630925032e0658e4687d3111c2e840cb9cae160c2bf85810afa12e421087b70196358469983e909f612343a687551ae61a9c6ba86450e550fa625c84210b0615fc2be80cb1a6616046b087b707d2395c248887f1c7a135c26d93c489231234247875b087b080c28640cb8972395c41880cb087a21f4246848f0eaa07f42a4443d906212e421e848d097220c421e89a10ad6124221ec0cb082e1edc72b8425085238746d385db09ba10f4727449190621edc21083e91cae16042be84911ad61a9c6b4449187aa1304acf8a4b0d4e293a065c831084212e41f485810afa124406583d5102a24dc6b58a4f0f7524de3db83e91cae15acb9248158b0215f4959848d03fa13ec94d8d6a81971244418842109720fa42be881510b20f4406592b3198e07f452786f90a91032e41884b9084212445d3857d019615ac68a40cb89721d542a48e1f10621084248881510b2102c5d387b707d2395c2be8937094e15ac5788a4f019524de25c88310cb610842488ba70afa15ac6bf4815974e16042be856b1ad512462108513097236d45ee83e908421edc4188d470afa21641e88815198e00544f589d5255e24dc248856d12c5205625c88311b6a216428083d117ba1edc21083e903ca15f43aa8e1f102a27ac5e38cc12b3e1a6c5a482b7027e5a4a40ac3e908421edc4188e570972351c2a58db517ba21641e885010eaa387c40a8549081615f42538dc1019600544ea8963255e124449b40cb834206940f983d10056032c98d806b07d6368470e48158cb61d540f2857d148e338c5fb959f102a2df26e0c75503ca15f44858a871566567c53888158d3604fc40a4db587d212e421088310afa0f5428984fb09821234b75865b2b3e27ac48584a7148d351e5d389a109f6144a4d0c48d091e1d544d04ba78a82150c3aa8ba690631edc2108e570b0615f44188d3d0d4e34ea248c55f027e12426a2ce4327452f760d3942c892307ac0f281ef075206f42489414906310843db84b90afa160c2b78bd30afa160c5ab813f106234ea3dbc4210b0615f469084210b0215f46a38bdd0f6e108425c83e90afa28445098d59198e1be4acf84c11a6f15ac2a04bdd884220f62bf857d1a991ede210857f0afa353421085830afa34841f484b908421edc2be883d091a0f445088cc6907b196c3aa875b07d212e421087b7107a1d0439d857d142233f45098d552b3e129c2608ad92cd2150470f85490d3603b4205854b17be07cc0d281a7056e5a0c66794c701960ea4408931b118e0fac38c861f08d120f62c1857f0afa34845088d4d14260ff466396690f771304acf47b788421c062c0857d1a8d124620f8e0a8843108472b857f0b0212446b18e212da9124621084b91cae1244ace85830b023702248c77d1a8910861f48e570a1e1c04b9293f71cae0fa425c850f0e0236d42bf85650ae661a469b8491091a0fb427d92bf1cae15fc0f581e503de35ec5bc8bf315d204fc253807b1aee06043db87bb0f8620f433c84210e1a0f5c31e8bdca7ef395c1f4850f0e0236d42bf874d27765c942cd856530d234dc32d92bf1aee2de45f984a7027e2ba46e380ed2d165f440238116a57f395c2bf86a71c1a2dea69bc5830afe34da6dac5712e4935162b3970d2c51205615b8814998f123495984fb081207f437e854890b359a424647018a1e15fc42c87010aca33ea380c8590afe15946a88e0d16c11bf637e87010ba121662c18e2710b2567469248598a1e216425c8e2727ee1d142c181e52b3a2d44663836d257e57d403d83a3158e50dc69348599a021d140f2873b1b6a2d1227fc5dd09a61c3c184977a8973160c2c08d45088a12e469784ff1c9e351422285810972160c72b8d1d0b02160c2708b5310630db4aa144b98972351422284ff07d2395c2c1857d1a76160c28797251a4912e66a2844509fe0fa472b85831c9e20c4287972516a233ac25c88589063393c2c1857d1a421a9c26e88311a79550e3a281e503de1cecaa14e278e8a15fc0f2873b1aa22d846dac36d2be5351627f8d4530c2143c1f48e570afe393cb928d5109722d8467d88599c7a0db427d92bf083a389a418ce1d08aa1cc22b0ce270832387225cce570ac212e472a885908aa11744188e1d1b6a176cae558618afe15f4c308d4c9c1b01fc70658618afe15f46b984ff1cae1a9cbf28d74b0a703b424957259c9e137427093c59c3a371c720c04b255d35162c0857f1cae358c6a2857f0afa16046b08e218e8a07bc39d86a71aca15d45b58be7027e0db40af86e689ff395c2bf85810afa13fc7108d610ae235146b286a71ac538862c185810afa15942228d2a9c1b0dbc95f4dc19a3a34bc3538d3090fb105c21284291b4e387471e80330bb621f25eece2109ae390227fc4ff08a6387227fce0d1cae15fc9e2850f0ae261a420c8e270afe395c70693c50a1e619c27f857130d2107c2b984fb1b422f74c294da189c6135c6e097251b414f16706986709fe116c72b85db0b0615fc2c0857d16ea6184035841f116e3944684882b15ce21fc3c2806d278961862bf857d1c1a2dd4c3384ff03f6) (ReplayFast.packedGroup 6 0x358421e83fd1a1210ec28481fb03ea080c0b88b752566112440a857f0af615f46a68e391b4654a49d58e1909b2371240ac57f0afa01ac03d883115ce115cb9a443b8afa1f242bf81410e961d34065868d0b02358421d843c8f9305043a4874d01961a34222865f891a2054959444f875e5de221ec43d092510ee1fe851a8283197c21d844f028215fc2be84451a991c0609e8c7a8cbf197c22781410afa20f442c8e4714221c04acf8445198d1c062be844f0282032c380883d0bc24bf46aa8445019617842f2854b0d3a1d040f581e50afa15b42b5846917be356405a87c90752333c140940c90b30f541e983d110b120f6227814110791c0622781410afe15f46a6865f088a2e9c4d084fb1c8d197e22781410e01113e0a0959d1c4d05060a0865f147e15d442e8141126e197c51f80cb0d3a113c3aa8b050b4a07cc5a38c910a8a1a349ac80272b3e17945954b478e8a15fc0f281ef0e7616045b6969f16d52c1632f8571147d113e51f865f126e05042bf8581160a113c2b38b46889f2c140a089370cbe28fc065857b0b3e16940f981f703f24acc249982b0a2e0f4c1ff842516562db437c844f0a8a60442e84b6d8afe16045a3c36d16d52cae065857f03de1cec2c085e12ec25674641957d16d52c163a289370e76032c34e86e31182209c0f283c2947f197c9dd865f0282217432f959d126e05042bf85811aca5b3c5b5485d8afe1604ace8be68cbf0504065857f0b0215f46b08a3f0cbe21745f48abd0d7617942f0844508c92af6345868d2b6d21762c0857d1ad615ec2af8d93157a196cc15885d0d752af62c0857d0afe35843a081eb03ca359c6b5869d088a4fe45d38cd90d1a0ea435d87c90bca556232fc1410b0215f451f8d6b126e032c34e87450e821cec2a5865f0c3e1c4cb0b88cc8cbf05042c0857d147e35ac2bf8d6101961a743a081eb03ca197c2f292fd1ace152c222856d08d22fa405a87c90752336451dc1a717ba132c51d47c98f924cfa32fc0cb147e05042c0857d1ad615fc6b0869d0e8207ac0f2873b0d761a34222856d17ba2fa466c83a90cbe2db251fc57f0afa16040a08d61019615ac2bf857d0b02358437c84452c621a345d34a3d834e28ee382839891a3234441383c0926f050449b8d6893d701241ff92ae926f05042bf85812b3a358a402c6f90ace1d8c0fc85a489170ebc32f423f8afe16046b14141819615fc2bd814103ee081c076823f09161e2c316850f0b4a343457484a71aee196cc158dd10cfd1e2e2bf857d1ae5122e2be857f028208fc24588051a120ff40768ae701961a743a2857f03ca07bc39d857d16ea24dc65c835b0f1524de34e8df12e264b5c1a3878a900b15fc2be823f028203b42458ae70196129c6b8865b100a21762f0867e900b081c2bd80cb0afe15f40768ae7094e35c432d982b0e9e1aea245c14103ee032c2d2848b100a179422985712a221242402c48b028207dc316850f047e03b4402885d126e10640478d9c926f023c6cd485d883e107470b480581961a743a2857f03ca07bc39d8b47157a0db43c5c0792c35122e0a081f70c5a1694287823f01ea03b410380cb0af6122c243850130561d8c6e8871f0d7617943c584692a621226c328e1c8887226c972423f8886111424683fd2b3a08fa221c75b0282080c245850d0986032c34683d50912268407a80f103fa374494d87bd0d7600ac2f280d708d105060a0844307fa5cea221ce470886146a3dec5bd0b9a1aea32fc55f165619e2221d59d028312fc72380cb0afe050422192b3091e197c32d83d109f60ff43de8857100a343451e8d772f6a129c2f0972f15d1215e2f292af002a1742402c8050f1715fc3c548059c3a38f420f84d909a2369c6e38e4f0086166c9dd968a8f7b196c32f80cb0afe15f45198d091ae25ed425385e50bc25cbc57344438282391c065869d0e8a15fc0f281ef0e7615f41e984430a1e0ff44f58a331ae62dd424997132b3e1794218806b30de586a221c141097e391c065857f0afa24dc22184fb0ac21ef468444438196050425f89370afe08fc22187bd9a1a1e2e5a3836d0afe3434065869d0e8a07940f7873b10ad12fe33184090925110e6a38e1d1c8e124c11f857b083e365471e8da709b213446e38e4f0086166c65992b70693071c0ab423f8a36391a0a0ce4701961a743a2857f0e7615f4346843b13d615f439d81ef03ca15fc3a280cb08861a3434786810af616043de8a3b147e2de4402982b07720edc1da85a92a7a36446c68d8b069230fc65d8ce1047e048425f814104ce1e2a402c57f0afa35cc065868d10091ef62be873b03de07942bf87450196110c346857b0f7a146c1a4982b100b1214c3581f50b4a114c2b043498d1a1a3c340857f0b020edc2d48d911b1a362409084bf1bd621746c78805069255b23dec57d0e7607bc0f2857f0e8a032c221868f0a361ef465380cb0e8a15fc9dd8b05028a2c9435b96b116f5351e2428560994f0d1c96b8b3586b22cd23dec13f06da032c34e87450afe07940f7873b0dc622fc3de8187279e01ac9dd8a8527ba116cbdf49eb8a1e0ff45ba8d7328fe4c646f88c3d1ae232e41ad86e311721fcc40492f888871a3c34e8d09168e34342218857acae04fc9dd8bc488870d1c1ad92d7194d10ee065868d0d1e1a042bf85811c5a37dc71e8121097e))))) (q (q (q (ReplayFast.packedGroup 6 0x38040d58129062e49fa1e3ce451ba602746f982ef05d200fc2ef875903fe4b54c1f8c530fba38dc6e1879f29c657342a3953d1bc50ba66e98e4d05d2383c1208e4b078e328e1418de2878f177c01f88830fba20cc1e38e450faa1fac04e8df30482392c1bf933b08b238a21e3c4dd2b950ba66e98db11c1e090472582851bc602746f9803f11060dfc3ea87eb26761174714409d876a0edc04e8e4d05d20b941868c9f1b850ba6a868e37013a5d7c726409daa1a38dc1eb809d0bbe0ed434e95571b86365c26c8e331c1d09061da83b7048239341748df32a1a555c3478dd31c6e370c16e84d91b950ba66e983c70fd61f542eb803f05d24b521e3cdd3078e378c2eb803f05d24b543ec889d194602d41eb80a5048239346028e0f06fe1c443f1933b1c8a38dc6f38e2885d3328c05a83d7014a09047268205040e07e40ff82e91bd63802651c3c71bc636c46e98e0f192f53e417787eb0faa4e8a1e3c3c7007e374a1e3ce0f07720ed4a9d8e29048239342eb83c7050236c46e98c1f8136180c17793a327fa1f543ee88370f3e110405f851d0752538c3f18e36878f383c1dc83b52a7638a41eb8dc305e20f1c05a80a4878f175c6d8809b036202fc3cf87dd25aa374a120ce0f1ba600fc6a284d71c6e54346f98d470d0a1a742eb861f078e16a41168759076a1d441dc870d25ce1cac3ea87d90ffa2274ae48e292a7a378c302837f192e16cc1208c1e864f0c9c6514d4785e6383a6a2cdd3076a0edc6dd82e5061a0bdc6e18c9f1be5041e412884b09421924070943901c2128441288230f52229c0839823016a187c23545898b1251ba69dc4a12f510e2613283889a530a849854d1da82e0e6437f86c283c759045c1410b8086612a082c10503c6042a33bc76f1042208c45d88a70cee1b9a686c1650f9533be83884e120ed33860fd839899b34ee4275885f90be221a66bc76d0322155c6d54cc78dae0d0c1a282cd06f532ee37f9690901b192c11e880d052932e62da93ae8ce712a4339932a99671a74396480d901a0ca2653c36b276d325e342837f058530fe32587750b2e12a4a5a4a3f8bb228fa5f9ce7f2f290d8e1b18be986de133a5d5d7131be12e9e188837a96f712d4a5d4b6d830a2dae10b93ee96ab0484c214b538eb65f1c1a14b4788ce602c2374b358bbe454a595c039265102e601b92d529ee02e2582c369170528fe01b8d4493470da45c34937846a600a43ed2cb252d217664d949129952166165833c82bf1dcc0b3815f304120f6a4081d2902b16a41da83b71755201601a81b1017d1ebe10b821b14e11d160b393d08e835c54395422f845e02643c1414b8f5e052a006c22d00191cee00c985c8ccb1b1445b457baeee53622b7c76d06c24cb4410964d103d122e2ae8213192d12262cb92ff2e910e962a695c1260e23220f7c553119107962aa89a282b35abc0c14141877219943b140cb8b06032c0a0857f1c8e0e942c08d290a1e33bc69a8e0d16a9032e72383a50282032c34e87450b0607940f7873b0b0215940ac850f1a3a34bc5a9836d2d3e595c5e88137044606740eb4159874a159406581590aea2af435d85e50bc207ae06c846e82b30504065869d0e8a1d042c181eb03ca07bc39d8159091634945eb848916b5122e1d285650282032c34e858303ca122c580836d1889122e0a080cb0e8a160c2458b511a4e0db41d795f689171a743a287410b0607ac0f281ef0e7612245ae83af0abe3842244c48b0911159e2538bd482b30e9472385670af61df49ec81f302b213f4a2b88048acf145c72344899a4e12246a141598ace05621d2c57d0b0605041d28bd30ade032a3e4c1a510f9197e02098548adf15f42c1869d0e8a07940f7873b1a4234ec5ab8489827e61221d2c1410b0615fc2be8d330ada032c0a085830afe15f469983a509121d140f281ef0e7615ba2e9d2af0096076a2b7cb570ade1a7469d81db026e61222b7cabd08ae15bc35d4561847e19fa244c0d9019605042c1857f0afa34cc1d2846f091233240ed8705157a06741cc83150c8a1b0a244c57d0b06050430f84890c8a34f2244c0cb0d3a1d040f2873b0746234438a43a58282160c2bf857d1a66032c2f085e50ac211bc24484170ba6375c70e803f29b220d43ef80d917a60a0496a940d1c2a0e946644561819605042c1857f0afa34cc34e874103ca1cec2a5856d0ad62f4c69e83af2fe9122606585e50b6a05042c1857d19e21584ae7848882830504723443b97ee129c543423f8ef61aea0a0c43b047e05043a68749088a123432f84fb0a2910f628d851507fa10f23c5c5e50d7510eeace823f847e0dac40a823f847e15fc1b48b78847f08fc2bf878b16f210ec723458b844a168221dc1410afe1dfc6bb877d1af610ec06585990a1e343471386bb094e5aac2f285e115d259745f9443b82821d443a6874b01961a742bf85cb0b9a1a3c34687c908761dfc3be8e470b32167441e843d07fa102c2818e270d7e21646868d7b1aee2de4253836915d25aac2c58bf3301a520242cc43b01961a740a0868f0f921df441e857f102a0d1c96b836d166920f63a2857f03ca1cec2c08d651ac620f45b68dce907b15fc2c083af07462f9c9448cd690631c5ca2496f8902b032c34e874503ca1cec6db443b8f92032c34685cd0b9616e40a087510e9a1d2c2bf85810afa) (ReplayFast.packedGroup 6 0x4d0421745cf85920cfc19e875319c110be21785cf12573bc4865825920e510be778842f07a20f546f889e91c7a24ac4f782173036279a71ec25d20e538e61e791fa9c6f085c62249918c9619245028495132138ce1e783d307aa477c26b92309c63085c1b497489c5b0f3c1ea8e299ef647fc7f384d924c9389e3a9872a9c4327146f88a30804b34dc01283cf0aee033c5a34e1d87a20f4cb754e1b819e18f42344e19879e0f4c2b980d908cd385e1e883d31b69385620583c68f571dbc07084a10c921eaa49ac33704a524a649a8bdd125138461e883d502ca059c707c9bb1be2289a47bc8f71be2241a474d5e511d10cb6405832c9c1b52d42c74e0b9c1629343ba8a529c171dbc3b88a489c035ebcba087112ef137de55c976e9be7295c4f18a09148a296c4a189c50c921dbc0c9858301c21bcc10a95e89403127c2548a009bd7252c6f8895c9bd31dbca964de787a60f5471d4de38c9250f26ebc0791cc1374e6e9855f0aba284a6e9c95b0ab225926e8c3cf07a6373e31e84649b9746e48e284d1233115a62b48dc09a6f0f4c1ea86f91a6d37262b68dc0892b199c1e883d301ee12520ebc1fb03ea075a6e3d26709b23fa26e2d26123f2135c9384dc3879e0f5493091f909b23f826e0c19d192136de6d1895a9b6b196c24647a3a9161e8ca354db187a20f540b281671b391cce07b87329b4f0adc16496331365368e06c83cf07a6119a6d0d13f0a3e44ea6cec9b31be2282a44bc6ed279a1d9c353886f112d09061d782409b370904b6d94fe9b2f0e8cb9647278e4e0c241e347278e4e3ddc1798f648e4f0bc4185901e8a7b1d8c29e86b48e431c9c39087629b2b3e748a984d922e9364e164837a9b23068cb7d4d8fa3d2494c2718fce9b1b3f5c26c924a9b170e8ca6b4d898ad611426c3c0af08a1361624b8c9483130624410460b8c1618343b14d7b86060bec8e14d6b8c8618d42e84d69ac9e2c240a28b289acb2f846aa963f1ab9358e18b837a99df494c7e7922920c208ac87a4ce799de3dc25ffc5310af1205695a881497732ffc5dc83af19cd2ffe1d08bfe9ac31a342664d47815202ac30e4c17af0e5a1c828434d869a305a077c3b901de02bc1044d4580720f72672cf7505e24072651d59b0631327e01e83dc82e30f4420181710a1213142e84c5b86fe37241384c1f8b560f72607c49f16b12e8632d96f0972f15dc2374b8b843a59525c4c81b1151269e36e9650916714c4b89487d87fa614a40ac87d26dd1ec61cc953a8d6b60bc26644ff8d1a14c4266440b85ee0c241868f86878f0f1c17a830722290f1e7d582ef1f2106b60708583104220943dc87a903e205fe0bf81ad02010c9e2ad9300820b4f4c082428587424fca136c55725f5081e32d840b09250296b9392d6813b383c04e8e1b03f207fc1038dc32a2602940d881b51b62118472240a5814a09b46c385a9077208f45c4426d840e370c1838dd284835b6c5cb42079ba60ed405283b7193e37cc04e8e1b040e0904722845f08c2114c7258db11c52176401b8c1e8483027470d82070bca0ed405283b7193e37cc17787590ea207e40ff854b0b4609b436182410d1a1c4471b85451c96118c22a8db103b238a40db851f174109b63ac8751298909062a586c319023264346854d0a8a324a103c0a5013a386c02581f903fe081c71b812902ba090406c81d88483027470d82071c6e04a472685dd076a02941db8c9f1be61a1417787590ea20ee422f94f51c961cac6d8870d18b600dc4418c97134e313c60782bd0faa1f7c1368de2840f39341da80a5076e327c6f982ef013a386c2d482050eb21d443ae83b9096614241038e4508be392c395870d18b6320464583a1096a0c9c5d48c932a76387a103c54b0e1e1cb4627823d181d02962d48205040e07e40ff80a51be609046e18311050a374a120cdd3014a37cca868e370482391426a8e0f036a047417285a9040a081c0fc81ff007605343d888b309fe39346c2828584ae3802120c2e5013a386c2308db11ba6117c2298e4b048238a2052cdd3050a0294193c09d1c36117c2308288814b02941e38327006e36c2052ce4503f2383c1428de306fe0ed40ff83b91b86075c0da80a4864f383c1428de306fe027470d85a9040a1d64103875103f207fc35a8463062e1cbc70080d9064d1ad61e38031026e39140fc87510b46383c1428de306fe0adc3ac83b51c9a0c6c396870f068e33945a0877916d90f1e72281f90ea2168c70782851bc60dfc17285a9040a1d641da820703fe095c70083171c9a1cb434288830bba1c3c3ed8ce51132205c35a855b07650a161428037050236c2142c3b9076a54ec71482831c96180c14242e9813655e2142ce0f05ca1764a9392d51c8a1f743ec879f113a0a149918e4c850b176404e8e1b08c236c404d8805183e370a120ca3f1c61029640a8b8a813b0ba46e9809d1be600fc2ef82411c96383c05283c719460bbc96a87d50ffa1fac04c837f04e21f8c99d85b11c6e38a4163868d0a62046426640a59a8a374c04e8df31c1e090472582e90bc200fc2ef83d70b52081410381f903fe36c405282851bc60dfc3f182571c6e380434683170d8535166e9809d1be6383c17782e9007e177c1208e4b07ae16a4102820703f207fc3848729078e36c4052828525aa378c3ed837f102e1f8c12b83b31c6e)) (q (ReplayFast.packedGroup 6 0x26ec6f88a27096a07923e5c57f1c16390c0c08e0f0fa6228c3da8a130f9624e41ad8165285507960f287cb9b8625944fe83cf07a60094232890d0c3e608a0b6c4b502d91a8e1e783d107a60f54322849108ca289c2a588c88b23382c0c085910d4638743e5864913ea219c2a689af11d30d5463947cb9c1606041e883d50f9623a4478c6cd0d9e3672474d5db12b620262bb8da28f97382c2c886a30f9612742a68e0c8f9738740c089f510ce26bc36795db004a255a351c6f30afe06041e883d307aa2414433890711ee1b3c35187d3110a23a424e849112011a8e324864b12021254478459183261bcc2bf8181043a12a42cb88850d461b342c887ca8d47165c442857f03020f441ea86a3141637c44d986cf0f971f4c324864b13d227d2351c597110a15fc2a686a30f961b3c3e986490c9627dc24a89828f972454a6d46a38b2e2244442821d07a20f5435189150fa61b1c28681610f96037c0708808922b19243258809935e12544bb46a3843a0d54244467586aa4eda0c0c80912da06047058a53132224fc44588a70cea28744048a4d0302294c4c886a31482277c48a861f1459277e2a694da927f06045298809149a12a449f496d9012293450e86a3148215340c08e0b14a6165c2c7893f922a127470e8a048d471a8c6e4896c8d4720245268d3714b60f541e98bdd13be060470583cf0d4506064048a4d079e0f4c1ea818117ba34dc4ef8a5b0ed624fc2b6896d0d47084c1d4818f181a4c3c30f86a2927f202452681811a6e296c3b583d507a62f744ef83cf1b8225b410983a92b0230320c0c3cf07a6373c52081810aee24fa516c3cf07a65cba49fc93f12d927062398f4e927f20245268a1d0a9a4e7c0c88809149a084c50e854d110e1f0c80f8639079e0f4c0dd86a3816a11a20c0c809149a28745208e17140a172c2dd83d50d76296c2bc86a3122a060424f8a2d096a145492246a3879e0f4c70d4523879e0f548f384e3249506061e883d51be227043768809149a28742a68e17140a245424f94c1111222143dc886f0a4614ac0f381811c5a492c4048a4d1c2e281448a849f143a1a8c357851b079e0f5420b8fcd1f02479a0c0c809149a245410e8137127e4de40c045239c2e28144048a4d2982221c4508891093e087407086ed0ed628742a6857d079e0f4c60f81d108d2187c38984d723b624fc2918d0c983f385c5028a1d079e0f441e98c1f09b613648ec4c1f943a0f3c4f7cfd709ae3ec2404c5cb0b7620246e885710aca1aec52089ef183e28b24f7c80927d225b470b8a05143a00a41e7801707a624fc0ab813f1c5a366c28789ef1e9e3eb47d884731f5d3eb626b84191fad3d3e1e783d11f82135c7d64c1f90124fa44b68a1d1c2e281425a8c1f203e366e1e883d307aa3f147e684731f79307e40493e9183d211e2718f4f03a23f12404c8091b3608442b88a5b075e211c2b28a410dda152c1e783d32e5e187ca2648479012366c2b28a410ae2296c376854b079e0f4c48a820f108e11a430f951ea03f04fc49f48479012366c2b28a41032215c452d901f0a9602d4c074809879e0f4c232828708cd1e3e1ac95508657243471e857f10121e3c95f832b03260adca0b89d688fb2214423888910d258bc1f781ed08f94ba63b88932a57f259448681911c7a1e3a918c20d042a23b27b8c3d107aa1b347b8521f875a0d8493d51c18b9616ec2e485c307a20f5436686cf126237c449250cb85920c62707c3d107aa1b343678e0ea03f1da43b38a52944716042bf8a229fcf0f3c1e98e449fcb0db4b084e3d81c2037c71e492987a60f544944fd987524e624d7c3d107aa26bc6f889f691ef0f441ea88f69f8f0f441ea816702ca38827c8c77107a20f5437195951ee31b3c710497787a20f544bb8df1130539fe0f9839a9bd70f441ea86cd0d9e37aa3e8c6550fa1395e06c81da9cab0f441ea954d2d52288c6f889b69a77192469d4e4f875e335a726d76312c90b1e34382c69c9709941444e438c92192c71ec9fd092a262a71cc0e11209379e1d7936d290652826e1c57712c9366e2b9896c93d312544c041bd842206440de499d8dda1db438b420184021d8a21fc3cf07aa10fc6e184d509be47c23f6c31702b510fe1e783d307aa3ed47e38fd91fc2147c268843e858f04841bf82c70fda4cea41fc41908e6351441f8e128d87066c1ca44438fd6110a0e0d24f0832487a0aec2fb1bbd040e0e0820f0205007e0ae8417085e007c00b808c887f0f4c1ea8a0f1bce32446e08541144207cc3a485a31ba509061208d9a82bb10fc71c83cf02ba4654a6c8835105e1f7c44e899d07a6468c1e791950b9616ec36187092b9219148e0499d8052005c8e18e2f02b63e920aec43f1c7238f44f4899d06120bbc1838e4329b220bc44e8e4b060e0c242e580290b76005c0ae86c31fcd392e014801707a61c240ae8fe71f8e1ca4ae48fe4933b172c01485bb002e26740ae86c11c59391e322846493d30f3c1e989e91c8b03442334e43879e005c88c92a51f6938f621f8e390b9600a42dd80171b4638f42bb899d0d86056c7164e3d86120c1c2e580290b76005c2bb86c302b63f9a71cce3905ca50d421f4c1f8052005c0ab443f87a241541e9905b20c211cc71c89e901f6034478d8039013602ec3cb87a1106e20d460f843e93d34da4217c3cf07a2) (q (ReplayFast.packedGroup 6 0x25dc4c186a712e25b342aa91f323a612d423988e91461260e1e783d5240647dc28f89610abe5b324bbc5cb0b761aec0f28181079e278c4e986a70aa6480a4b4c5cb0b761aec0f28181079e0f441e983d517ba26844f189c90d4e4762423c5cb0b761aec0c08029079e005c1ea884723ee1a9c4b88157128604fc7d948478b9616ec35d81e5079e0f441e983d5108e47644b4857917ba27244eb896d9c3a385c47dc8fb0952276a4b4c3cf0b9616ec35d884707a60f448ec81e5030200a400b8565127e25b425a896102ae25a4494496d879e172c01485bb0b92170c00b895d02ae24c44b4c13f1f7524fe1e883d307aa13b424889af1412255cb63892c908f0cb42e585bb0d7607940c08029002e0f441e983d50d4e136c4f18bdd148a12d451884911412055c4e0432d8b9616ec35d81e5030200a41e7801707a60f5419691dd23ca1a9c26984db13c624fc7d78bdd148a12d4518815708ef0f441ea8df1138a15cc5288943119208647e3835b27650cb62e585bb0d760f4c1ea8969065a48dc268893f0ada172c2dd86bb07aa0f4c196923709a224fc4b485730b9616ec35d83d3065a25a41ea923709a224fc26c8fcb03a20f44907923d079e11a430f80cb03020f441e983d50a2a37c424888470ece25b47078a3508ee27f24b6c1810ece25b449289b7043260a49df859292db06043b380cb03ca1b3c47b892d125211de23b93c1305123de36788f6908f29444a189c50ee20864bab432d92d2172c2dd86bb03020f441e983d50d4e1aac26e8e3309ae24fc9058573108e10645288d451286145441584ed1be223243c289c511124bd419649698052005c1e983d512d2135c27181571f8925a62e585bb0d7600a400b83d307aa48dc26c81571f95211e1e983d509ae211a49fc3cf07a60f548f0923309ae490249ec7710b1d24561e783d307aa476c26b922692230f4c91749018df6431a438c6cf06ab0d54371486787a20f544e78df113591d1e8cb84d7236d15a60ab937a83cb079470c81810ad21d9c3a3895b1bd60e8c48e836d042e57e4b4741e583ca1d1c0c0856912ca21c44ad41e58ad2219c6e08901142628d42a981e49203219c3a38db7030221c42b448f786b65a82433c54b030215a430388f71426219c4d948f78a9615b40c0856910e20792473c0d908d121c6377821f1b2d219e1d183552bb907962b481810d4e181c37785cb0b76079435d83d11c1e28d44dd857f032621c4a0488e71492385c4fe886708f211d490b48678ece1bbc3e9886691cf383c3b38e43112622ecb47835b127121c63b3886f10cf231cb3947d1892a387470b8981120a28642cb864b26e5181e1e883d51be2007e28a801e8ad31d1c0f2818107a20f5451089710ad237c45188e1914a2219c6e48a448ad306040f28a210e8e25c43e889c50c0e29442b48a4510e20df42b993e91fce37cc48c48718afe3dc41e883d307aa125470b899514ae21c43b7889510d605b42488a308c0f07944e2874712e21f440c08f7114420f441e9857d0ee223dc52281930a9a2324442886f0fa6508c29586470c0e12345044607896e181c2a688c9111222ec47383c5079e0f44324865108f2295c1aa8f910c7a1aac26b92ed23ad23de0f287471b9225c2464c5930432250a3e8c3d307aa1bac3798e1f14891d1e0c081e50fa21d1c52882130ee2288447b93b91122209c1d0836b24f521c632a864b0f7f282470b8a568e8f06040f287d10f7e1dcc3a347bf87a60f5437586f3148a15942a04747830207943e88a2111ee3dc41e883d307aa1d1c50484951c2e56744ca8a570922288c522864b10e228c23a3c18103ca1f4451088f71ee21efc52b8dd10aca29143a382af13291d1e2c1818f07a20f5432a80e70e8e225440d88c9146237c44e28943041a34323dfc583030207943e88a2111ee3dc41e883d50c921d1c44a87bf1036240448c8fe70aca29144648a311be227144a1835b1f8e50aa480c583030207943e88f710c92063c10780e1263e3f1c4a148f787a60f542a585550ab6291447b8a508fa306ac1e983d50fa2152c6e985570abe283c47bcc910a8223c60f988dd8e9216923e8c8f1125e23c435181810ece1bbc0c7820d1b6223dc4c087d113ea237470e80df120923761e883d307aa2374509959d092212345118647263d1f462c187d091ef36c41068181092a27d47f28583104a07c41568e3891e30ea40c081ab0b9616ec0f286bb00520f3c00b83d50d4e055c8cd48e9892228220f2cd3703c921c643888c88f97085cba446a383020f441ea88f083cb07942c8c3cf07a615c472341e583ca16441598a3503021dc44848e1713f25acc31cc891104e329a2c8c1e50302164431c819306fa0f3c1e9846508d2152c6e18577016a1dcc7268daa8b2318e40c083cf07a61644351895b25d2154444387c308d202d4a3046a38c720f3c1e986a28b2318e41e783d30b221a8e2bb84648b2315340c0886707a20f54859895d1be223a44a541e583020f441ea8e0b03ca28645248a3910ce15345158df1137e16442c7888911761b3c1aa95dd0dc60e8434e984112d116461e883d307aa12445008911004a24f49ce896883cb382c0f28a350b2227e424a8e1d130e30fc4844591893a1924a5a971683cb382c0c083d107aa15fc37985911c1e284c72187d3112a228c40d86a30f96) (ReplayFast.packedGroup 6 0xd644e28df12cb628c20b4c1810ee216341ec858302060cb40f283cf07a20f4c1ea86a70d5a1aac35089a913c63dc45ee8a450a9a24f4444888d10d2245421c8169138a05b451883c509ae14848e6847911290f161ea83d303ca278c5ee8103065a172c2dd86bb0302491c29184770af105a61ea83d313c62f7452283c507a237c41648a31096a484427b912107e605a43af41e7896a13dc0f393c287b30f64081832d0b9616ec35d81e503020f3c1e983d507c247bc925925309a2136492c89ef07de1d9c1f889c913fa2f7449e89f90af2221c0e888a108d2187cc1443f187a20f4c1ea84910a290fbe1e883d307aa278c5048bdd0922291425a8a3087c30f64081832d03ca06041e883d307aa1a9c355891513c628245288bdd092a387470b848d148a265448c8a570c8e1534950821d1bde55721ecc10303020f441e983d50562124449f82230ae62322158c103065a07940c08029002e0f4c1ea82b10d4e278c518894317ba386452281572ee625c2158c103065a172c2dd86bb00520f3c00b83d523de492c26c84d113de49642b9815682070cb40f2818107a60f5435189cd14422f743b38a0f0afe1bb408189f5092a385c4c08a190c9620e2081ca2107b2040c4f384750f0d040e19683d3245a0fc4196818114421d9c1ea83d303ca27345ee8a0f0dda0f642bf86a311c6172c2dd86bb078a0f4421c847d0d4a1a7c1f792110a3e484c2b9895b0c9a1924328865508f628642d9856913020ac4415890507c2572c1d78033020519361ea83d303ca27345ee8a0f0dda15fc0c087670d461f4c40e8fe5125d0fbe1ea83d303ca27345ee8a0f0afe1a8c0c083d108f20fbc3e98a0b117237c437389b306b624ba23ec3d1242e11e49b143f1865a0604510876707aa0f4c0f289cd17ba283c37683d90afe1a8c2e585bb0d760f3c1e8847d087247348f384790a3e224c8f5880b0ae6256c23a89e707e224bc8ec83cf07aa0cb48f38a2103ca273447181810d521a944d493611b4e445a23ec3cf07a6476a1ecc3d3065a0f3c3df91db0f7e0cb40c08a2107aa0f4c0f289cd17ba283c509854f127a221443794090dda149c08f857f0ece1a8c3e986510c9a238c1e287d10d4a1a7c2d987cf1056216c1ec847d09751f4619685cb0b761aec48847bf942606041968a2107aa0f4c0f289cd17ba283c2a7893d0afe1d9c44286ed0d461f4c328864d0b9616ec35d83d108f21efc90b821f03021d9c47183c50d4a1a7c2d9882b07b20f8401984228f7f0f3c1e891cc8ad31a9434f9392865b07940c083cf07a60f54065832d0d4627345108bdd0ece283c376856914261f444fa849f0f7e24142bc8e448f7f0f4c1e7849f093a241470d8a188f0f256c2b98db68ad30cb451083d107a638644ad847513ce15a44fa8e172dd6286425389048ad3032c23a89e707aa0f4c0f289cd17ba283c37681810ece1a8c24c849b1432241415889810caa1f4c40e941888eb06041e783d1125e36c41d7836d290a50ca196c5cb0b761aec0c0832d108e11d42b488e90f0e136447d8565118e11cc49f89070ede1d9c3df490783ca06041e883d3120e27e449496eb24620dbc72a49078b9616ec0c085c90b8612d4518895d2d9e24c2463c4d90052005c1e888c691f7211c3c384d911d215a423a832d0b9616ec35d81e50052005c1e883d307aa15e45ee89d712da272423988c782ae3f023c3c8e90ad211d419685cb0b761aec0f283d107a60f5490d84730f0e15e45ee89d71392385cb7588fa8f0f06043c3884707a223a42e585bb0d760f5490d832d08e611d42b4893f07aa00a400b81571fbe00f40c0876707a2486c20c84730a9607941e783d30aca242437689070a5621bc46398290c3e4ca4234882b106e54d414090fa9213258409f8928920f1d9c06583d107a606443768957123a37ac4ae848d2976191ca9c478787a223a42e585bb0d760f5490d832d08e611d40f2818107a6278c4b88bdd148a06443c348e988ea0604353897107aa0f4c0f289e317ba29140c8884709c6135c01480170f0e055c6cd478792e2032c1e883d3127e282451896eb091e246406d820f12863f1c3c3456988ea211c2e585bb0d7600a41e7801707aa23a448384d10ad1241e014801707aa49a426f81571fbd23a6014801707aa137426b84e302ae3f6a464c1e527c2272223acda3108e06042a5857308ea1a9c26b84e314a2250c7b883d107aa08647e3859311121ee4434818309ee0d6c71044758ae60cb42e585bb0d7606041e883d307aa11d4932921b08e614542768491125911d62b68573108e0cb42e585bb0d76060426c8475121212d448344758ae6152c1e783d107a611cc7e081d108d2187c23a8a35093a18f451c447588ea032c29088e91ee229443b89373119123a606587673052233c463888d0fa64e7c7074847908e23a42b688e9108e0cb40c083cf07a20f544b486a7148a15cc5288977239e11cc5048e1d1c2e24642548a5692ef1a9c2a584db096a11dc51849698b9616ec35d83cf07aa47dc42388e907a60f448ec8909096a06042b98907920e385c49649078302241c496ca09135e27f447b892c920f0f441e983d51c3a12444838969144d24261e883d307aa27e42b98e1d1c2e124451a890912d312a4bed48e99b46211e19685cb0b761aec0c083cf07a20f4c1ea884712d2)))) (q (q (ReplayFast.packedGroup 6 0xe36ae38495055e259c52a838d13b11a962b284508d3f1484b5c82af0b7a08cc00a92af0b963b4c4f288fd13da1284bb74651af3e39aa2f6c237046608d43a5874d068a080c15545cb803a005404345c9843634ea291c3693039148607b8667126d12562e489450a42264c1d78495003a08cc00a82b30b75148624a852313121dfc2e48945046e08cc11a85210c7625e414483a1031e02d42b885a528ea247c0fa85cb06d231fc1a2816512e9148e2e48945092a08d43bc8523132614843bd863b12f20a2405a8ffb0a96154439786f91309148e3bc85c9128a084411b8235075e1574291897907a20e5c4c286eb19ae513405a861f2f65148e2e489450422148c05a8ffa888701e40c2438d8dde063c3b6821128323feca26881d103e2044450838d2532110cae245c9892a164606c863d2f65148e24a97b30c3e18ec4c983a30dde513224ac523128a1944c2084948ad3471c82082f72221148e24a852112f219444c68777046e08442b483a106420c6c09b83470a4515a64b98591092a14844bc8973075608444c687770d4a148e1df88250f8e4e6c2a584950ca25f9224ac651131a264c2e48945075e148c4b9869f104a207441187c71022229c2f6898507a225e4a6383c70ad212544c443c7826e0be41e345ed8322155c6f3891e8a47264c2e48945075e0844328898d046e17b4b07882510461f1c4538321026e148c4c4849512f20f444c28557037912561d782110eee063c9cd81b90aae02d44c297b32b3a187c4bd9823092a23ba2f6c651046e1aca2e4c651046e17b41a385c90d4b0d7c48f45ed932619844bc86ef074626343bb85ed123e25fc10b932d103e228438c85590aa626244c286a381b24ed2328c6510f791a862ab899c8d3f528448f4661846e08d43614651846a0ad406886068c9b191406c97b28c0f191414445ed846a187c2edc0d90511172e09f897e8b930c6c4b945c3803a08cc00a85bb810e5de22c8c13d123d0f1e11b83c7208d0f460d383d08ad30ebc2ae82131fb2380cacc8979130a062c1e845238a46224410992cd131d148e41396108a4308dc11a938c892b50dc4c9855f12fd124633082aa88fb1dcca54447b85a60e72060c771018111e6728806b04c1060e36781650f72202c45d81832c661b8c09b94b888ef00f42ed933688eb087c24e8649078910fec10958f2c5910e668a8bc70aae3422217c4df09b245ca1f9c65d16a50fc663d84a91539022e022808a87df1db4a5583bc87c31de4a54400d8bda00321ecc03311b50f562aa855f0ab635d21e9cf39235a06cc7d143d1846e08d4382839c879f0f3c1d683ab17c90f3e64083af17390f163bb94e086b3466420d8ec686ab39440e9432d8eee2db2158c217303256920f2d025204e11cc81441d7af3639c20c0c7792fbd05b620d915a82d31b4c0b6415988e64172081c1fb11a500a60c88db2804b187cb97401f8ed64ee200bc15907aa0f4c0eb8bdd065a007c012821903021dc40b4801712b637ac1589554802f0cb408180170aee36da00bc1d70206505c15b86fb07aa0f4c5ee801f004a08640c081e5002e5a741aa89b7104a15344468592802f05a42e580290b76005c1e883d50d82056c16f97b71c590d56012801f302606020f2c2190ee21b3c0b2880e83af0cb400f8025043206043b88169020607941e883d5139a253c1aa8d370aee274c2a6859311121ee445d8159030604dc21f851509da075c433850d0d9e1d2c3a98cb30dc50cb60c080250ee2007c08181e5065a27349c18d371112274c43483552cf60d6c5bd886686ab007c0f2816502ce219a196c3d507a62f740c0801f06da0cb40c0801f06da0094507855118e50cb60c080250ee2007c0b483cf07a24ec4035842f065710c428d4159803e0dbc0c0402582d200944868e3d003e08540818d37146a07944eb86fb1c2206047078a130ee60db4b44899f02b22594b4e89bb06564f6a0acc57f02b100960b481031a6e28d42bf801f1c2207944eb8a13030238749a889fd12ca083409f819106da1f0407382ad1315007e0b48939125e06043b8801f02063874012891d2706222445d821302d234dc1588029002e055c8e083cf07a20f549c386e71ef614546f88ce8803f040c40481031a6e05a400f82b1141e256c2a88a1285630ac42a6855b12c10ac64b285551469007e0818d3702d2060400f82b112721dc42c99383043a23b2158c1690302283c4ad92e91425007e44488bb02d206042e580290b7617242e1801707a20f5400f89390ee224c48e081571be224941aa892f03021a74356892106f20c8a00fc4ed02d2007a0acc13f02b105a62c88103856205a44b883d902060cb42e585bb0d7600a41e780171286055c09f89ef1b3505a60b482b11c322942158c2b102060604353832d0b9616ec35d970106f245ba158c35907a20f546f882b086b30f441ea8df1020606043538169065a172c2dd86bb03ca0f4c4eb8a2717ba596c51a416982d21634303416983020cb408183c50ab224f444488bb03ca05a41ac89ac82d306041968103078a156449e8889117605a41acc6cf06b25a3a0b4c3d507a62f740c0832d02060f142ac893d110e22840b48771079e26dc37698290e2e187c1d788e712950f160b48181065a040c1ea83d303ca278c5ee8a450a9a24f444488bb1f22172c2dd86bb07a2) (q (ReplayFast.packedGroup 6 0x281c23f849f093a245c1598a548a4311148d343d184220074119801507a208942dd447f871a039c32a8237046651b423f884d02c2209c290833c87a308dc11989a7145e0e3414585c50b4a1d2cb538a59068e1b34afa434b84220e34119823d06a2429c1dd881d0fe64f1c5038027088a290a013c555143d001611b823507a20e5c1ca874f0dd61d240c581f30336009c4e18a4312de0d4410880050696193c296434b90f2209c1e1877314b100161c680270e9e270c11e8237046a0e540cd896f07a2290c0f983970e920df41198437000a0a242d683ab0c9e216c1a58fff11c61fac44d95c908c23fda1a5c85b06fa0d2c423464f8a9615442d28a4e8b5b08cc11a90831fea42c41a5d33b0bb21fac95d400586fa009c3a789c3046a10dc1c6823d04660a1c00290831fea3c9499d8c4d11910016013874f138608dc11a8395033625bc1438437071a08f411983ab000a3fbc78f81b71192422c3cf845f0fba377c8424005804e08dc11a8395033625bc1d589a506fa1d3c4e18287086e0e3411e835104664cec30480a10fe21e7c002834b11923c847918f2b0b5a0c5c781434b84663c3c7f9900503620c5c7b1400586fa4cec3f587d50fde20043f8879f004e08dc3a789c3050e10dc1c6823d04660d2c7f88f0f000a224a1a5c2370466220c00280371e41009e11b8235072a066c0f9818b072e1d243a7838d06961f0411e88ad06a2193c0138237046a0e5c3aa839503361db421b81fd071a1f3c1e1881d0fe64f1c95989548f9f086c06888ea804f0eb41c683d112be08f4143802708b61f3a013c3d106fa173411b8027046608d48618ff9210e42542ec86050d0e133485f464f846e08d41ca819b06961d3c3e088ad06a20e341e8895f047a07cc0c583970e921bac1be82890c9e10dc22c87cf8b4a258c2a788772c1a5022327c3ad128e08dc11982350c9e3c3c7908f1f1e4e2254791860901421fbc3f585ad10021f5478183171e560014441464f875a0e344af8237046608d446388e3006e1f3c843909501324d0c2d5864f0fc602e429793530ff621e23e7c037046608d499d809b0f9e422c22f90852a42377a3e7c7cf12bd238e11982351fde4cec7fc48c792be08cc3f8879f118e117c46487cf1ffd231e3f8879f118e232601b8892918f08cc11a8fef1fee00e4a7e48ad875e0d2a44ac233046a3c7c99d8f2691270e341458233046a18f415a80fb2a7e02ec04d908690cf045c15a485b86fa08cc11a9003211e433c22d90c326761fac3ea84611bbe42e2423c3d106fa173411b8027046608d47f79081211617642309085007e1f8c26690888d0f1a1ca8387e28f830ebc4a4434b871a1f0411e834a8f8308dc11a839503360e5c375874f07a226d44238948869708cc3a787c105ca0d2c1b8909a908f08442ab8cd70d5651323e0c37d07a208dc11a8395033608cc841818b071a1f044af876d06a20ef4412881d10361fcc9e387cf118a50223e7c55312b11f061198ff5046a420c1be87c121621f3c856845908be429c852933b263a377a407c21128991f3e1e887ce8f830f443e087cf8abe155c50647c1846e08d41ca861f051202d40c5876d301d1d3e11b8233046a0e5c1ca87532c691aae30f95708cc308cc11a908304b24022291c079128114861a383ba892b269c28a438d892a0abc1c643e18ef61d3a1c6c7c1071a125429086610a46243c4ff8a4712ce127c07087790d560f844ec864507425ecc05a8ac08a4719843e0838d092a148435587cf0fa2148c404c96307422752291c4a90eea20241d0895501c2148c48d480989521dd44e380e10a46249a3e8c8f9074223aa3e7c4950a4220243e884a90f9d20261c684950a4227ec4b1890b094219249f146618f820e3424a8521046a036433082890c3e19141f0880913f62754527890b094219241d197fe9013202447f88f9122e192424e821f07465ea2404c01d04660054254821d1012203c0438e96901f203cbd083a30c92281a407c9c70c925e82404c4a90fa300741198015207a42a412c80871d7d0f861c684950a4208cc48789ff148e276452a849f01c20e8c81e90a904b2095c1f047cf893a23fa3e0c2ad09291efeb9e88ad29651e1e10f95628ed71e1c519876b12c51e1e3c3895f0a9a25623c3c5510ab628323b5c55514210e3624a82ad07191ace08894e908d10f1610b836907891a7e10d97488bdb269c28b439db06e3bfa1c6c5ed01b208dc34f8749046a08cc24a874d055607f41ce877d071917b611b869f0e9208d411984950e9a0aac0fe839d0efa523c1c6d5c7046e1a7c3a48235046612543a682ab03fa0e742f6877d0eca0abc29087bd0d661e1c1c68a1513e6272c50f89b10ed6286a3c3c95512ce25bc4a6896b0ed625221c6c495055e1484107838d14aa281c52c864909421d7e1b583c4871b1254290855f0ebe0e323b5c5830c92128436786ef10711d7e2af820f04664fcc412881f0f5222843af8a0309425db496e475face61a9c93b899d0e2f15944e846b3921e23ac48b8903122623e49f9855f289259ca355c237046a0e541cb81fd0eaa24da34fc4950b9608dc11982350d3e16940fa81f728b65e7234fc4950d3e172c00e85210b8a1aac28784150862118422f97b28d5714842e68027003a17142cf862d086615940fa81f7082a133449b875b0a11) (ReplayFast.packedGroup 6 0x4fb49898298802b102c4dc83a5071a08dc11a8005271a275413384790a4209a44728709003a08cc00a8287047a42447fa90b1057e0af415c85232b0a3a52291c5d9071a08f4114803125aa1f543ec87830b66227407280530ca61b4431293030ff617ba290c38d046608f47924479800a08d405a8606881711e44b182370466269c5128581042208d4002938d13aa063c1c68645051202d4068890b01be102c41297f70ee6292a205c005046e08cc3e381f1037e058420544f184663fd411b9091000a1c2411482350c8a0a2485880b501a218142ec81b911be18ac08d803b113a1e2223cc005071a0a2c23c82b50ef618ec9ba847f800a152c39786f90ed511e60028645046608d42dd440b868a152ca3a43bb8aa222a21d2c3a5046e08d4002938d071a0eec1d08963051a1dec159863b0fa20a2405a87a3275a25521e8c82307850a361468004877708d487543a5846e08d4002938d13aa0e941c6828b056a08dc11a8005271a0e3447c80df129a084c31d8289016a0eec1e3c8250f52040403c89268777329c4ee43a5800a0acc146c6450b9509c611e838c80df155c9b640279046229c41287a9071a08d4ba386ab28bd008e9f697f7121500160138005004606acae3806f0566172c30f827113b20f442af8a1484e30844241838c80df001401181ab2b8e009c1c68211056613c42e54023804e0a3421b800500de27844b782b30b96160c0118a550c3e290c5278a1f043e0e34325854d0f0e557450384a32dd627c41fe83a5145d01be013800500de571c2c18023074627444ea854f0b5901be01380d1051a10dc00282b30b96187c0378583004609c44e889d50dda087c38b944c84e31bbc15985cb0c3e005413883bb289a152cc0343bb871a1db410f840b148e208c32588a72e7909c6ba886ef04665de42e5861f289a152c2338075885646fa037c2b30b96187c1c68233129a259c29686ef0c96258c10f97a9289a128c2a5895108ce46fc2159778804f00141c6828b046a0ad42c8863d2b8e0a2405a802712de23ac3b680df04360f0441287a908f1009e002838d05160ad42c882350c7a0a2405a95c70cd60a34108806f13c2245c0c780df004e01d408086610a42546c953862880eb08dc3d287a70f86208c0dc83bb026e0d1c1ae83191349009e1c6806f122e037c00289e104220a2c15a82350c7a0a2405a807502021e943e1802728c101d60378523122d01be1088005071a0a2c15a8591046a18f414480b52b8e0a34a0c8cd7104a1ea403788f901be040433086090142546c955827080df506440e8811104a1ea43e38cd704220f2c1c6822907a2063c23f94c728a615740dc80a12a36242c08d884301be040403a806f0f110a36002828d078e170cae38023071a0a2c38c40238446007401180cd276a5a342b9948f0e9a4e04ada81172b76193c9ab45c38b860e34145896f0e2a1c662c882b48e2b08cc1598a550ae61ddcbbc9381128201ac09b836916d9170e2e1852d844a007401180150a5a03349da968d0ae6523c3a693812b6a045c04695bb0c9f10acc298b468a5b25ac3de852d12b111e6080807912350f1e00283c708f2293c1d189d488f3571c1c6828b0c9e152c38a82b529a6067438b83a308f11c5e4f0854f13a11c562c895c68c9f571c2c8838d05160ad4ae385830b5a0e8c5218779043e1bcca11886f110a4ee22d6c92706d231ca2c1c19d0ada534a1e3c28d078e25bc52780d9043e0e3411a82890c7a13c652a864b0c3e5ce452a44799486153450f43c7851a1db4205881f11420f1c23c80d909e11486119904488f30a343b6840b103e22841e3847909e3258c2ac895888f31db4205881f11420f1c2a588210fca08dc11985c329a611e44d38515237d11e60ce838d09e2148411e84788a4326e42a789b489e30da41a8892288170f049f6974e878f1db41468005046a0f1c38c861f05124dd406c8962878f0e3414586ed0dde27444a6819d0b2215b41a5d4d305690a3600281ab2b8e0d2c14683c7031e27542ae9374878f0d2c1e3882528310f1e00281ab2b8e0d2c14687c7046e08d4a0c881f114213c44ea855d297a566405a81370512187c38d869d0642265c20583c7202513c61e8855d0abe2842146c34b000a06acae3838d0a4216b42e5861f238a0a344ec82110907192cb9c428d8aae157c0c786ef0c3e0e343b682112832209440e881f1046204445088a7298e514c38a8483051e0a34327959d146d120e1198ff5214e0bdc22a8dbb21490a36425876d071a08dc119823d051e0a3432789bd13fe269c2c19533090628a427894268c9f1db433845ad8a4206acae385ad0dde152c2e5861f101d172e1c6828b046a171642082888b770a2408897788b5b152c0d595c713b24fcc412881b0b7514860d595c708fe5064412881b0b5a14842ddd2e10e2d16b62af89ca8a5b1a9c8e54521846642b482094d504b2172c762447f87a2152ca6a85c287a3506440f88a10eda063c11a8d8b0d5636aa1a5c0050356571c4f082330696293c3bc9779128201ac1b493b1143d0d2e0c7834b07a2170c159818f14aa4fcc412881b2b3a5d5452143d183560f4448b85cb128201e450f9863027e39ba1e8c38d140e19541088235056629543bb8dab016a0a2452c861f06d65eaa1a5c18f0422152c1a589c307a2293c2a88a430a42))) (q (ReplayFast.packedGroup 6 0x317424e8c62928f15742a78bc4928b067c015494382de04d24a0c4a3070524fe2528180927b17bc08b47bd8f7a579249dd40d2e25108e3b8821d00fa108a49ccec901fe46ca3d2ce150f4a3da249bc079042a0da4a18869e9263614cbf44611a6e21844234492f8abe23e2496c2bd0555018e031805f041124a624e8a70924f04cc34c8e04901f1a0c407466580661992492c38f0411248ea6584ca85f30be4abd49218042056a48fc043120d247648e891f1fbe13747d9491f89a2134c7dd491dae9a3faa48dc0ad041124661b786e489171bbc1d4848a838708441af81c2922f0c34bc44915841219d448347cf9c921f3a489ce491f4d210672488408e2f392438b47c59c921f12077ce4901dd182e724860a8a7b392429e46b59c921ad2390ce490e410506724814092233924a4a490f9c9260b2486ce492b4d242e724982e92133924c1542559c920952483ce492579241672495a88d27392434949039c92527a096ce490259170e72485c291ff392499c48fd9c924d7a47dce49256d1d8e72487628413392410448f98ece59c23dbc21107421edc9cd48ef86d631ca476c0412b0923ae72487cf082123a69ad86ba8d231704348941f068923961b6982691c7359c24c8d2a91c34e8c01b950491bf0acc54c48cd96d20e8c59d48c985360a22463c36b17750f6e08d83da915b29ec56248958b821b0225ec83710aa12f2449c7fd16a91a1e1bf8686910704741edc03d029a3bec1ed466581fe199243cc5dd05ee5e0243bca8d150a153c543485b97622f32421c8431a411fbe10b87ee90b32b5c2ac8aea90af128469048398d9a1dbc41c484d86ce5caa3dfc36b0f7d212e6d68dd4908f0ebc1d18afc83cf233c40d88cd10d2079a421c49f09423552420c0411f4d20fea488c9a907b049c18a815a901f047426c84ba9013503417147fba532384c95392ea8fe31e5ca7e47ef82ce55fa037c19100dd1d0606f87408eaf155c3ab47eda5624bd23e8c57108d51f3e03295aa8f93069c382969a8f8b170c0ea47c18cea0752072d69d059216cc07247bd9122209cc0947afa28644fc26891368f4b411c17c90128f4703d4015478f83da061a3c4c0d3018a16b23c3c0cf2ba11dae346961d26b51d5e0c893c32c1a58423a7d491256a4a023a0c4a9043a4ef239cc2af2a751c6e37c872a8187030c08b4719809653b238bc5f130111c56366854d096a52bc2c94017802e35aa37ec0172e29042e00b810a8def005c42b465f802e197a368c0170e811aae00b86fc8d43005c3e44679802e20f233ac0172901198600b97e28ca7005cba5464f802e50ba326c017285118ae00b87c48c4b005cacf4607802e1d5a2f7c017299d174600b94b68b97005c9a245c3802e4eaa2dec017271116ee00b86f68b67005c94e45ad802e4a7a015c0170055164600b85d0874f0e9c79f457d82ce1de4a1d452da01e3a82291c2172f95001e00384688a4315145a3420183fe0802278c515086512261d786a088eb0dac23a447f8eda362a23dc5d7107d11e602187ec88171b3c3c743c7843e12221d2c0e12821099e2e68266870b067c23d43838ef25c5a103c0f5040d0e0637c966e8653177cbcb42d7843e1eba15fc16f10b1032e0658e34857b005c145838d27410ae6106867885230db4afb428d87625a52138c68d1ca509a63b894b084cf1b5c16b4229841a4b320cbc1972e0507a63b9967c81cb1d4c1a2400788de15b42284005800e193400240e381da4aca00ac0790201001e1c68007002a008a003c007286e001200ac005000e17342de863b002a15c439883792e321b02013c77d28c5008e14582b4802b0014003877d046e08cc31d857128ea16940fa8344800f08d40028607046e08d4002938d000e20240118015071a038c1d089d90c9603443e884a9004e19d44ee40e3846e08d4002938d000e20240118015074a25344b380e306fe0e3411b8233047a425a011c015000e0e9411b8235000a4e341c6863b05660a243e880b51012008c4a6837f047a0d4443b8821103a202c3f983290e864d4a011c21b071a037c1d083c710ed005600383a5046e08d4002938d071a08cc404857d043e1de400a8023129a25244b383810c96191414480e32c56221444887d3104e1b1cb6193b681c712a406887d0804708dc11a8005271a001c40480150c8a08dc11a8005271a001c1d088090512008c2ad89ca804702d41c689d904664a8463987d1068e0444bc54015800a18ec3bd801508fe31cc1b5896a802b08d4002863b000e08dc9c6877b074211fc2d64007846e08d4002938d0816005400389ab12921de4146877b0c760a2405a8ffb0a96154439786f91369001e00a821f074a08dc11a8005271a001c4a68023071a08f41c693ed057a20940f480df01ca038c3e384f0804708dc11a8005271a253400a83a5071a08cc39c864b0caa0a3c4ec89c70c760acc1448023016a20943e388c52b2e429c22289d0800f005410f857d074a0014384838d046e08a4119826904e242447fa8383057e0ae4133864b0ca60a449f6882503e2059449d863b2162176431592ed113e001ca724267846e08cc1389091057e0e941c28383071a099c13480150afa1de49f682bd104a207406f80e50f8e1f4c3688479216208cc7fa85d9002a087c1d280050e1208a497684f111c111e63228004857b) (q (ReplayFast.packedGroup 6 0x23f20d6c215035900a62bf80288cdf1dbc3374d1d833634726d7c76f2795225e2aa889692eb087c6d74607800a181a2e8d6990ba1148695a9490839f11644ba85208393073c0e488408c9b18dc002864d0b7a17ea6e4d0fd243a43249268a112471370e16683189b834b5c12396809b6f0c1c1848f9e85b3067c16c4db3a3f247fc2708fb4942b43bc8ef90b523a228448f446a58d4a11a24fbd00d142a41823f3c00513ed0f463f383d09b63579c5254d939b260eb41d78ba29b5b0c24179901a9b570d741b48b269b4f0da458e4da386825a642d949fd93fa08cc19e49d789aa275c8fb4d9d86d60da458c4d9b86d60da45ad4d9786d25f026c9cbfb075632626c5c6992c3a4b22418c7671061361619e8343046e26da327d6990c9d35d61b0835f16cd0b6600282d9073535ae09782089acf44dc89e841922710b4616883969a8b388ca3992ea877f51041df4c55800a17ba5dbcbb72b420eac62a4bb7ab422eda69dc2cf072934de68a8b4919fa5aac5e34d2b9f1a3e9481f82f5221d333e6ac83a3199d0b6613d82d907313486485896c998b0e846624d0d88f257424fbc5bd13ed33a6056827e93ab4dec4ea93971239335e5cc83af18d132ce2d684fb00d132be102850c8b1316243b14ca7842e15be1d6856e9923405c82f905920160b1c81e4c718ef61cba626c65d257131263468320987f40fc6dd9194840306741004c1f84220f0a606d49112552fd6a48843097e35244bc549e982ce4f22100c1ff0402066c4f44bc58442033c08b4bb1a9a6033c7284ba9a28a2dee821825d1d8d2d86821914504ae42ba1dec77307792d5616481a89677175cbb486269623010cc2c4afdaa124b5257cd02d1b76453a382d4d109961c12560c23b049e23f62d488fc9557269ca488df094b7012cc0346138cfe4bf4309483f907e269a52cc2592181295e1b4836b16992956510837894a7089408b4a51800a07640ed80430ce926d620184051369293e35085428eb307fc3ac414d9f4a46f488791b51e7a468c81f82f509aa0532526c1fb016616ca0d1c1fb03461a5c1a24393872604bc17141a58bc21aea0d1c1a503461c1a525c3b70b6600ac104812f068905e60bc82089493340c67e8a478aba2f02522cb6116c6153c5b449e39ca24c4498d89e2948723ec0ab4a4192121aea0e0c1c123f528e601f8f10946f00f47804a3586ba0dac2674427808a109a519c6d90bf528c62c889cd8db22732517c25721a528b632e97c6945715e45a34a298ef619fc3aa978c887310e44a396e117991d463a887610cfd289e2a68bf4944b3ae420f915294471d2c71f4a218686364c1a24a1f866a0de250ec8fb2d09286e2d98378943316d42e086ba942b3ff482a8a1120b5284e851915d22c6284630480a108e655941fb4a0f80d21a82506c8c31417532c28b4a09800a00aa006c3c90019281e056802a881f1f3c2078208940b269c9408c9a924b0edc0bb892525ad280e0bb86dd05920d12500c847161927fe4848693064127f64db834093f7012cc0249f988de27be2b2952492e726dc1a2434d92e627bc1b3834c93df27bc58c49f78c3a16420b8d5c302e237d24fac76f0dcd27ceb338af9028a2c3a4f8d5730aba153c5f849ed8ea627b220dd1551d76106c8ae49ef869e2c424f6c61d136d1c1638295fc93d3182c38349e7a0ca592482b49e58bf616420bcc01902f1278e3e7841493c3242c9ac444988924aca4efd64f1ad22d924eec0630499095647e825493b726dc3b149d9844e0de419a820893af137c48e49d5923a138c9bd49d394d60d4c555460d8c1a1bfc2c845898b121b642c849d1964e0d6c62449cf95022b64b1f8ade939b100c2fd49cb8e0e1d8a42cc8590a9a153c56f49c997c6355cb1f8d5e938f2b1c24e8ad8938b1aacb5a49c397fe11a24e0c9c109be13848ab49c1a2a2138c8c249bf89ba3e6a4dec4e309c247e24ddc717082126e67cd918509b645ca4dbc6db0dae16424dac6ab0d42151a4d9c76f0ee234420bcc02102f126c60a18184935f07f410182bd2f5a4c5a4d6c0a901f126ae8cc97cf235d26a62d695b2934b3b1c8cf841d235d0d661ac919e933f10c42818434926b17dc49a499789ba472a4cac23b0b521a4c19d860b0b21264e8329051083e3a424c8c1cf039208221f8c3f118f9263ebc7837a931b0b3c015498ba2920c347c942d985b216424afc95f236526266638378881f140c2074987860a411a4c2c1270055260e02b964a930326044c18a61028a29724c1c13f028629e24c0ca6b153a04f4540497f9e3a17647b0497ba69254fa4bccf19201600d4a9f497783fa080c09a49758d56185a4b9c4cf2d962c3a4b8c0af041125be350854492cb128c4b2496d8d5615024b5c1b50e222ea24b4c5bf04fd078eb2096e903c5259e1a98cb092cb125c657483b8e221c3c92f47598eb2151a40bc89d10751e7640b879c92c754fc117879692c35ca4551438f871e0a224afc30d1f45257624c84971afd256e24c8bd2929325244ad84991b09256e4a48c71094631ba30bc61708a12566388862892af491489190f523560b1c9144955afba0f0a3d6c7ad1a7a126c57847ad894a5c1a25ec6ab0a8d053608e81b3006a12f43d6814c92a3026c470414b806a052c711494f88e6607a4a6c6a1089a02ca4a5cf11205e06cc7b3494998ca) (ReplayFast.packedGroup 6 0x3d16144832105921ce278dc5e706f2288c70580051e361dfc33f85bd059a0c82326c1c9015a3ebc317c67d0cf60de4002862f0c6e26dc705864d064111ee23d8e3893ef11644fb41c99f5e02b415a83791c1e1cec0028f5303913aee8df927524c649cc7ad8e091fc537ce6d28eba96ab132c19041c9815a28542f38df31f5e10b47a283792f2207245aa8ebb856a383c39d800500820a042d982bd198e172c1554b559f5e02b415a947f08de27bc14441c99c1e1cecb6284690b3607242b2884116aa0c8250acfaf015a28541bc4df3856a0de4002937f1be63aec13b89b69e8b02b415a83791c1e1cec0028faf1e8a3d4e02283e3010e16cc15e805b198e27962e582ab04ee26dc4f24f459f5e3c6e28a842c9d77383c39d800500864dfc18885b31c2f0af4a2d4a15856a00143218635136e382c1909791059a172c2fd801688f72854a1a905b20ea415423d8f1a942b41348ef8f45147e47f2315c63b0c5619fa4fbca15286a27da6e4d731177212a453d4d91a86a3dea667d1eb286a418a563cf53158e2bc42508d3c958f12742548ad2940f333c563888e9127010c0e681c712251e9624e93008347364401540ad815a0dea05cc1fb068a0a6c979941e815b281c00281a3010a020c08a810f02223ecc01580ad04121e9433c831106f20c940bb80b101260b9408880850106045433c81ab01f6160c234948d08563d6c05e80b90f2e41a444990188173238405c85dd24f11e9608a810f140e021404187a498371dcc5b64a0782220a240d1c283010a020c0028115021e04440d1867911f600ac303867508b202ca0d1c28303451e96002837906f6281c7d99758834700140428083022a043c7d7837906f63ecc01581a302ee3bec75d88cb2e260c82323cbb91836192c7c141a3810a020c002810f022a0dec7d9802b06f2055c1908331041202bc26582c92f220b9430f81111f5e105c1a386451b9210ac28a84670b32068c3238e1713621e9481e4e1785662ee47c18e1727293e0e5d98f83119926c64d89435231a463c8528a1121c537268df8faf1b92162c22f842c9f070834bd54dc9821e3ebc0428083000a04541bd8fb300560de40ab832106620824057848f11960b24bc88111082e0d1c7db97310ef237224d8d039201240dc7fa89b1207521167ba8fed1f063c2c4228fc89f77192c3248b8e9b9346fcb9982b300d62ee4b98924f1b92127472c974916da20940da888d17b2591c5e74fb7800a11642bc86a10166082401585b31f660dc27dad0f71c0a48aa5d0cba10cfd11e6042867911f611e2563c49d158d3ece47d812b06411e96a1a91988e4f1c9c3d24fb19c1a410a7d7c42708523d1e1bd82e5082e3c4e7d290729e0f3c4c7a381b51e0d3c4e0db81b11f6d0f6e78990131ed240dc1ed90409f5b398c96a4fa7859a5c827d2d43523f53e46391871d13b5068e198812b06660824015860b03461d8a7c7c6672de13e361198f810f0227fc00b4f81ae421bf2503c3310256281c1044f7ba3de476c876822b1f610fa61ff83e89bd707ec6f54f71a56a4dba607c9290952303a558cadf07462ac27b7c3071bbd205640a949093db1d6c4f64f63975614527a9caf51afe127c6a04d6b8b5a1424214850c825704ac6b54efba59610a46f84d8b939a275e35a86ab0ec5275632c85fa923b275448e84e113ad0f6e0d983da99f3362c6f8457d99f22d142be8cfc9c4357b477d8e209e9f2d1462f813d17813cfeb56890896875e945a18b59092e2df2795d7c730a53c9e31298529e4b31cc63d4f238c0a25ea54dd60730722a6c24e8aa29e432a7463584a118f93c7e11093a69e330bcc18490169b4f0d746d34f1198d631ec24e8c7c9e1f512ca8e866301c53c0e9788cfa925329cc4948a689e03123c246947f03ee080ca234ac789522b1a729d24524a6418472992cf1f9d398e01f8e62901f3ea482191cb23724664717952f101d3beeaf691d509be49da4edc3b713b53b268d68f5303623f4275dd6f51be13a5e0648720855324d415487629d2b61ac28a447789c611da308c5bf0b6e171c30848b38a2a4b5c4598df0960b0dac58245318a625faa737c55b0ab22f3251bc039146d398e01b803b1e0d39560cd8ce89c933924a9d4e539f9e3d440d891aa9c9b270c2374e49947a5492352c6a508dd391e2689264840308840ed81d303fe1c84100495b9cc62f1c4ad8bf69c8b50d426e90769c874654a1a903e97672ecc1d18be490af223c72184a910ad390e6398ad89c7f47e4a1a9070999312a42508cc89c7b570c85d801697ab2f54544849f17ed38e68f4943520c138d631284929c671d4c3aa85fa9c5b0b244fe4e21a40e13849004e1f85920e6470ec7531441386e2b285991c334cd447e4e17a86a3dba70ac9b70c9d3846b89883e9c1f004c9b24ce799ce50d46d94e0d9c1a0c1c1778f8e9c1b444c17a8fa89c174dfc6f9464d865e1a4c3264e0591624aaca8d4e03861250d26f9c73b0086021c3278ba72bcd37ae0fa81d293e316344f84665883e19920f3c55303cd00a610880288cf3001433c4de7842e606a4d8c41914210d9e1b389b08847129421149a9ad7226a2348c6990d2130162ec8c0490e31dcc4384dd58d1e20220afc36d02bd1bfe3bb97e085a31bfc1684dd38d1e56426e8c77127050e4e34b83929b9f16e426648fd8476)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27be00c81a900c52206007888093af26dc19f49b58bae461a4d8c81508651eae03c82150f55262e4da936a8a4314849b7495f84ba3bc2498c55715cd141e96592970a0a141c2fb9600901f35ec81f82ff20ed1e964c5902085c304ac17046fb8c4a1232368d74907861dcc6be467b87aa1564513457d9df6145229dcc7319f911ee08d811d225111e604d90f2815b543c05643db82ee37c410484cd0a6a14fc23342a988de11a429b8616840351fc5a340e594022eec21f8bb507462fb2056c0e5015a53c41bd80e506260b941bc80ad011e0ab408895eb04020f6c14484790b7e1b6c50c827f2bce1df4b1b86fb055111e60478111283e269c28b951d0b1652fc0e0874d08f6614c4f743db85ca023c15697d7050617841ed85e1011e1aec2e0941f134e145ca8e858b038227da100c37b01ca0c4c6b18379015a023c15681112fae080414484790d720324237972f0e4a1c7c30d89da88f311bcb97953b1c92111478f8578840303941bd8379015a5f5c04785e104020f6e0648e0a840303942f080ad011e5f5c159837906f60b94189851b04020ab441f810f02225d6c35d87810b823cfc663951d2e765bac0fd81c108b234344af4201855a0444a4897c7283e0704c2985b50b7e170435d8f9108f20a22072c37b06f202b40478115021e5d6caf597d7068e080402183110b8655ac0158a1b1b62269c02e8cc729861d2c3a9875b0da224c4af597d72eb6010c015805d011e0ab40888b110a2e03940ce93a907b614ec0e043db811e0acc035857d07b646fa100c37b04020c82323d1fb1b7641ca100c37b06f202b41a383330662591404782ad022257ac10080450a770facc0285b728e108060479645055a044410082892a765cba100c08f021e045410482cd2c8a0acc156975b2bd6187c4078201297e162c2b197fd0e9a06a429a8539259638a40718f0f0c8e070461f42018c8a023c159810f02225d6caf597d70f02182c17282b3002e08040d4853b08ce26c422289d7237d14ee2a5853b0a6a19ec38b973a8403005c32182b30402076cad786632f6a152c71481c10f49203e047851b101e1df474b93dc901f145c276808f021e045410481112eb657ac52481db08ce588c48e8bb3101d30fe6758d0119fe19243df4a498a3616642b2851b011e043c08a82092eb657ac9dd81a8943f0eb41d58bcc8f4b33f467f87a519d519ee71482b3187e493c33d89f998e634da4ebc67b249d26c66738a491c7d257e21c8e3e8cfb3144bf98c688cf7256c1d7895d1a8251a469e457d99d633f467f849d0af90f6e1ed8c730c7715342ac8d0e87b733041d18d14847f340c1d78bc08173001c72640ad81720acc0568faf06f20dec18983db050608fc21680450c7508fe141837b06260de415782b30e76288c0a795e7047e14543bf867f05525b8c6708344847f3bec4d3868d283e23f42da823e87b702b405c837b06260de415983db0512010431dc0871446579a1edc5e10c7619ec33e8a40839f27e423440b9815a073c1bc837b07b60a0c0878111022a020c18982e5010a3ebc15680b91362257c7d781cf021e04540428379015a0dec18983db055a020c05c89b1050610acb9749b1800a392405898530eb636c24afd073249e49cc7ad8a3f247511e6724847a817304540878337143e02e410443db839e044414480ad13ae00141bd831306f2073c042810f02220ab41ed94bf0b16257c3a58459149a0d121edc1cf055a3ebc088810f022a020c042837906f602b400289b113ae58f423c83131ac6105c1a3842b04e2178430f82e50c8a1aec79f82d10b320f6c323938b286a5fb47dc49d7839e04441448faf039e043c08a8083010a0de4056800513620ab42f086450f023cfc35d495f8bc2020c4af49b1b0a61d6c75495bf1495257e754941f0b7e17047c886ba85eb443417a8fa2839f02b47d780050e76383c15a837906f60c4c4af81cf13620a7414d842d008a17944f28a1b198d26c6002873b1c1e0ad41bd831306f210b4022808714360af402d945a92bf0de40208da50502286c70b41cf885602b47d782b506f60c4c6b1837928fe1cec20b895f0a1e073c14182770d49073e707955b05ca0ad4a3f873b000a1a7414485e11be638ac2e086b7198e0b440fd81f5039e074c4eb89b1192250d48c84e2b8bc2172c35d8e0b8c663e426f9c2890bc2383caad82e5056a001434e82a3048e3e0435d8a4105a216640ed89d707b728541ed8dbb233128569c59435232e3e8426a919293af568cbf38bba92bf0dec189837912be0a6c24a495f86f60c4c6b18379051214544d382a3048e3e32056c0ad06f518be184971a8393257c81e40ad815a3ebc0e4837919361b740bb8efb085618bc4eb814f0bce382c7078005055e1a4426685bd142a369414085fb1b17164422587e6942b3d1423449d786f2326c21585e70dba382c77d963d1c1e001415a8df313ae1e047d382892f220a744f249d782ee1b7450a83450546091c4eb4a158dba0cbc16696bf1b1518be0568faf0c5e28526a8c0411b4a24b25d9d515176519366af8be3281635420e4c1c906f202b439d80051f5e193475d80411b4a16cc6638e2a9e372bc41d18ab29c5738ac14084571b4a053c511800507c616f42fd87e69c57001421685e70b7a38aa75dc3791e36288c02280871c16579c21584cb1d75) (ReplayFast.packedGroup 6 0x1d1c37c8069015a0d1c4cb8d590a2e10fe6e58bbb1772211c3b7843107da10fc072855f0742336a6acc50f134e37c4ace9280932f0c8444080ad132e145c9ae85c12b3a4d524cbc283281a02b428784fb1da633544cb919899ab216c2af8cc48e8f0de43a3832111025b44143820119f5333e83d906b209d0806094936b0992170427d89a704024c2a3a3c6f9015a33547668ccf0e8d33ee93b920109ae499a667c283281a211c03f8cce8e8f1d1c8e348ad908e01fc03c88ac99ab0c8444082e500d202b4ace8cd50a2e4d742e0935499ab02b427d8ed3199e4104a1a9196999f49dc9008e0320f11be6034877d0e5a1be4624971330be2472649ceef1d96134c7684c4980d21df43968641000a16ec1418c4906f11cce39982b498934ccc9ee82b497f732042a78c78873f0eb41cf8cd4977b2ef426e8c48977b391c8ff46478a9a1564649406980d20dea1a5c2ab056901a61a580690c8d28062a78cfa8c8f0b94323466f968a01e455d434b8cde01a41a583111b661374bfd434b85ca19bc0348283068e0c8409b8645069605440a98287068e0a0c034866f026e0d2c947800506f21e045008283068e01a43378137069602b44958379076e1e04034866f015a2ef47f3841725a64d025dec9e109920a8c2c182b494030edc96586dd1936269c0338251005619d429e80b286970d2c5f7867b0ab615643bc940d14022ef45b6807f1c8a43bc1bf91188697470c26e9194848f001412582470cea0d2a59ec74b1ff91a565ef83af1ab119be034926e865b5034b898397072a1a54b0e40698c8a0a1c034928f015a2f14196866f068e0ad428a851b302e31cc0c08559158d11fe2548d78865b0a1c034928f015a2f1400286430c6a0de44db806905060a1c0ed8bfb199e1b0c11d85a9026e19bc056861f068e0ad412282470546005c1bd85150a361e04c0689c5302e242c33a81d904161b44196881f1f0222848e28ecd08fe2cf478d432d970235fc578807906592cf603c8b3c9f03154c5158d3395ce34cc2e48d7099bb06742a14ccf86224a1a5fdc28700d24a3c94881db0c6a190c056800505060de44db834506223fdc093815b00222ec415a80f705561d54adb8b4694570e8c2a98cdc80d319bc0568283050e28ac156806929220caa034c37b00d2125624a837897df5cc4a0683d5148b2fec2a98bee80d300141888ffb059a0b2c026891d0662005c26693590bde146c2018069129a00aa515c6350c8602b40028283050e0ad41bd8a4506f226dc1979791048e145428d96d1002e605c4e28a2a948b00141bc851502ee269c66383110596172c026892c8cdf191433749c9aa8a3fd2337c3790a2a146c1bd80ad0c3e19bc321841705ca02b40028287068e076c947813706222f1480289a7056a1de4c0b82470dc227246678f811ffe29124e4c857111e12a47c0466f86f20d1c6b289c9201204dc18889a70cde0ab45fa466f939e4014254866f0b2d4026b22979117665de2802cd5915b22d8c3b6900380f22db27ffc07928f13ff63a9875b0b113fee188893b12393fe6048891c9fef5c4ca0692c89b5b18d420196250d26005a2b4cdad0ad13fd612789dd072623f2098c1312f893fce26e84d120dd3a4e74982f31d013fc6834900d20b60b1c80c4fefa9fa02fc04d90e49e333c648934dad9b5a41ec177913097a72f5454384a117a51d763a9875b0eba16227f5d47f252e03da399c0f7252e1cca7f3ce4523fe312626991f0927724eca8546d9ae263124266462f8db2005a0e4c1c90c5e419c1858f6c9fcb50d47674ab5956a0e845454fdf86d62c2a7c2c4cf06da2c7a313cf850c4d3f6e12e90789f0f3bfcbd192069bb7180c43645498d561522567cbc7093e2efa0f3c1e730511b866ed8acf0b210c163b886e085db3f6c18282ed1f0d3f6e7d582eb22291cae2dd872a91d71f3c10488eb01e200aa7eccd93094a5c3a7e5c55b18e5246e054891a9f932d9c1b08b209f8f2a0456b855715bd05b68a9816d1d713f162b888289f830b344eb4fbda6b22fca7dbc3ff0812144a7d9d62123161c3c8c14faf99ee2b1424f8d148c330e4430c4a1f82ea287a7d0d4cb0a253e56302886c99af0c248ab4a1f81ea5c2a507ca1f19ad27060fd81fd141d26fe4e08f95137e3e7a6cfc0391b3d3e363028d9e9f0b4b7c1ee462b800a1dec315460f867e0cf44db82030c1e29327c1c20314993e0642c8ad89ef7532c28a4f5385e60c2c7c2420f841e29c27a2c21d0426297245cc8b90dc13c3e545849f17ad2636812900720523fcc508902684f309e44c683969d7709e41cb82cf073600ac0fd81fd00d1393615794909c7f034c062864e9c57435c89d909b227a284489c4e17a6e20a2257cc2e515f121b62ec886d25a9382e48584c69be70da41b58a749b630c6caa783229afb019c32743df8bae562c1ef43bf8bfe0efa6bdd24d0cf62eca69bc5d925c92d0607c88fa908f211c50083a1168127be00d89ee8c331864383440da5021032687c77f2839203e40792d89a1b1794a884ce1880a01a2660d031286a454a628d02d286a453a61fc9b706851036a65840d2b6617d41a140f78cce03da160c11b05812ed69278ef1083e47ea513ca27055529268bd895f92be41ca07bc0f70555289ea658203262e1b6c1a14995848e26524fbc0a70c2d1b7e3b187170dbd)) (q (ReplayFast.packedGroup 6 0x5584484851b2776013476995ef13b65dc2026c04d000a10fc22c859b026a0ad4151977910b6194413581b11ee90986002804d0f02167409a859903b61d341728347056a10fc769976b135e2eec15586e5047623043f488ad04c110fe0ed890b176633546e38f0710b504d6b9a8e51026a24f2072c005004617840a086bb0d1618d40568a1908620a1cadc95110d7e0b9418b8283267a03944ed84950a1e1c9c1bc841502e6331a135d43524fa5dbc21f826a8dfb127453f40e588620fb420b83470eca1e04287859903b603945d9890a81cb076c9c58a15286a3c1c0724141804605041bd87230e3a1ca42f095b9000a1adc37e88fd0a3616940fa94c306f1050601187230e3a02b400282870862050437e86b706f505062fa87170282557a369ccb7197e1b4c6b64409881228ca705cf87061259da6fbd7790e5a41fa6f6c75d0a113786a7b92d49baf2a642548c629b233c64b7b4ceb839a071c10449219916379c596488380222482011c02306f51efe2b980908a77269c7fb8df0887f10fc1bf900f1d3510fe751909304b24052135c2012f3e403c07f809912f616ac304866523c508067f28e9083af1dbcaeb89f480d3071c0a98d7f0411008e03480ad05060a1c30f81d7087e116429d802305ca0d1c15a828b256a09ac67f8ceb1576086c324820084d746fc7ad89932e7e37b45f68dbb25aa02643ea87dd0fb61fac3cf8899116209bc13594fd23ca16c46f04023850e01a405680051bae14ec32281d705ca0a0c30f80228a773d1c21fc1d700d202b414182870c3e10fc322845905ca152c0028347004615cc6eb853b056a3b4c95a874f1bed008e1a387bf13265dacb9f8ded17da4b546dd8bb30faa1f741be87eb0f3e220c7a48023268d220e07d953f1e911efe2a58bc10a76340c11f82110aca3c0a21fc1d700d20a0c20b87bf087e191422c85730ada06ac2a58347056a0a2c95a8857110604dc639900491070b941908d912e263db4824888320bd371674380ff1e2d278e56f83af15011efe0568005050e37141bc80ad03ae19143df89e29baf19845e24dc58442198408b4d7f816616b24fcced704b242fa358c5dd0d624b521f7c3a307dd0cd65c383af1615075e19a81d70e4302b4495433580d235fc11d85a903ae0b940568283068e0de4bc8832f066e0cd439089f908b215943a78c9b1da65234526ce431f4a3fc24fcc005149a2ed44fc4a4d839a29324fcc54b13f11c8611d85a91d2e1c8415182b4949b071c6d6820883af35fc03480ad050629346e28dd70a2e13ec0eb4dd79b8a0c8470583310666146c28b850d0aca5c4a526c6451afe01a41418dd7149a5e3a6ebcdd706425e44705c93b2f05375e1bc851b0a2e22042cc8dd71be211643a74dd7847616a419681290aca1ad415188669b8b0c442f6c5ed06f135fe6bf8f4693b74a5c12889da9aff01a421f8a4d064235fc2b985149aff02b421884fb1afd29360028283050e07340e3815306f20edc6d6820908b229326d6c6610ca60ad26bfd7751ce210c498a82591ef110fe32280ad06f20edc21f83212f220b341658287009a001414184311afe0ad449686430b9535fe0028287055a17bc52985150f0236b221fc37900d202b4188888113c60ad42188005050610fc28785991f1e190c31a845913b64ad49998414887f145421f857893c701a405682ad000a0a1c6bf850f0b3610c44f197352922530a6bfc5150af210fc2184d7996421ef463d46978d2e34fa6accbe1150217245e74cdb8b660d12667c4fb1c1531265f084a7150130060d88f5e97db0ca42ee9206974f2b1468c84a119ed2d166ae8d270b922b7a4e2cc01161a379c5f6443f8c86140420189c5002d080625097a080d301a4100843f2b69219e70c930a8b47168c667472d85de0c2489a45a39fe6336a21fc2870402076c5d382870402076c034822303b24a3c94880ad000a088c1bd837902a619d421f8517134e0914433443f8b4a1d2cb368344848f0dec1bc8153048e0d12100c37b040210fc03480ad05060a1c2d18311009a0de43df832f05961df439696df0eaa2d122d1c28300d208042d1843f06f231245d991be8b470e5c1ca874903e6168a624c005050619043be872d2dbe16ec5ded33305690806100837a8e4f5efc07b82b48403080421f80ad0e4e1efa5a2c92d0569242e5de91c48f7f0c4480483788e4f0804188843f00d202b414182870efa1cb43aa85a527ba07dc15a82ab262a10c47698b451782375c55d4201887e187c1a38c49040202443938c7d173a0f3c10897ab0e8657d4267420180d20a0c4788c49087e2ecc19088812da20b9421f8069015a187c1bc83b704025dac9ee87bf238a0ad428784311f1e242c5ded199237260fc821490b92164d72100c2870c3e1d2c3a4976b0f7e10c4100869b1779324eb64962c977b0014bbc85f9002d08065de82008f7f340467f8b450f7e1d0c1484bbd8a1e10c49ae85c118b210524cbceeb1d5a3b1474f82c71db51be69368c92887f0a0c37c843e8e8f2ef46e246f98df23fdc7fc46f98622388221fc37b087e49bc93a84dd23f510fe37c8069015a0a0c1438747132e10fa66dd04b20a5324e8fa84d3240d10fe19088812da20d1c1bc8201087e23c61cb88f1072910fe6498dcb19b6143c21f4997932e0de266dc84700fe33524cbc283281a) (q (ReplayFast.packedGroup 6 0x3e0c15a890b0516057c1ce820b068a331c16582bd13c9082e15a834705425e3c09b96f502ae23ec10591c50e0e3f1c21f8ed10ee60b3c35385530abe55345f3443f94de17245368a75112e29721cec39d068a132c21f439daf1e5bd4564415f82be2ecc423839d027e01e453d89c48e0f24e434a84d316891a5676080ff1e7519a604e802308aa117c20382e505060a1c30f82b512160a2c383851d0d2a46cc87391a1207a19a411596f51f451a5634a92548e0f3ed434a90e71c0a468234ac15f1766138492e4669a35a46cc8d091a909a6147c4d7443f938238cc4b64407891a123c3a68e208493008c22a809d05060a1c00285e304910b3e5468adf156e2bac2aa87b684d74c5c9b782aa8493117c31a83e50b42167c0f981f70e961d3405992b3049205c41354249815a0ad4155936f0865081653b83af14b9057e4238bbb02be01e41ce409d8046027414185e3255e115402582b505164ad455c851b19dd07e68ce91a521d22844856414187fe198c246409d86f607e401186350c8a1e042f1809d084a0c8400285152f1e08140a085cb056908163ae8a3113fe1a64657409d83f2008c31a85e3013a0c8400280ad08665ed40a0c2cd06f102760fc82871e36008c31a864505060c840ed83e50f02115400285e30c3e0d1c056824908660814265809d05a250341678f09158e101c42c814117a610fc5f78694880f3b5c42b42058eba100c135968113fe08146f6409d899602744ff85910e2e101c527933484930c840ed83e50f0211542f182490eba09ac1688d2084d716442018e188493132c729924d24a61c3c8d541f986f6008c1f286351e3619143c0845505060a1c00285e30622092421584250a2a07e43aa87610cd21e44948941326d63b320fcc00503f10926188802307ca18d478d864508aa0a0c14380050bc609243ad875504d60544948928f015a2fb42198e3d2f6a285434d426b8f021d5418883971d461c1a124c249062204dc01183e51e36191422a8283050e00142f1834704d60544948928f0d864acc5f694971c7a285466e80ad0eb23b0c8de8f3d01fe21623accac7140e24a43538ef501fe3d72135c2490622008c1f286351e3619143c0828304d6055c56b87078bc600142c884551102055cb7a937d024a150c383809d0e2e10ca135c7810046115414180050bc60b443ac8347237e09ac5dc973109522162124c02307ca18d478d864508aa0a0c14380050bc609243ad87550ec2493c215842509e219a43c8929128263a5a3c8d6f502ae048c76646698eaa1d6c18885c11bea1a6c751928f17da123c0158669054632ca124c31100460f9431a8f1b0c8a1e041418287000a178c124842b084a13c40fcc75d03f216442fd804d11f907e66fa81572522243c0ff81f903b10926188802307ca18d478d864508aa0a0c14380050bc635ec3c882d1072e0e546dc8591024a00ac12482b49af70b941f28283050e178c0a89291251e2fb471e8a1512ad2fb60cc80b28f2334842c885e90f2214749b58bec8f23435491490f520c2494c89183cb0c12546c2ee86850f2134863c08759235635ecb984beda49a3d448d58bed036e503a3acc5c10eb2348278dc45f004524e649c8f429baf3b146eb8c649db73b6c27084d31f993c664c180889e2f3f645074b459ab226bc2ab8b4494674ad4a488a329e1303c4781c6252565159e24d85669a3f29f45e484a1177d0f4e68f83d289b73b6c92384db1fa13bbe5cf8de715f53b6e7eb924b09aa496276bcfe124e2136c9304ac992da150c12586a092532b244944a15a91a067450a4ac9958e21645648f1a99ab2a241d78af49593551c5644a4da5024ad4526485990b23352768ca8b2d562bda5f6d24d24a6134c922432997da0ca48284ecd8f0214547fe850c9d9703c42494ec59d8a2a942528c949d8b129c2518aa29d5b1a842a44ea38eaa1d6c1889736889300ac078844883a724440e9465f81e2197c2474e9b83ee18b2705c77d27b90d6670583589d2f4dac2864e87859238741cb4c478d9e311a738c9ef2615391e92e9207083e3bfa722c4cf2cc624824e0c56513821512721cd830942350a0afca7b02be2b92710c1f70b4930661d08c1883af1b340eb4e19a17658ecb3a820302ea25326fbd53b1e0134ce03080f89a3f06d40db8f0885eb0bd418382ef1f15080603c8200999712a424f8cca99ef2e8c53c84a91749335656c8af10aa62b9a371c7710dc53316507867d197f088c2b993e0926f059c49b4cb79ee210c2616c033007a39b2500ca011a052ef6675888081a70314069802a96af0cbcaa04ad7824a0e52526d2d3259654aa519c48f091a03d4bc24a15a6ba52342e084bc923b0f3c120832d1239276e6dc8cda8b932d7453b85c9170926be68f8ad70b92353a485c379000a0a0c16882c9072e013400b485b90b60ebc66248c18c92192c7dd83af185922b618487e99dfe096486947a39bee1cb4179901c8e4f0bc47b6459d9a32345424e8cf6887f15742ab8d3284d731ccb98426192522d5c2508b7c828312a44f841359f7650f2078c0f10f4503963128408809b2ef41bc4023804602b41418287009a19142f086bb267a1afc18b82e52a2256e45da8435087e1164526404d81ca008c14181410c6a02b4143869d0bc256e435f951114320c5c35d933d04c21a2434582e5000a) (ReplayFast.packedGroup 6 0x1784acd83190d760b9420b8005056a255c07793671752211c100843e81df15cc0a881532522088c55e8467130e03bcc054957856a0ee42f086bb0d12566ca888417000a1e0452082a313ae230c62885152f161cec0218d6a929745ac772825d20c9223e31e806890af3f6c77b48438c7a191435f806885570aac4bb892c907310acbc543ff87fe38d234acd59138a13542a986951509203e32286be8f332d445b284a114d51d766928add0942356a323d6d11682055a23fc54d0ab211fa0cbc1970c8e32642a98c8c8eb3012cbc9468785f6335a33dc36d12cd18be2c6867a869304941a4460d86da379a2b3c0f528b110263318408873f033478f435b846e26120c1c35b030505c62dc8170859f160441c424785de1a1a115cdc12995082ea07867b1489065e5fd8c7a80d302741058283050e065c034800506460c6c093822b07ca115416797fd251e4a445f68e3d00561e64a2c8247000a0ad442b88c2848f459c8b8917922fe134c23c422b84160c8c034876084170dec123845507ca0a0c14386430c6a01a4002820b0e3202440ad97fd024e4a0c3ae89570e662a6a105c669032e395c123845507ca0a0c14386430c8a01a430f8005056a28d414592b504560e7c10582410b42210c85d860d1cfd091e143819700d2105c01187611cae19a46738b21173a0d8c4a587a5290e3c1a0cbc45f08b201a432282b50506008c14581972ffa18bc0488a350ace08aa0cbc459056a4ad422f802300d2065c123862f8ec20c8a0cbc459056a4ad432186350c8a117c03484170ada065a123c417146a1d643348a9b048d065e3c08023056a00144078e3918a22a6c4618197063511e64478479138d0e7e1cf9733153618bc8b349878cce233620084488f3328542dc935c873f19a4952928280d3191403441e581b25a12034c39f000a01a404e832306360b3c9b3978b086217e44c39296832f0ee41668995136e173c2e589ca80d30a0c14380690a1e16341cf84170c3e00140d582230ae64eec0cb93e11cae6034a4781d912524ed43b2874d026e52340cc8401056a0274155980b26fe4dbc12288c322d623348c089af17523cdc07f80bd0f321e7c42887dd095a07949549188935f3af42698eb6919b46044668da1135d23364669003156110062008eca930f0b3400b42dd85ba164a221c36f08850b3e1f2979280d319143c0809d0c8618d40348429073e0c6c00282b505060b3c16689952f6a289a421c1fb040635fa3aec9b7121501a6034839f013a0c8c18d812702ae4d9c1f284308a7b2f545e984a90a791bf63d281b7036a3c1229ecbd50dfa2f4a23cc4a9108509be86d915f227a45941639104817f32447aa80bf013211e205fc037017e1e5c3f5826f21f101a61cf851500d2395c06c9291251e603404e831b02a218d432180050a2a19143c0875d01b20a0c15a853d17da215c015893b2e3d14f628a82b507720a0c31a8643000a19143c0875d130e143449d86992d7a14f24c3c0052b76100c00b82cd059d01a622c809d01b20c8c0e6800505060ad46d683b900d124a633a81d8921f0ff421843d387a63b223d2cf93228606cc797462f899e36ac1248de31f090e7e322839f08be118c21284550c5e143c203809d0f4a28d472b866922d6082c7908e45229118be00285150c5e027451a82b50cd2243c8b547a5a88a0244092870784460762317d4450e32048c6fa862f0a190e7e3d280230c8a105c14389290a1e0244ab78a35044615cc9da93e1291a3304383839f175124a614187a50046190c3228005056a27fc0488781056a28d420b8005125224e44c38feb153527fe32287810506008c3219283012224a64948f7b132b0a8c4ca4929824e24a22d1d28b22ad0e7e1cf85a32516335a4c3d029286a452a49cd2d70a2924a6af0869705b51e960118645082e0a0c14386690f4a28d44908567204250d489b47a5804619a40118417146a0ad412387a5153524862b981da922f0eb48a4490fa8fe2a6a485cf8306811be637c8cfa898f5c4c26384cd134e0a8409642dd84323d12097c2df05ba04bc9a748579f062fb4a2e802a908b170436b96a68f4b605c28a46698f4a19a442289871ed1211617f82fd1eed1e963d2830b9b6e40d41858f668f471d2c3ae479197ea5e2a3b0c42d086a01749be44c9a6ce13223acc15508691c3e8109487226d1c1e94691428d3718341cd466986020bec1818faa8acf09041e7832d17e51326440839d84a65e2a115d0211f26435c8a4822b22750bb617696dc859f4a5cbc5424986da2ca2123cf9722de40a448b914a840b3a54249415f808a37fc77640e58f465de204ec00500460a1c04e80e5276a088c22a845f2ffa4eec72b929103b21d2c3a4804b024a0decc0383110a1e132434d8247002d03961bd815f0046178c1438283013a115422f8249059e145c056978f073a5de432280050b920b4400b80e50cd2159c7308707040a278a383c4a7093601ec5ac4205840a335409f88448acf159c53f849919a919a668f83af174d172642d8bb9094e10fe53d8ab707422a321cec2492f1e02b4bb742cf8b42167c0fb874d06f65e3c1a542498046117c22a815f050e296a105c4cf079e24841d78eee82bf0dec04e8283050e001401185e30c3e0d1c172864508aa092421584250a1e117c31a83e5080e19a41bc83b7136e)))) (q (q (ReplayFast.packedGroup 6 0x2de4a0f86f30fa619245ad947f256a10a421b862d0776365a3b4c2b3160a0214041810f022a04440f78389050a209440d881d074208440c7836b06d20d1ca9b88c3146a00141c58b710b021ddc1be876916f2232c0b081f1129a0a6cc2d80b11e022c640738d9a8ed320442c088c30de64bdca1282b704ca1da47c1843711ae49223b4c8c32a6e0d1c1048341015e1b1c51987d30c92366a1c5c6dd25ae05dc2e882b70412232c0c5867516f22c2c37983a1050a204c1c54389800a28d4461953704fa0b241c4802b11f604b40cf8942871328d4b7e88c283df001451a88c3068e020c04282bf00565bf40f7827d86d20dac59f41ef86d609f44d182ad1b3a0acc582864b07460da43b48085068e230c51a82bf010600140158111022a043c92481ef050a4fb45858d970ae629420f7d4cb16e216043778825103a206c408942703de1b1c5bc833f129a0adc1c4427d800a28d4461834704fa171c2dc8fc084fb191413e8b4582220a2213ec085068e230c51a82bf010600ac064811101622d14141827d08d2109c69085fb0b221ae4bc94d219bf626da682c2cd1089289e18d83232f260ce45138a50866f1d4c3a588fd066d33ee3b9836b2be5030e0fa8203018533e615680be99df01fc10b87772fba027a59ec4a71dc9141659e850499db178ca74491580b63762483c0bf011d074e48a890703f6074a674c63d0045339e01e80391e19339606c8cdc99c710dc2344cdd8c8a186c5cb4cd7995e45ea082c1050d3d335604d95c928e6519a664c2ed197b3d4c8858f9e814b532ca4880a49967220c8dd4caf968a28d25f4cfc91aea2fa25a2c57716891e2600287891bd52d1672b80d90c8a15dc39883150512505c35c86b702a2054c30d8b45055a54ec2364b458c8a0a24bae9475000a20a415a8275053609dc01585910bf60174bc54abd976a295a33cc221010a020c33c461b8c8a03645a298410bca001402580d90aee510c9579475251e4a4441e941708d60a2430d953b05360d1465495bd084a2af4a9288cd02a232b61b8978a957b179402592af0aee161c55e972328f932a624985fb2a4a2af49b84bfb86f62fea652ce751cca3ba47048ee686970a041a54ca38e96389a648cdcd1125315610d810098a31dec33f4bfb946a2fce28a917a97df10346f84beda6b21d1a5e9c5b90b6a381a43fcbd310fd14961398fea870f0acc04741958cee1a7a08fc88b03da4f9a04fc369078501ce10b86cd06da36f2036c36d0ede1b3432580df042a059c2c0975328022084412881d0f7221a40f887d3030e52ec04f8525023e0e1c036807303292f9e0b397a690ff143c1fe887f1d36124a5eac775093a4f546d74bd387fa2eae3a6875b0a1e584a51bcc731a212516322846e9157398c51b435385662d0c1a9894512ca22aa4a2c2b316860d4cba2894519512d6694a917896a304b427f4923924624ea5a2c57703b52d0602e8f58866f0cdc1274ad78a363bc2564c16519492ade9ee84f0956334146764a85844207640a88153144d29feb558d8094f7118c230873094b7033c1aa415982b2415a1aac22106a91046208850f082929162f18022892f125c69645f18be24c32518d225083a3bfa26dcedb09b51a4e28a96f30a35186634986190ec528aea928394944f31546754969934e530c20a4549800a28f44b48548942b156424e8bd88bab17642ea4a0784ba3b3a4ffcf99137213848bb49e7a46a41b47ab8a3f24d5275eb60825713cd272e5d592d6938f15546bb49c58466019c01549af8bca390234dc0050d3526b68a8842f1f35215e42b9180912b16d444a499799f24b5a4cac5e52b71261e3d1850c825f1a3c09749859d260bbc1848eb292ef095c85b430382da59dc1818f8692cf38346728fb08e4f1c9c8c045d5a0fa175483f42478c0a091a4abccbd128b12646564727a0f2095c86642f585ea405c393903c911f36e4120420f841a083a0aac89302a920c639e8830908719644e6473387fa1bea389cd5f16d258b46a540a3814603e234ac4d5229918be6648ce289931d9c389446784961742155d2cb2cf10a9e10d94cd020105e61ca8db9128902a613f8ce9015205e2137c7630bf61aaa077c2a7135902fe141828701de191431e86430046117c22a83e5111e02fc35f83172a2256e415a826f0b3e02b43a689b1055509be15a92b50d7e0c5c0ed86bb267a54440028a1912da09bc23c8ac70a7a3724233426f83b60f4c1059254817f18f414380ef00461914215845f111e1afc18b81db0506190c35d933d2a22001422a8a1912da0b94adc869d068e187c15a92b504de143c05f84c90c5e3ea434a867383663d02317cbbb108e085cbf344c9a38a265c23fc84700f210fa05fc63d056a0a2c143927d0046117c0ed82e508aa191414183d3192202fc2d592d50fba1e7c23f8fef1e7111fe423843f00f23b92137c2b52ac21aec99e9511000a28644b6878114820a8c137977888cf157c8e242c798e6364a137cbb317725cc421f862f0ce50806651832281df210c1438283111e1784322863d01de117c22a959b06320f9400286bb0d12242c99e9511143225b417288c30e6609bc10084c911865ff42158ba92212437c8ba82c722c1080615a83b90f0211e45638a4105462d848c0885908fe28aa077c6350c7a191444785e110860a1c14186bb267a) (q (ReplayFast.packedGroup 6 0x192c14c460b8b2216ec305872e9133226446a488f865e374a1e6c5d925a9091e2ec824682e3171c0b84231879a08c236bc217013d100636b9704803b007420046b38ab21aca433c05f1a51204e1a38cae8f4b0f5c455419f833e34ea3d1c58d05ad083e109820e81df017c077476980022f1231bc63714891d460028eba81731a9405c46d1a76e1b42263c00513c90ede1db84c68cbf010432f4627800a276a2e6c5d70c4d09e6002827882e317340b84401801e1002395c00512511c3e002872a8dfb3f6c8c046f38bc23e422a7c5711c35149e376854f0a4d1b6e2b897e48d8b318c62e8949093e237a359c219003d047e08f94a48d2328c492e441da2b6107475c467982ee0de2331c6fd0f4a3cd40d88f9a8b3b1e8c28c44978c7e16ec2c443db8cc616721abc00101a2125c0568115021e0ab4bad8357076e05dca65840d17de55a4348804507b50d5e00082b316860da410b806b0cf20d5c4ab816528620acc368435786d24edc4b288210f720d5a33cc00105662d0c1b4821700d619e441087b91592061a24bc49700020acc5a1836d19e9125e00082b3092e2d0c035821728361ee441093b700d60acc0008b43092e085ca0d87b910421f2c03582b300022d0c24b86b3042e506c3dc88210f6a21940b38d390e6e578a359c001056601ac5a18217092e506c3dc88210cf31f2c9db8d10892f2ac447184a3092d198e4ae8d41094634f20e1c21707565f240e14089808a10ac044460f88c6008a2d6c031007639d22d5cb4914ce12a45a545a38ee61de468945818776198c24685f9125515764bb9050899b41942ef91ec87ef10fcb9884a510b50eee33180e30282023a1dcc77f17410ed60ce844508ca12f423589eb1341020ea9a92c301050e2e07f894e87130b941bd437f9f3a00d479b433f92c2126c2528c6e83ab07f40fb81d485c30c5c28d80910aea1afa147c5ad130d0a164f897c2846f157449842318462554a0ffd36f067d07be8b68a1321c107660b9833c83a7074c2d1918483a7074c8b984d722a1074e94584d3229907360e88730838f04a4a7a4199a6ce056e0cc811102b506660cc808f017e0a240e581c503a621020ccc2830502071c0cc846e82b7071c0cc846f038e4a4402180012ad208849a69557067a07640ff81991186056a0e3c005038e07340f78c9100025d6caf5884b0b8507be159808f0e76224c1dc83b5017e33941448d9904fd066602189af0002021c02c8057033233ac22f81d38ea237320ccc043135e0004043805926fe20f419e80570e7656f4a758199263202fc002846b029e288cb3a947d118656dca9283888333010c4d78001010e015c9bf85e52b7a53ac6e681a308d60ad466b8289053e32a43a58a4082b74a4494780050086056c11195b5276a169447d82092b761d340cc8ecb168d056e0e981a32522010cbad808d011e24140ce94e302b62d6457c41d38a36068e00080be83133ecc8a491430e16451a05dc28107350006056800080ab1a84266400183de0154000842722b5000600081ef022203ec20b8f372062454ca6c88350f42020c14190de810b0bbca1a4083806e54fa02ac1a303de42840f781111e6e02ec0f7910900020a0c0f790df03462d8404c8055079207bc07d841706fe074c041915300721bd42d5897a8107021408880010176068c00285e30c1e187c0f7808300d6001415982ad02f208dc1428b131822085c0c487ca850b08f41478b2f042e5eaa11bcc1d047a32820e9c099006a046c0d8822f2a910006000842b03de45ea000c1ef02223cdc0f78115021e020c04280fb082e08dc11a81d30002024c04d802b050a26d41ee88350f4202f417088fb228a06c47ce42e1aa7a37f2142c1ef22a5074e07d81d2846f03ec11b81d383a6454a11bc09921bd074e4da86f48177045408780fb022207bc05d8427010a020c4258237025600ac2148093082e3cdc8a981d3205902ee14281a303de020c042841722d6043c08a811101f608dc4258f37025600ac04980b1206200dc05d87970f0a42848ad83f722c10a160d181ef0106021420b8b45050a10ac142916b213a437c8ad8a1108aa4582142d153021e045408880fb109604ac11b802b1e6e024c81881d380721b14a6c41a38776044404181151d52043c156941f0bee17042df85b529ba537c11981ef010a105c1428289034605e496b89fd1b4605bc17081d30cf216042e88fbd071517462df85b51f2232e22c0d10319923e44447438b8e1e191412042e1810a020c08781150222537c15694dd283e170414281a3077617dc2c041a3846604ac1c581a305c11606144823308aa242a142c3bb02220a240428115055a507c2fb808329ba174401094df0c8a0a121ddc115055a53741198085021e537c041941f25e608242d980b1050616d40f786b322f50e2e119812b067225c40154389a28245f486e902d1e66325c88342859432289a0f7c0850106043c08a811103de001451a88c32a6e0d1c1b58369050a2c2c33a82090b660ce41c58389129a2de21c5c29b19ca507c50c831a871314740428115021e020c1b58369050a2c2c159811103de0e241be82ad19ca294443385730f010a161b58369010a020c0878115068e54dc46182b3160a28d400281ef07120e2c5b885810eee0a14412881d10361da401585b30ba2319c363874b0db6) (ReplayFast.packedGroup 6 0x30cc0f48c1302ee1b9c36382251046229c67786ff047630ac1a180ed01a202b408b40c1855a0acc58a8369186a1f2c412888d1282308c10b8787187200040688e51186e08a43de85930182152ca694787855a0acc58a8369186a1f2c412888d1282308c10b80c9186e2f54472878718551c065b1870117bd00ae01584c312dd1cde1228ce089f3085c0b38be70f6a1ee443288210e6e13e23c3c87d185d1b4e8b580ad1dc91b06455931312ed173e28794be87ff526c6ab416995022f3c24f8bde809b19142b8877d0d821cbca3a9437000a1b6c35b85cf0c16009ca2b8fc5293a1a742ba83ff0fa20124ac180c70b3e143c212814129d61e1c14081692b7201320b4c4671186568c36995a317525f9cba48777156a334c410810710d234bc69a816919611b4e36988571b7a356c4e38bfc8fa31b043e883ff8ae21df43229475000a1b6c35b85cf0c16009c22b859f0b4a0a240fb952507fe275e25f85168fa319143e84787a8ea17ec30546c18ae2191436d877d0b9e1b04bae89068b9f18fc2b885e50e61106600095eb015a0f5c2e180050c8618d43228b6108322cc46d38c3f1c2a173c0fd80430f0e216a20cc0ad07ae170c508841913ae28d4add86450c8602b41004a11942245aa4ebc9d7217924464888f368abb15748a94a11a0ca095c86249f1a0fa095c86849119e3a095c79445a983f6244224bc5a9092d182e2d4860a93df16a452145058b5214124f5c5a9150927962d48b5093c316a450e46198b5218620aac5a902a9191e2d4864684df16a413740a98b5202a24eec5a91ce1276e2d48bbc93b316a466749bd8b5233aa4c8c5a9132123ae2d488ea8dbf16a436f49bb8b522782449c5a9112525f62d489ee825716a4095496b8b523cfa2c4c5a90b11103e2d4840e923f16a44ec491b8b5226ea12ac5a904a9244e2d489dc80c716a403147cf8b521f3a488c5a9122521062d488408e2f16a438b47c58b521f1235ac5a90d6924362d48910921316a448649078b522422096c5a9025923fe2d488fe91f716a447d47638b521d8a104c5a90411241605f828891370a8cbe3441d883a45aa42ac4332b051fc6112878087ab353c6ae8e4f17c1082e105949907aa55dc6a942c789be0b1a3e9c5a9123609fa36bc0432549195695697848aff5244bc2985288cf17dc23342f385e20bcc7f645638566241a295ced309df5244bb744bb856e58ca244c6b70d721642117c22f0fe10b4e00982d31b4509c62d484fb04e10dfe07080df18322e3a173c3e91e0508e61778238858f13747f6429988e6020a14bc905017d06fe17d82e705fa3d920dec16b06d206f4068816b042e0accb5b97491046229c40e87f3055a5b5c325877706fe0ac40df8265052e036c3388a53058d06fe0b582b32d6e0dfc15881bd01a23944120940d07361d4c0df80db14a6364c63981b52dc906fe0b5821705665adcba488210f7203443bb82ad2dae20743f98823114e06fc50789870c9609049818299023a08ec51042c792d60b1a1bfc241037a034415996b702d61ddc10b82ad2dae5d2441087b9103a1fcc41188a7037e283c72889870c9607b40b2829705320474132823b1c3a0e6a0dfc0d10c9601fc0c3867103da187c7258296837b16a4068816b042e0accb5b97491046229c40e87f310421ee415696d70c961ddc07d824106fa01ac056810f022a247c0c386711e6e0dfc0f68f23052d05ae59683af15f5047608e83ab075e313a08ecb95075a2eba014d419103e2284412881b0f8e20743b682110afe4bc437681bd28165bfc2449299006a0f2c04d92eb0d0604746a2889b106e215470984bb01c200a4277816b0fa61e0c32a897c8297155c37681910422209440f87c7103622840de81bf281214ac9a5811d029503061598be117c62c0c1b7876f0dae208445d982117b603045ef85630dce589c3638bad02ee26f42878bc100fe33bc11d943714060d0c5d980ad1d8d26f611285a125960ab42b28e108ac72f8c5ce837b16060dbc1598be10ede1b5c41088bb30422f6cb13884d175a2f94a6585630476143c6778bc081832f8c581836f05662f843b786d7104222ecc108bdb094612744de80c117822f3c1bd8bad07fa03b4b9d89ca937b2c0c1b682190b1a0acc5f08bd528d231cc5e78bc110fa03b49fa80c9088a082a4c3c0012e6925ee002828101ae05e24b1cb6b2b4919ee33d8b3316b5212e36786e2857725ec15d89628b53212c2d4823b2a1e5e2a425c0ad1095211608d81468deb1c7c39288fc8cbb08cc2de865d108a31322e1c1111e6e212c000975b2bd65f5c087811501f61bd4141846f08d2261c02185c2930f40c48a9884b1f3a58248c4898716a236546dd46f5a0622cd48a9803921be0264a9f86f50f425b048bd88352b7637947ce84e31b2a46244d1c4fb2ab5261e7ce9031060e2d824bbc777183d25c6a488f2a92cb056c588496180b655ac000937c81e303c4247495dae1231424abc60301364c8ca3988048ce7255c0da867292af30048e2494f80f22d22317cccb0c5d2536a92846a928708446d449319b6626f426f927092530004043490bb06229f2482c2b300451e763ce83b291c742347e9400981fe00b43ca87a10102002497745ad8fd61ff42d648df883e22da2d6c68518b500be2d68f6d005e3a222e1c3490b85232eb0482629157))) (q (ReplayFast.packedGroup 6 0x1e021c9c5d1034616743a98755000a1a2c00b85fb2b762cbc056808f022a043c1c9440f883215721c9c68b0a261af47db94cb06320e4c207459d83462cbca7580ad0ba21784002863505060a1caf5808f2eb616743b18fa11356259418c868f1baa0b8c3128b47073e15e24d5d4eb011e2c6c2e146f3846e10e425382848ba317844b085d10e5202b449445d180b60a6400882831b4a226c4b0823329d6068c04780ad30a20ab4c29941f049a2d1ca0685bf0de6076c2e882e513565b0466049ab94ae231c4d544d196623fa47dc84d11fb92cc6bf684df1b8d2cbe394872303465f4c0474a2f945e41fa39bc1770e6d23fec1a983a857350641d794830571234e47f829881bb066c16488d280e301c406e94a8963b1a9c4684b19809627ba4ddc50f13752c56192834f13a12c4e18082fb1f5105e622f817895f30d8c594836117052bae111857326990f061e093f110812b3e108821b14f10f6630183d8959300c43f1496fab6e22044b740f1800a03c255ad85306ad2ac62f2868f0b792a9e7318f15006a3daa54bc03f1f292a46bc2867e950b086c4684a518a3245ea468c76d11a22672527d4912572124a523c32106f5291633483231bad24a610086be914b011414c407580ea2292460c05b053122ae29e813f04c122960229569114702b45b04765909a0a62338c7252a21122e7d4910306020bac80942e98dea286214cc9290119075e53c8aa9152e598c2454179817e0a1c674800500020acc22a83e51ca25cd4141861f068e0ab4a69809111025d0cb7a831702f229149ee858b0a1e5efc52983790eca1d2c21280db068a08ec14c884717662eec5dc88c10ce2075c45288a311761fcc48c88ab0d4e30ea14cd1af20863d0414180fb05d2469c14c90ea948b293c000820b148a1094bdb824d2e8129160008a130865290e0488f9d082b10547a74a418a3645ea484c6bf2cc63fb217fc74b0ea61d6c69f890885fb0bfc17e8fec8d2b187c7254261981e0982217c9ad085e1a52518c03f1859289e01e803b1d090dd658d83751f3928760488fa890831dcc3b68d828d2f17646f74683824e0c44a2245418222210216fc4570a810b6e16d869705bd136e92b84db0d052356191832102560cc41714683a35a491c83192590d062352509d4912e8127d618383091fd9235646a88b50fbe4c9c7178e78938f00ec1839526937702fc000843319f230324cbc4a11a4d25deb7a8b54926351fc6fb48e5a3621c2c8d646658132177c33245f583465f3220ac8e512622bfa0ffd2d7082a17d40ff4941a4ae1c3492c449f893e366a106c1672c8507c638f87250ec505fe03c820d104220943dc87a902fe07c2498c13f028a2c72472c13f02862e6243ec8b1255654d2369c0fb017e023c472828705063a44750836b01f602fc047866b1cd600dc75c809d06f60c5c3698e6910fa53f2472c0fb017e187c03e8a5704365eac3a18cfa90fb1e8441a8797106e1284253953529b23b7422a8ece90ef4dbc033802a909b015c02c89da85d348947a6803708be48848cf92a90fba1e7c174845524191f4600c8d7c8893001422447cd95162bdc3ab8ae88f1b1f6c2d8878c8d6b00c4bb244fd8d6a26ec27e87cc846f21dc11b8aeb0aa22bc226ac4d309aa3fb23e6c6ab0ec51ef602387b581b25d0a19fc33f0d891daeb89876a8f574b7c6024787959e29f22e5c8fd261516f600285bc871b0a2c1c685ca8197032c9b1474581962a9a37fc0cb0f9907c606581f08d871adc35c862486b70d6c6d145cf8d7e15d428d44819b6624c41638fe08847108c68a8bc70abe33f2211ce6f148e340a205c67d0d86283a131c425289d08a6449936683d30da45a741d59b6209020d9c69f2d76120208bc03b258a4b52014c22903d219ac08b8c3701822a4410d8773036630cc3bf8b15078601e441088250f721ea4a0d8c2f10fe143c6159847275203842a58b91020212e42b28c3918620ebc01441b3962a30dc3b980c11522086c11481e9022e4edc3de874518e64f4403c9003104a127c617854b03da04dc3d48c2b02020ff405a81b3263207545c8422986d630da0f4cc35186e2c541b78b1503d230cc0608a910b2e222c4538889117612a461b97f10e8627d20f4cc37022e030454881e9185621fc6f48c2e83d3030454887ab186d045e08b8c370ee603045488c2b01c2308c24d836b00fa52a208bc117184630dc61980c11522108c1f6840b182601f410e8771162a146c1b792c1193630ba08bc117186a196c0f48c3904520ebc9f48b90845330d49f4959d172230c47278557005107a61f08c34822f308c0608a91094e308c0608a9100fa023c77240c185660ab458a8c3506d21f2c3bb88210fca22ec0608c09022e308c03f826316da30dc18686e4822f0ab408b8c1305660ab458a8369186a1f2c41088bb03d230da08bc0c1055a30dc1bd82ad022e52440608c0905662c541b48c350f96208445d8777042e6084617963d1396265c6198bd5109a30ac94d8c38822f030415982ad162a0da461a87cb104222ec3bb8c3706f66084a658c2e81830acc1568b1506d230d43e58823114e208445d8777042e03046198c372fce608437381e9185e1d0c6098671022e308c00085cf0a1e58f43be949118721c348554117855a0acc58a8369186a1f2c41088bb186e1ddcc108c2f0182) (q (ReplayFast.packedGroup 6 0xde40ed83132596167c2d0874b0e9207cc0fa834507324b4cb73885b0299027631e80eb013904d619789c8811702fc28d924f017e022a07ac0d90121022e31b80eb19d2191431e846308aa117c55c92b51466022c2138a130ca25de40db85d30846312421d8559094a2a32045cab91466123c4d080f5251e1bcc045974081d702cc05682b30046117c3078e5129a6191422a863701d60a0c30f8203026a39041e94135815a0ab4728976f146646bc1598135072a0a161978378826b5cccb9881351771080e05980eb015a0acc011845f0c1e3944a69864508aa18dc14180ad055a39441598e410406151c3aa80e302be256c3398fa884070acc07d82031cb210e4142807f09323b747358e9101063a82101c2b314264714b75815f92b60ebc1ed40eb8f6602cc05682b30c1e0ab401186370506294ca1b93dd0c6a11541bd837903fa080c0758749000a19841cd85470fda25ccbbc831305965c4c42d88470bde01fc0af47ed81660acc011930b143227ec4c747b385663c6a337c709121113fe04889811f390ece13980f684bb19bc03f807d14d508ae126805f149d051e05f80c708d500f60228f188017524494b92d304564b2a001c7b3007a211412e80030fbe0eca001c8190f66000c271803d108a097489a81470232002c26c896b124e44ac0d183d72ab635844d184ed0a3a44bc27f8633223e426488e91330fda60f2493c11907ae44ac89781a309fe369423448198f66000c01e884504ba136489587b3000600f40a3811909c6211412e91350fbe25ac8978d610766268c1eb856506550ece6ef901884bb00f43d981470232000c26c896b026e25b44ee83b31032223c12e892710ad20661d989dd0f6625acba0425d87ae3bac7b9825d13590ece3d9803d028e04644b689dd130e282c1d98d610ad60cbc40c8ba90d1e56bc42348198d1e0b24ad78afa87671ecc01e8147023225b44ee89871416556c40c94cb06261afcbbc95230e120df41d94a0b9ac2374c6ea978b05360ba412749278626249a4eec7df13ba377c83949dd8fbe377c3d9896b20f21ecc01e8147023225b44c383d709fe068c05684690502369449149878f66000c26c87df1bbe41b24b6c7df0f66000c2718ddf20fd25ae26f80029093115c246413b82764a646a247f183220ae23bac217192636a2391c00f00320914327471d96622de234dc6490eea212233dc0ad1da518ce20b8ed30382023a233c9611421070676980ad1da60444b6088c31da607040d184670c66105caf5889b30a60ab4a0f85bf0d4918ce0e084171415119e20b851b03810b562e382d504fd0d4ea7b8e24817f02cc05f41e3955e078c250867a852f0a5c25284a716f90a5e53984a314e10156104812d00a905e65808bd70c1a2f42066c0cd1296178c05983ea819b178c05983eb050e5e2cb9a8e510bc602cc15686350c8a117c22a8bb1019a27f40bc8297118e269452b4297859228d20bcc41d228a216c1648a0e819b5bac1598913044a256c1a983db075e4512059c00102f25e2c00080d11ca20ab4322817905066144218845f08aa0334059824d122622041128297072a0c6416842979ca224ec2a1820b10ad02ce00098510862117c06683e508aa03447288987000a190c31a8179050627f4ba182971b860b2c00b85ef0166119a14bd851052e0004218845f019a05e43228607848228d48a242d184822ea214bc0010862117c0bc80d11ca20a0ca06839b13961d2455b41a587ca05c4b91417980020a5c168864508aa05e40d2863701a2296c22f869b131e000472896eb05060acc31986068d370a5c1f2800101a219140bc8005034a08941bd8379127a0b2c19046078c0e5de2319c39b1c661a6a303cbb32e622ee4bb797bb142a5d02168c297084a614451541a5834a18cc00287291c161c7439185e10002181c21982d106f5181e0d28633000a1c74391871709120dea168c0c90b1214520d2c2b3052e117c2f095110d7e0c5c0008a5b08aa00141418607034a10942318a1905a25bacb9a82ad12da25ac1bc8cc70fe22772303c001136228aa066c0cd0c0d2d1651a917a96873c7412e8e6a966b049ca2243ef8dde0fba173c2e71c690f7e30283de93a3274426742fd8ab6157c64c42ed85fa0bb23f4c7e920fd172e4be85ca966727cc014474386d61d7c1e187431b7d2cc6a0c960d28152cbe21283e313aa1642553c6bf22691a5632587f7114e4cc434a9746945f230c1bc917a9457000449540c39c2a030c61f49ab875a26aa472c8e5236527b64f68cda93e31d2c2d249eba94e4e142c949ab8746315a4b2cd87145501be1d8806e8893196c22445a983ea16a2426c17519c10bf617e8cbc86170bf418541718daa05c23d2c7a5154d21063bb88408fa3003c3e846b5807e1ad2169c02105a51fc615987f08dd31794374401d8036007235ecd671c55191e1f88d788c6300146c546259102191a24bc631092d0ed62b683b48bf727c48c341c386be070a0cac4a7032917464f595d08b0b038469140878002010c043884d0b0a4d9a2cec39304ae138c2ae456383622442207c44514650e4e517918884af3e747ba82571ef9068e67681a3011e02b41c9856312c2103a2b1c323146a462481891532c123e7220cc84d26ad0e4e05681a312ca0e4c20c85e1125110663948e0b011d0e4e1c98b2f0ac6) (ReplayFast.packedGroup 6 0x432ca1a827f12f1080e64f88350f4203ec79882030179021674483d71d7e252cbb798510c660214a1a8ea705ca4a1a277c56100020ab42778001086115861eb802e8a8b179404894551106347413f452f8d4e528a291ca510a324b4c9a08da68a3f02447ce8509861e1c02205c40b141e19f4942890289fb1904bb044f985ca3bf47358edd12a23a4226dc023064513061598b49184a344467894f30f9512feaad831314090ee628783b888cf5e4c04842ab855610ca1fdc1572dea048cbbf42f58252262c9ac42e390762502167c28f0a2900be01791ed05c602b48d782e30d060b8c6b18ee524ba3644bb7802320ca496c8928031264e1c3434287d50fb21ac43c2889d05ea43e414d985b242a0a040298f5527fe4b8c2d785ff0c02180c167922d07f611c472442f58c0a16b2171c467129500be8f6802f008a230425f802f9296419401782e323da0bd47e943d3865e449217ad76f05360a2c87c802324b60bd41cfc307235d0bd62ec92d526421f547aa87eb1162115c91642e3a3da1304171976f073e252cc2d83d30bca10cc4ca82f509f2136ca9d87b10d1623a226dc2810bca616c0118005146611ac26d866b056a574c1bc82e910ce4c2c529801b2f6e19c427e44f992960f4c011985b0502265417a81fd1ca20ad433593191c92136e017922d20ca376c92d43d3931e252a1cfc94b00465dbc8d784db0b6a16dc2dc85e52616093c14081c92f220064197827f073e0ad40a78399004623fcb0e83d2873f0e7c728935b0379136e4a5976f05024abc00784db2aea291a26dc00f2aea008c26d800f26161704011846b0dea1aea26dc00f26161704bc28e490afe158415a42e38982252c26091ed00465dbc27c832f2aea093c00d85c1111e0b8c4048289026a1d2469f839b03e603442308a7b056a514449d820b09b504d619792b9004604d433f8113056913e601185c50046053c1cb82b3235e008c14484611452395c22b847f1daa3b9c73a8e89138e3b8a260d1ed097612fe0568a108977011446044a380860a6224bc3bd104222ec438448f80ba0a62240cb051b2e128c52b444b86c22d6a21dcdcf255d10be2f180bf1c81108e5a18f3687b7010c440829887ab1ad496a43d3994a3b821d3c01900220a621d2cb8100f22bc2187d6d3027e050c5d142119cda396c7398a3f1cf9080e79881b12279070e7408eb11cbe28fc75241ad8bb22bf20c9c5c7088e1cca0bfc1fd03ee23742a24161885e3e720a6c21b04222a220a4ca271ed504ee189849481cf2fb43a381290901030620b838680df166c113401580de005204fc56d01d5027604889df1f3901be5b2821701ce353c0378d5d286e35543bc8ce517c224cc4488827013d01be0738d4f0dda1db43848b65042e03ec0a683c31042209440f87b91036228403780c117c20f541d785571662027409d960a818303445b280050cc21da467f807f030a04dc72b89210a9631cc6aa406f8eda05345b282170786207c450881d102220943e380e71a9e034463e83ad00de2f840608137073e33441d392f725b632d415b899d295a152c6aa93dd2b621d2c0a440c196ca085c1e1881d0fe6208440380c116da258c3f7806b02ca3524a018cb51a464f1c11d8259061e269a073c14d0b062f840bf8d5d075e058463e80d116ca085c0608d652c221594ace93dd1042209440e8d5b1a461d2c405881101ce080ca998165196a1f2466894530dde09943a28023051105fe5b282170ad65f946ad92490d3a31120b0cb650b062f8409e82e501220d7c090c37b1f3903ae1fe8445134100565b28adb002a35549e8836915b60054075821b00f235549db88250f52112c21d401586d204845f0801502c205fc3d388232c21048656d807906d2086c2ba8d5d0eda0f0c41088250f721ea40c98d232836061c6a481ed10fe0404047812100463ae2090cadb02c22f840c981211a45064e1b4821b0aea35743b683c310421ee403c83a519fe5ff4a0d850f1a9104861b4821b17c215d46ae876d078620744088825103620843dc807917c215d46ae80b5142e32fc2b9959d19a2337c2358d4f074610dc0c9852f284a532429181850242058c01a822e82c302d41b48adb043605fc3b683af2c22209440f881b1142070c0b08d232b3a353c59885570dda1fec04e416186d2584403c81ad02c205940b38cb51a921b741ed41c3875e086c30f80bf013a33fc6a783a52b3a348a00ac369002a1e9c41189431ab5005656d842300f20da40d5821b000a005462a802901b607b407081c31a4651fc95a8c7d0cce0fb42478cff09f235241e98447097e1df42b88489092e1cc2247cadb04360054014807918aa0384691947f07da108c1b4887f1a921dd46ad442380f20da46aa8779054e07b49e8417f95b601e41b48d5d0436108c6aa80eb276e20943d4843b030203f40bf844b82ce3524c0b82b488772b6c691847925b9108e32280b50ae2013423743db800a0e9467f850f0a1212cc3ab8d4f0aca1304235846f08965c8a1e9c3d518aa56742c2401581be0052101c18f032233446a787c9147a12ec65a414d86d22d92075cd55127e33fa04ecb312dfe147c978408b848201d2011c6450c7a02fc04e85e100461154a88808b132a145c2f683790e9e37c2045c09d0bc218f4011951108aa02fc22f89af0c1e03ac047808b06f6))))) (q (q (q (ReplayFast.packedGroup 6 0x33e067810d8002043476340cfa33246bc0898f41019e4724141845921d647140878ec70cca410a087c023228a25848218fa91626314a067c1132332187c067846f1d8e25840878115015a3ea482191452c122c4c8e58dbb13ca13648dc41138222117476380cf239104368cc8033235e107c03580b30862472499488350f4203448d78f41264a616c87540cfa332175c8d788df106a1e84035810d019e616c8e290eb08b64c947a0410daed646bc8cc8ec700664ca4416885110561e1407d919f00a65de40868471095a0fd42c684ed0a2646fa086cec7233246bcbb58033265220d43d0861f01a23d04234932521d60a6c8218ba91c9208c494340cfa502187c2a5846f021a044c06784652ed646bc8cc8ec700664ca4416885101f611c422284ad237e16344a384390e6209c46e5904303ba0a048754387804601d45d4435392c2228a17bc96116c109ee20b8b410c6507763d588bc831b3b1cbbc8ba9239246bc13d804b031a0774a48985b23960a2c875944f062e098cbd887191362115c7a0427b9d8e00c48e491af2ed6466499488350f4208c404881ab01b238947a0423185ca50d20eecec700625de45d491c9235e0634a48985b262a0a2c87591132f620bdc7a083cd08ae1f54aef91a6831b3b1c01891af233e06348e4846108a63d041c591a6831b0f5c0178075238a3b1c8cf805300622ea401191c9068e5de402581371ac61a0c39891cb22261c2c17b81dd11025bd40ab89352372048c269850d17ca21e45b48d4b115e22d40b382310fbe06349d18c7e83bb00c401191c9035603647a083530799056e0ee815b168907761c3815b00b20acc002863d085610a45118ce5055e383c39d827b0cb64f5c2498db50cbe3b2c51a81fd03ee010c3e2854b0d7e10f445981dd04560bb42ce8f2484f70acc1c3863d0e7610ac06c85831209066e4da8c9e82b7056c159863d12c20abc6d2873b0632507ca6e82890b7e0b2413f415b82b6066c02182b30e7628bc043864e8337066c04383431c7e37aa0cdca2f02b70e1c0ad80590a29056ea6582b3000a18f421584291086053c511873b08aa152c0cd842f0086056c6b5950b0635066e002863d2bf634fc0cd828104f60e640ed85912526179a22ad4cb09da18f41598387082e10a40a78a231186383c22a8789085e1434afd8d3f050256bc0ed44558c7a0acc335889302b6427c8c19159031218a440b92f4885f1e24286950b0631021e31e8a2280b30e1c043877f0c7a10bc020829900b2230c1f9867e885f10bc20582b30e761dfc31e86a50cae19fa043c2b30c7a1cec707840b085e1dfc33f889b08aa11dc0438f9d0efe18f433f8bab0cae105c9f486a51f8a07bc22d8613099a1c145d98b6083df263435e803b060e07ba266c9bf2ab605820f7c63d0cd626340f790d910d911de3bf863d0cfe195c159873b081610bc02e829900821a9222ac63d081610bc14081ce885f1dfc002863d070e0f8c21585a70cfe07d432b889b187e5ef2205c77f065318f497e405b88aa0ca4047805b011a004448a810f022a3aa4156985109264c2c3198ab50b7e50dc35281a305060c8c20591be8653023c19485172996230c2e1432988aa0ca42178481148110be2c585652e2638a492485c286531574217863330ae1e9417683290b3a095c1c98dbb20624cdc80e442f85da50d412b8393206211dc80e439f899a3632170c70d1901030631e80c120ca0a248d782e105ca0c1c1778fd32b124492170c0c10c7a496c87c90650cd62a5c01740c1a0ca0a04060423985c623920aec041085d030601780c1055e0f5c0ae894b2ede3f4ca48867b073e50d20aec0c1129605741eb80c11eaa08e420b8bb505c2391a11cc5df0c7a4974bb7925b274a2cac41a87df235e08e4892415d87ae0304157852b1c0646ba060c0ad01823d5431e802f00725a1c1ee88350fbe41948b5815d235d136e1b48fde89074b9c0d687db0b62226222fc6f5283d1156042808e885f105ca32863287d7010c3b2431f8dde24ba178c56508d50b463338b52852f02d434a40e181be0384610417982f22f3a045c6450115038e14b85aa811702fc22a80050bc6008c4fd808b01c62ae431a8a450d1e1bdc37d8fb70b01038e05f85e313f6022cacd80bf13f6136c2f180bf13f6022ca7d80bf0bc60fac4fd845f004619a407142cf9e1e2fe2136c883059d022e31e808a829b4b5c28c408b88be022c05f8023085e0c7c17883d7029a375c017414d8bea02fc0458023085e0c7c17883d7005e038e23181db08aa008c30f9615256a038c0a68aa52e1e2a3c5678482829b076c30f84a7193a2e940a6959d0eda0ebc7308c8f01fe09b2071c1db1732283c5bd8662811702fc2318455004610bc18f82f105060214045894901c6117c3aa81db072e181a045c45f00460a0c231842f063e076c478808b05a1167e56f8d030936349a245c7ad1f5d10be0118319101d0bc6011842f037f122c0df8f9d060e0bc48084585863626bc18c45838c22001a277d47f0455133627184d71f9906b638681ac87a7011446940858ac213348f6808500d603447aa90652eda252cc288ed3116e50d441a82e50fbe46bc1b8823907a5080e011894a810b00bc04283d709de03ec08895eb015a0ab4508941f099a2584c2894dd0b7e3f4c3198c9f106a1e841018da706ba) (ReplayFast.packedGroup 6 0x11a4308846f02be02c46c4405b80220ab4028985100460a24086807706f2000472883370476008c1a397350ba20cbc04d898f11025b44720804b2dea4c2c2bf8433155616fc72497b704fe11ac2a48a53009a0df41cc854b01b61bac00097351ca2174402596f501320214172805b1ec2028401689e720fa44cc93c85dd0fc5028600080fb09f1016e2ea805b010a000407d82e513ce3cb427c8ac91e39016e2ea8085000203ec17284f900b600b40bc80bd1bc2056202dc5d5010a000407d82e513ce13e4016805b1a8a41743f1911e80b703ec0d79749075e1b04412805b1712310204dc0011ca223a435d953b019207c4235407780a2004400082ad2e6a39442e885b50bca4c2c440898e80a3004403b80230512000415697351ca20de470f953b00025de4000865100465ebc04280fb05ca13e40288a3f14b10146016808500460004bd7905d20020f2c04d86032a3208b402887970f4220dc3c1889f08820464991851d0fd20c5c1898d611eea125423d407780460a2400082ad2e6a39442e880fb05ca0894bd786512ef20de470f953b0fa617f4a1b88471b321fa427c80770baa1c3402d93ff20b90046000978b00025cd472882ad014216d42df80cd0512055411285f330a2614c2e882b301f60b942118ba9025e0044126800f00322204bc9827f06320df41c888fd0f020ba446187090cc61e7405e40118b7e16d44fe82c92a7609fc0089793028e152c37a817dae62231c639412f810a0acc097815e82ab1f4c7168912825f00042118265055a50dc088841d010a0acc4ad84c1036e31ca066c0a100020ab4b9a8e510ba202cc141811330a217cc066863317521914c29808500020acc097885b044a0e541648912825f057c5d440a1821a001400b8001055a5cd472885d10142044c127930b1102432a08ac759064502861448001055a02842db827f00324c2cbc540a180020ab4144953b0142044cc28886726162924007800114a65cd472885d108d6276cbc9851512520e044e5411380025e2a050c001014104360008e511976171c2e082ad2e6a0434011828904fe00649858988821b00042e082ad1a0a0286127978a80b7559c71140018566000408680ad0142044c0e0805d00b60a62089c001015a028452b817d055a044ca6e85c2822702841568001015a043415981130eb65f1c46c805b8086016a089c0a1000202b408682b330a6016c4b094cb0a2e04ba088c08505661202050c001015a0454042842707a607ec0508357156a0b4428d97bc81430444229811507a60004213804505320e9c2c585a501421d2cc298045255e145c2db8df90a7e1142088c11507a6062c00080ad084e033402282992b1a5d6c1d38111021a0214159898308d60d5ca1b85730aca0f6c0d4838f03b20c741768b1b013a3e7420a849918ea31ac58f82b91735043608881550002044c056810d30a22832086c10d000205543198a5682fb61442e14155855a05544b880ad021a170a0aac3a70226068c086808506ae1a94a1b8d98822704340568113025f45ec0008a57118610340e04113855a25c4087c0ad2bfd043600094f0819f53c423440a1822a011414c80012eb61d6c3a685a50c5a145c2b2843b1bf1025e31d8a0081171a3417a40538116009603a9199012e410c012810d08de11a4029943505ca055404580752332025c821810d08de11a4029943516260282029c08b00ea46648218025237e18cc06780ad1f52014c8a28301239636ec26c91b909f614c2086c08b00ea46648218025004602fc8a2810d237e18cc0678fa91626314c6dd91c509b211648dc94ef09f60eeca25410d804650d417b8b12819f01d413d4097812e0d4c04540978116025c050c0ad2289025e821808b00ea4664012815d162650d2045c08b2392008c5d4408baef2187c04580a1012e0a22050c10d20862ea405085d91d8e00c48d7828121d6043c96a87d50fd620dc067953508ae469a087cfa920860b944b3830d065e2f4c8e5812f29f5043630f810c819f115c8d388b108e60a2ca48919e8143410c2ec8ec7235e4664bb588b7106a2ea4bbc87df1bbe08c405090eb0cca033c7a0410d831a410a067d28701ea259a050d7790116025e012809585360ad2045d0431d8e46bc335863d2392176404591992ed622dc41a882d105e2dec3d087df10a222746ef862925ca43ac1408f4101fe002405e828d0961022e821863d239217640a78ec7006246bc0458095055e18f48e4866b004a0a047a080ff1a8a469c39c84531c92576451e91c518e2611411b4095811618f48e4866b20863b1c01890eb1f2a06344b3408b96f645141429778810718f404540539f524b4441a87df1c5e410a012c02501a23d02012c08321d6410c01283872392176403a8ec701f62ea4bbc825930b60a6c8cf89a500a602647d480a111c24e8c3c98095012e1f740bd817d0dfe1e7c3fb80bd052604fc01440a185ca4a1c4b34099a086009403a818c8107410c0128387239201d4763802d235e03ec04c86051e465ec44708ba92ef20df414582e529222d5c8cf91130792014c15d4025a0860094857808304b23b1a041c8a3004b46bc07d80cf234e043408780251d8e04447a0846920860a0c04190ea804b46bc06791a7021a043c8cc841f004a472414190eb0c1202842bd9042821f11c42399281233d)) (q (ReplayFast.packedGroup 6 0x122600284888b57001459745a9800a25ba2d1c0012841075e00081d68b4300042e4459180021e622c5c0010f99028e00080a281a700140694589800a21da2c0c00112090cfe000833e80570014015457f800216a22bdc0050d850ffe00083fe82d300040b4425d800209722aac0050c15153e00289728a93000448543f780020fda044c00101110ed600283b4851f0014147434b80020d2a29ec00519b5141600285048a63000432342d780020b5a295c0010f45083e000820e88ff000423f451f80021892034c00100d1147600288cc89f700043ae44f980021d82137c00504dd03be00080ee85bb000416e44dd800233da266c0011bad13060008858897f000476244bd800a270224ec0051d95125e0008d1e891f0014756448180023c5a23dc001174d0986000826088f300044f14477800a1b821f4c00507d1117600288ea88b3001437d445580024dda220c0011be510fe000843e88770004563443980022a6a217c0010a7910560008e0e881b000423c4403800a16221fac00514950fce0028a1a87e300041f843d3800a12f21e5c00113a50f2600287c0877b000448f43bb800a26da1d5c001139d0e660008980802f001400b410b800a042a1cac0050d550e4600286a0871f001433a438b8002539a1c3c0050ca50d7e000971086af00045574355800258121a9c0012b450cde0008ab8863b00045684301800a16ea17ec0050b6503e600080f8856b000415a42f7800223d217ac00111e5089e000822685db000453542e9800229ca173c00115390b4e0008aa885a3000454c42bb80022a5215cc001153d0ace0008aa2855b000453042a980022aca14cc00114c90a4e0028590851b0004549428580022b4a13fc00114d109ee0008a7684e30004577423780022aea11ac001158908ce0008a668463000455f422d80022b8a114c001150108960008ade8443000456e421980022b520eec00115c107660008aec839f000455241c180022ab20dec001158506be0008ad8831b000452f418b800229e20c1c00114e105fe0008a6c82bf00045314159800229d20aac00115ed051e0008a5c825f0004545411f80022a1a08ec00114f9044e0008af28223000457a410d80022a0a07dc001151903d60008ae481db000455040d180022b9a061c00114dd02ce574800181a20002008c4252f6d0006000801106f502961af8f848003029400084171482000420b80a5022100060688000810b31cc28f40018002047c07a400180020ab407d810d01ea02cc05282b3046a099451a808501da044cb99938f012202741f283e31f3a5d241738b33103a171c32587f3052a08ec11e80c3023a3ad2042c0f5021a03ec51a80b3014a021415986bf028e04bc048851f013a19a424e8f1117360bf463941478d7e00041568e51014a4a0c8bd85152f162ea496b8913044206f2097c00104420d546598b350b05047e059828882270004a01410d821a03ec51a410d81ea03ec0528bf319ca000406880b3014a147cb9a917b18e6152c9ef84250e6251d4374850c81f7034400840f594ae029452040e9966a4a0a06dd36f2502100c20840a581a200441568113044a000472898512f7e03a407a841d01b616844898517148632fc05240f5810a0acc52b8b050932366a074c0db0226000452988670b7e16d4b9a8225055a394448989fd01d25efcc2880b32c7a132c0bf845108d5036e089800114a6219c11282ad1ca2244cc2880db17ea10cc2fb8233044a00041f2854f05a624f206dc113000261440088a35083a15cc521408f8002023a066c31701e9026e03c809a8193032431e8a2881930334020863d0192105c41482b308b618ac62882811136036c11485a9085202b41f98257163607ba06dc041091e10b2066c0c9055e18ac1bd8790819320a42b880c910521dec15980cd0036118419480c10c5605743198993067e53d40339779060e238a066c0c910521dec31e84610652053c48d863281933394414854b016a1dec159856b065203043158acb0f0e1b140c88a570b465222058c62b06f5028631e895c8137047caf2409988ca27dc23740978d4e1b346ee4077812e342467e85531a29016e68b877300ee2f2402d80151696295c09f860d013a258c7ce8d0702ca32acb2992d719865d0caab83a10f6e012c89b84dd229101de68b8b4b06de345c00a805b169601dc68c86a722f6145c28d82171b7a026436783a3075a32ac661965318c9026611180150d4e2d2c02d83bd042e36f424b881d103e1cf465587f3114223e40bb94cb0aa608ec685819d2b3a082467993c70542309a03bc8130aea290202dcb4b00ee346402d85751792008c0138d0b002a155409f83472db21edca4e8cc280b72d2c6888219002a01dc68c805b00460d1c68b851b136628dc9db8fcb0c1a152c2a688211792341c3988d0b0306161ca1f8cab098612fa03bc347002a01dc6888559146d01de68b83471696085c04c82230ae64f8466183a3002a1a9c06c807681330054b558bc880b7319402d8bc900a60eb46728d1880ef00549da85751a1634642a988d080b731941d5801518ca05140d58a1c80a3008cbc5401180025cd472885d1055a0434008802305120144c28805b00ee16d42db8867049e4c2c197801904fe0e643aa8493055101de000985100460014793843105120acc0428053039e) (q (ReplayFast.packedGroup 6 0x2aac27883f700a505b61bc8030822b5de4ba0885b17661a44269921881771ab41799134808f053c05d4031808e0124018808701b2031c0b6877f0796230c51a8da3156204520b6c04708ae0304018805f02da28ccbc5416d86d6168a02fc0090895011e018978b1c9a011c2188a56808f5e2c7268632806300c4157978b010e0364440824c80630abc5f880311d720324230841d01b245147ce863d08360f8c49482010cd20624136403180625e2c726828107be5e2c726816d175200c415780c914321afc12790cb0f22036442d4031af160abc06480470062286435f824f26160c5400c80871b4500c6bc58e4d055e0a04018930b01b22202018c16d17525e2c75c80c90cd616fc2e085f30bee093400c805f049603640ea832d281a124c228835b03a600c40d6435b819215e43bf83ca849b011c12680c706b50f7e8c48f9d07be138c8a941ad8c7a461a018d0d91676455c8118687006206b220dc549036a1bf21efc08b1d7218f433586690836107c81a8e832046401c810870d07bd107e335841f22ae120c89b441fa90e107c060441ba2aa40cc20d94868897110424f8d9687f7365c252844084db2cb403c82d28267241c3c540558c7a04cc34c9681141216f46a3805483ff070cac98210814b02942258f8483331a9c62240079ac607fc0cc978b0016001c2b796d083ff0664524400783325e2c19b800b07f60244a2a81ff288a561c00341ffa8aa552c0098127025207fc21885e504d90fee0cc978b062a16ac009801b02a207fc2e282530bee0fea2e2c315127107fe0ff92968b570664bc583370b56055cb42804b0b020a6c5fa45ab801615be15a829b0bb506660568198807300e451c4419a2a60c3675c841922f502360468983066d03e6385830d01f11066215808e808b10ac022841916220364c0340f989c203e21d9c3b3056908363b386cd041a219445c44438f72110a054c61501510c3e187839913e64c146b4431d81220c722b1c77113d515064519778872b18f41ca451d9c8605521d4c63d0fcd0c7e1d4831e85e318f4178451386da1dd2285c645172d141651e896489df03cc39b40698c7a01a206dc06701b5073632281cc89bf18f463844af8c7a343a251c63d28390f2e31e867e829f18f40a743bf9376002a0a5c3af02950eae005938e86ff0dfc21f4395872a18c2142c36d183505d61b4900281f317649d1878d27fd014615780f8802f0f2c1d5400b801602fc28d400b8c8618d414180bf011e128c005817702ea191402882530bf2141450c8284801702fc251800b3066142c36a801680170efc01186350c86002a142c64512760a12251c0bf0a26023c011895f14a11266b01835509522742154c62f05510a16011831b040702fc1e481a304061afc142863d0932020c011808f1449126657c84a706bd0c761cc8fa8850b0a1430f8c5f063a08d40de8ca704650c76681821b0ade3402142c1110c7a187c14282d118d2133410d959d18c2154c66292f0850b008cb358a57050a245c68d42858c7a016c01195d50da608d2088c80f0c7a0fa405f831d0b721914011849909460d7c8c486a9050a0442251c63d0c3e129c24d821b0ade350224cc63d0c3e11ec653856f043608ca224c2850222126c6a04285894e1264142443d8f9e10421ffcc6d0c1a31aa19dc35f09fd095619d825487d302fc011808f12950f2605f808f004629221dfc023059f023cbc542bfa52e13ba115c2272fb208220b4c42928fd04c665d87030525042e46a820881fb0e643374085a2f620e48bd8227055e18f40a78a230012030433584172f1610a41ed810b01fa02142ae410b8ef21dcc1678b7f14fe0ffa07ed78b07b63e744768541050237e44918397026207ba042cc171f3a0b5c3d280fd07ba136426f8835010a1f7c1728fad0e4e270c81540fd875600a40b489110aba17ec07e81b11b3e3e341df40b98c7a00247268431074e3694157941f29ba16fc05c8df0803b158c5b040098cb60074004810b045622942198e4d22f628bc51a82bf07ca1122115c10b0cb600742e2815b11da18f4c22865b18a24e3a085c009011302b42198e4d1255008631e8a230cb6613c0248a0905fa0b2c7268344801318f432d9845029e288c6288021003a11c4060866b082e042c2128089263236d4a3f8515087a07f40fb8453088a111c1f288492e2611241e487b11bea082c2d5822b25ae0d1c1bd82e524fa3fa41f484a31ebe03fc0048853095d128e7af8079075612bc09f88530f4238921f4c63d0cd63be47478f951d3d042e31e98451446196c628801d0a2a10f41fe86931b6a02b40ad88ed17fe11ba010c65b003a128c194810b0e921d2c32d801d0a3a012c1f184490042048c0948127086628bc1ad834506f6358c519840107d1147621a810b86521dfc3a5865b003a145421e83fd025256fc28e810b00961a4a2e3ce4d06851716bc582af17e9170e5a7814980f208d204ac2a30569022e51886b5029100060008094800b001404540838002020a0ccc001033116ee000878681c7000407145b980025852167c001059d122e000848a8b6f0004455426d800a09b22cfc0010b3d0576000815c874b00041d24193800a064a2d9c0011a6516be00088fe807b000401e406f800201ba27fc00109fd16b600289ec83c700040f141a5800a069202ac00500a9) (ReplayFast.packedGroup 6 0x8406080090896005c28a80210056005c004843326de24aa015c3d700d602b420c4017802e0084015842b084e326a015c01702ee0084043802b0866171c00b8021005610cc010840502ee42ec965800f0c7a11ac1f183e5029e0044004822700aa269c41f80ab0b1205c41db402b802e003c010863d08d60f8c1f2808700221094113802b06f6018424a89d5140658647b187390729018601083e5002e10940088227131e00ae6f88177001e18f4235814f010e0d0c4e58c890a7e018c015401780220304007806106f20c347ce842310ae462407f84e1002d01861eb806b06f21062008c2af00c228bc9f480210a2a13b407d842507ae004406080090896106403081ab082e032407f80bd0f2e1e1412d824f0bd20fe48ad40618042053c00893e9018200240308011004203ec1f183e527d2109428a94cb1be2272c2b684771912130c1258a088023008404380fb27d2003c056808906f618ac18983171bd6076c2298d0d06f20d14008811481130dec07d8021011210940a793e90c7a003c00483790a2a5a74bdb81770b021ce423596592e260c8424a80ef137902260448020822b008468689b081f7008431e800f08d20024237856d015f5494144403781fe393a010c0af006e008452040af94ae00841fd80c0806f00dc1bc404381f65eba01bc0430042003c31e803708d20abc0578313029e18ac14480d50f62366472a83aa815f18f4007803708d211bc02180210512184439c82c90f922404282857925120ca201bc0210a3602b405780371256114c010851b008618ac06a8e4d081e5b9c03b926e806f00dc010851b018202b4007863d08d6152c08a874f14665b9c2d188ef129e08c208ac0210a361c82057c0210a3602b4197892a806f010c05680210a360c94172800f0c7a19ac0578e671d1a3bcc08a80371f2a0b2439c8e9c822b003c31e866b015e399c7468ef31d564e8c01b886d1f2a1f542d88e9d0ffa0b0c1be87388087010c047837b2f150356007863d0229010e02180d4822b0abc724828881ab0454010837b029a2d12021c14f01820454010832f008603542d1833f25020d9435f84df0ad6272c52840d58cb60f8435f40439c9a035401080c1067e28cc223865b0142045419c800f0c7a51fc24981f70512010c3e993a70902014a06ac0a1022a0cbc06080210cd2393402185a32baa122a021c00f0c7a0a241578127022a0cbc010865b081e56fc24e82d50086012c9b585230a36035208ac08f022a03041b98021195a0afc62683e117520eb4245411581820dcc010833f057e0b3a080c08f0b5e3ae207dc70d0fd100863bf8329004102ce11680b3096a162a01ac3472ef9008606093e91f8a0d4c01a802109b6040408a812f033203ea08ac49b17b204ac5eb41018452126c5e74021806a4fa41a980c11f8a00842cf80e1875e014a010c0e10936008403d813f02020a146a141019b365aaa010c02102020dac09540e18882038401081990201038609f80e102aa01fc14240e188825aaa01ad3e91f8a00d40de823704660474b678234806b12bc9f4811501c2295c1a9854915fe2f2c5e08bbf12a62e343b98da916da0a9c410881d006a04e43dc87f3030e51ac0b1822e822b295c7e2811508aa09742e1812b8d4e5fba08ad3e906a63f1408a823f00a5045652b8115169e2d34b5886a70abe0ebc4184115827e061408a96ab1a3504563dc88211b5104065ae849b04f5035696585072f3902be007863d0cd63bcc7338ed91d1a180ca8140ab815602bc1de40c9801e3cda051c98500a5011e11388d2801f003c023808e80c3112c8bd4047801e011c0ad80590012105c4768da500ba0a04060844b00c20f6c7ce4061801e01ac20c83d70c7a19ac0cd81ef106a20bc22d87df113a1c9c5b08f6f12b240ca023c0ad001d00c6199861880432d6c24d8158801f03640a78031008e0a040b6832f001e008421a8bb5072e032442d91be808f24ac007c031010e0084023877f08160f2c32c806101461044007801900ca18f41bc837b198e14f418985e70b79028e010863308620184023828127d2053c06480d70a82216c3a88a0e80c3011c3bf8031095e0a049f4840b029e008406480db026a10c4319839710b6014a023c04700423934195404780620a041c48047004210c429682af0c7a5ebc0048417004219ac06c80c7044e16cc03089e10115018630285cd1f2a4142023c03101820324023865b309e0de41bd8519040e269c501977905960fdc06a8a08808f053c06080c9008e0364bbc80d7050204ac13c8480808f0084023863301b20304064848b089e16ea023c019001e0304064848b006218f4bd780210cd601844d48e01001e0d1c2a5899100de31cc14082090a5a0d24bbc808b2ece0eb47ca899280430364230802128a207cc023840b055e00c41a380c9016a014c1a98bbb06fe211c21f807902021e9c4118da88043031c0b680490502053c060846108ae00c406480210036028c08a854705be07f4b42837b1a1a263c095884d12ed04ae1fb9778822b006c11382fd029e021c4be81a90a7a1f3c4ea837b13120c4418983a907c61b6408a40a3809205b406382fd0502053c0438031072e0cbc510402182da00c4051865b109200841bd40a3829e05b40248281018e28241c28227055e021c06080c9014604ac1fa812d1c9a)))) (q (q (ReplayFast.packedGroup 6 0x5a8c5f9400d88b615ac2b8872905125494c0b8bfa801308fc22986330aee116c2b585710e3e1ca42a5828904ca5494498947f0ed6117c0068029013a10b404885151df60ddc00481be813b01ac34e809d023a587c0de409d80b61d04c0a8c28805301ac319802900b60b443a08c068053133c21682dd27d601ac28a8efb06ee00a404e835509fd02762678771266212a4587834d2c72300a014c11301390036144952528fe099431984370d3a00342678c6318f6024c6468ba318160acc99887f50ff222ec40d88d71152321439e8efb13a24a8a006c2892a4a51fc132806b001a2f7c5c98bf90182047c99887f50f720d9c583400d841e0a24a92947f04ca10dc34e800d002a35340148d57035e4cc43fa87f91176206c454873d06ca4a8a006c2892a4a51fc132806b001a35cc61e80b901a24cc43fa87b906ce2dd2006d47f051209940358633001a016c6898231184a037c99887f50ff21ee43d4836701c60422006d47f08e20a2460b8633086e10b400687b103f607f4102400d83220514144826500d61c2434e82b70dae15f43d296ed0232093429488a9096e1cd439e873f0de202c4006932f18863054bab8b16801b1fd43fc88610f8e13ac0dd88db016e3efc0068f7e816302c4138828d03822c54406424d90e621d43dc88610f4e1fdc45384eb07ba20b4428824d04aa12b405897f904e1095606f933109560422126cc4306ce2c5a11fc453086215dc22d856b0ae21c7c392872905125494498947f0ed609340c4823f03e2146c8df9073060e24ac32a8fe2847f51fc3ad849303fa07dc9ad8255047d0936218824c849f140428a424d849a146c3dd424d8a22493a125d75b2dd9002620a96ec800f0024003408d80120232124c009061d08fe00483b2846f0024154409580120252117c00909310006004800080b7002402d40e38012038a112c0090b71084600485b6802b002400a409d801202720f1c00903c5081e00489aa83ff00241e041ef801221020eec00913bd076600485a083ab00243c041d3801216420e7c0092db1070e004834a835b002429841a7801213ea0cdc0090a39066600484dc831300242664185801212fa0bec0090be105c6004824882db002424b415b801209820a7c0090da10536004843a8273002421c4135801210ba098c009081904ae00483f0822b00241c541138012580a07fc009066d03ee00482e881df00245d240d58012312a064c009170503060048bf6817300246b840b380120772058c00903b102ae00481ce8153002459440a18012321a049c009192902260048b6e810f002459b408580122c22040c009022501be0048c9c80c700246b6406180122dda02fc0091aed01660048bfc80ab00245c24051801235ba027c0091b05011e00482b48073265c112402d8e1a014a015c00908f60024224402186021874149401780122ee4b9884a9087d00460048b04801f47b4349839e8013003c0588008801f008400483e1001e1dec251879107c60044558865d2f1500460508008801f18f400880ad004200240358419136a0f845168709082e003c335803907ba20bc44e86290bf5004601080091f8a00aa004c0210022030420b866b002e16343bf84af0796196432b800900b21e441eb83e30526011c5d5805108320324027802d01fe07ec0fa833b096204c4682885301521e84a9f90de80a3230c6828a34809f008400b877f0796196432b8009095e01643c883e30526053c00880c101fe0cecb3f8ac104b5011e0048021002e12bc02c8791010e1094a4885a703ea00d48bd40098042005c3bf83cb0cae0024007863d015a011c21a86a5086200641dc40478042005c1bc837b0efe0f2c32b8659029e00441f283e305260b3402384012dea0c82023c021002e0dec1bc877f0796196432b83e305260b34340832505ca02b4257858d029e00440608009001e18f4a888d631556035493e82f108d6011c03780511522172c027837d00a6015402f806103fe200c400879f0fb602040d8951700c63b7a040c00f0c7a3d841e68e5c80c30304007863d0cd603fc7b0897f00c20b043ff8801113a1f6c9758063879a3712030c00f1e59017e007801705e20084056927d06f60de4166868105ca0d1c2c680110182105c31e866b08f212c4059884f10a61ff43ca81ff010204fc306810c80ab00840608417001e18f4335821100aa03fc258884f10a61ff43d082c32a323e2202ac00f1e150146010801706f60de43bf83cb0cb2195c1f18293059a0f94043853d0126189c007863d001203546b195110d020c9417280ad00220304029865108fe08440e18e77100a1e6c16240478042021c00489b10555005e00882270c7a003c010801708de11a42bc8539008e02b421887cf086a11340048515133e01441044047802e0044010804717e602e40424047804200ae02f80c0802f00841f18011002e15e422980472a222f7401540478022005c2bc8047281a00aa023c0110042005c2bc845307ca00ac51d8bdd034e011c01080110012089cb7a8055053603bc4c7892512250156043978b0cf22952015c053002e152c008817c802f003c010863d08d6005c1f1959b0012035200bc02107ca053c00880c10012005c015844b2dea16a410591808057005c008822700420f94043801100120de4b68851f2e862c64150853c802f) (q (ReplayFast.packedGroup 6 0xe040cc854b09660b4c6e8966311122184272402b805612a409c8189006e605c60583fd0072066406f80910a1236ac1ba94010d82099411d853a8073036466e802b095236ac63d8041193100de254802b190a31ec30680b0805700e4015959d007a004c01b8045164a05ac57d8b23112e2cb2022c60d173e322c3f88c82806f00e410d802b2b3a00f4009876f19022fa45908c77173a31e401b89e8805700f42508c6d163e029401c860d02ce00ac158403d8026128401e980118ea143cbfe8b9b18d65b3c58f403d894e21fcace8c61094e004c02d8039141e2e642ab966b150900e63bb84a10026133c01c97fd007a143c33680450d9a0134306807305c20a42026c013165a2c7cb32959d01961bb45924045899e322c5918c7706c60106b3197ee807b133c0d5877700265ff4287803d165a2c7cb328b211646567436681e7164900f6267877700260d8cba9881f114200f4b8e860d0a2632044cd899918d60fb4036947f2cc100f60098c8b18da31dcace96633052320a01cc4a714ae133c009966b2fdd00d6267801305a63114b3182e6805731ac09e8bce804f2f2c5e1807315fd004e01585750122004c51a812080271b6ca4e877d005601342b8894509721a742ba839903ba02449ec81f703ea0d4c01a863f08ca009c397975d28ea029c30b849313b2004ca91801b06f628d447681612fce334c5d440138d3a0dec1a081bf1636133c0098161032a143c62f4035912a0c04a62402b8c8a4f640fb84b90ae20134015877d0db61adc35c872f28ea155404c842113ad00ae3228026803345ec00bc019002e068c00ec8c9008d006620b81a30856305c00b846f07d61e94056855d07ba20d43ef83a7003200ac237857104ae28443528d990b3a0e4c0e981a71c5e0dbc8184019882e068c2158c17002e11bc1f587a5015a15741ee88350f42095c4888a11074e00ac0ad844b0032437c2c1801d02690066a7e9031027a50d200bc02b015a36945b08a11034610ac2ae8c17050203640208415082e079412b8c9f106a1f7c7b780b7006a005c2cd97930db6247200bc0ad085636942ae8b61034610540f28257082e305c64f88350fbe3dbc476805714220a0406c8019002e00d40e181f30b361d54bae839b09a22eca01ac8ed00ae01042bf8da5050202b4214841703861d6c3a680350b4a116c4c6402b82d2011a00bc50f082a556a003c3d7005e115c00b80750072001c02284570092513c01e804d08c2118c015898f1c0101d601c804d000e011423080d905021a0c47881d900a501160038049289e011403a808d0f7a1612046c07501d2089203ac66906460892022c457002d00f60568075008a0c2c191803d044900e6003845701fe005e95a8046800f118c024846108ae0a041f180d9000e00e42128417011a21240a089a101e21d54bae809504160b6400b408d868e04c409a8fcb018229ec4ca938d046e0e840294039884a0134203850f011a014c01c87112446490c880847302f20e84462408da44248fc87f8473011a21f2003c3e301b20a04212842b08ae11840248007009a101c05c8053019e24a41008669079e09040b5832d06c626e2067c1572e86119c09186bb0d120d040f1918081730364140804900a602e40ab974308ce048c44086bb14321a241a0839c817324a41008669079e09040b584d5065a0d8c4ff400781b2118423180b914f65d744248135000e215c02981b508963e7205cc0d90172030609a80e1029902e61f180d9018e0a0420b845708c201244248141134203c422c85670eaa082c16c826704a6005e00b81f880330064098403983de00e205bc211026102c659382ad095202a2057c0f3008d027613b8490811b0a2c023405b969e07a402d4067852e517a02dc149046a08540338d1500b61ddc34f8b6d1042209409b87b90f52061c0f68c55016a340c09f89211799019e11a805b0952346c31c8b8a80a3085c1e188210f721e3ca544039833600e4028805504f612845ae403980720052028c21706da36a430680f500a2041c698405d8ae6395a014c05502860052009c4cf188e36f2006c009001a159c394846911da10d2006c5710a36003423080090e521c2400980d7146602344954013a3da48a48309251007e180c46d815d1769003623880090e521c240068f552452418434b9250801b0024394856b08d2179495780131ac211a42f289af001a0b94a038d2a801b11a406785e503121adc22c8a4d1255002638f87250ae2114c00482e50d72003401484470af6122420187170a2218cc78940298e52116c2b580ae801b1ca4392871f08b6002435b86b908a6003421887171c2d003622d872900121adc35c800d1c2d006622582111f390036392871f0ae2114c2b585bf0dea1c5c216851508120e9c2284009a8aa22542b585710012003401481f10032104c28086dd00ba4d5c9278189049634aa02ec4130dba1404129892a80331c9438f856b28aa002400680190ae201740338a1f0a2224aa00cc4510032246a014c4852a0256b2006c5770ae21ca4006802908b6152c14488c904e65e2cbbc834718e62eda014c453001a10d4004857102fa093c0f8400d801210a420b857708b6114c2b585710e3e1c94394800d02fa07c4483828908be549424383fd0dbe00a43d881f3121a34ac71c8199025609247f140298666) (ReplayFast.packedGroup 6 0x5fc1af95948053003c356808906ca5652007c00f19ca007e01c8147008a0212007c039003e01444488827001e487c586400f806e1ab400482e50d7e003c00f805111120134b8988610966015c2728559008a00a202bc58d02b604dc163856d24b100de356858d05ca1afc02b83fd013e00da026c6ad003e014444488bb05ca1afc004913505d61b9201bc6ad003e014444488bb006e01344e583470dc9015e28d80e324a5007e00784b305ca1afc00481370b1a1ab413d8559003e22244438861114213941eb805700de01b428d80e31b1d01be2c6815b039101b601c809f028d015e07d9713018602ec297401f84f6156401c814701f6003c25982e50d7e002409b87710b1a007c2c781df02b6038c04f9713018602ec9e194050a5d003e17286bf001204dc2c686ad001e01341a7884b117e2234028827b05ae57c2028c21d0b2e591c02a404d82be0114043400f9be24b2c28d801707fa10940ad800e80130024028804d008a0152026c04d0a56164c4488827243d0146172827b06be597a026c6ad0012156413d981500a901161b083c6801300e435680090a9a00340429815028d0036006858d02b650fc022400d90260602004c0390ee21ab4172800d0b1e222444588610f4e13ac1eb804d00ae0f5c384858d0016051c0488fcf1fa23f5428d800900a23f0c5808cd52915015e40985770a1645a40668fd0809b3fb492c8577012100363b8852b19b200341eb8fed01220734285400d8b1a038c0ad877119b20f5c02884f9001a3f8201cc7710b1a1ab417281ab028a084c2ad8dd101223fb466c88870d7e0f5c3e1803902b6038c0268fe100a3145400b890e809b0024109858d001615ac23480b503760644022c0c30952018201cc2e50d7e05140d580910cde002c7e78fd11faa146c00b8009082e39d41ec8fc2806f0d3c425400380a2000c2b0803700261afc039806f00ae0d8c267804d00da20843dc80510006011401c860d2856363c2878b9e807300dc00986bf00720144001806d07d220940228c81173a0f3c11c854b0aca4c2463c80b519c62cc2039c045012101be022809100ae133c028800300720d8c0f6847d02f6059c026803700263f3c2878c8b0cde31da036c0511c62015a028c037008a03bc009806f00ae01442674057899e02a402b804d0072086c01b8013000601b4645887f00e631d2036c003006e004c35f804500722bec0b58b212cca157c54292590aca2c9202bc6cd008a00dc009805700de00540778a352d61015e01c8a350d3e000c33b40458072086c01b8013099e07bc0368057015259940224057806e013402b836300da004c0f784cf10fe00e410d83c3104222ec03a8c772cc6246203ac21b304901b601b804d00ae133c43f8013165a322c3068c8080af00dc01c821b0026015c036806f18ea1ddcbfb8573020d01b60368037163e133c02697fd0a1e0ffa036c4cf0072086c036800300e719243af406d899e015c01b804d0072086c0b897fd0a1e005404b80a080af044401b801300da015c63a406d806e00e410d801300da01bc59687770ae6133c083975280db044402bc037002615cc35f82e3000632fc1034051ad9e0052026ca3506f60402022c0030e8500e61af82ad099e02ac00186770f9500de26781ad006e00e40228003146a4c0201cc0370ab201340228039031628d41e34039806e011400183831122209c10f800b00a20b4c0cb80d9007210dc222869b18e9014626788131b51013626780370ab623ba022c015009a03540548165099e011411780370ee223dcb3d806f19ca03ba026c4cf015600dc00a80a9009a03bc0ee8dd108862222026c037099e00540228139031202ac10e804d19ca01bc2ac86a72c8e4b1c2b188890d8e028443083fd2faa05dc286801709661a4c1eb84e4809b0d8c0544045806e133c05580a9043a0d8c04d4041802e023a01cc56d033a00e40ed403d888a4a6c38d856b1c760684075955a8073150c38c846c806f2c9c1b182b30126000c5938777006b01e4028402b80323ae2001c4cf0056000c156835f042e00d2001c02b056606243b782e7006e03b42a6800307ae0f941f1803905a6598c01e82b90d9a12d42728863117e0c1201ec13903120ff40c995bf051e12cc05884e510be1aca01cc18907c60f5c17382b30a9a04e4005861b033237440c88213110a221c43787c3007200f421b81411ba22224430854d008a06c402084e70e9a12d424683fd057101160c893910559010610981b10e1e1a7466c40038056010400182d301b2142a001c00300560b9c159803701da153409c81892cc602c410686b311ee0ae444482bb07fa21842748df08007011421b8041035600ac01b80ed05660b9c0c2800b05ee0bd43b7804d0a161afc16986ed2cc6015c33686230c42000c7a580cb0d9202f2001c13719ce13649948527106a21bc00188850d65015e376854d2412132426c88cf1036149a026c0d900810116020800b11cd010601582e7056600dc076854d00161dbc0cc8dd10322084c442888710de1f0c01c843708d202d401ec399037500e60c882b30a9a04e40c488d70a520ae425983fd1be202c411796a5057500de01582b305ce04e40058445006e11a4232856d0ad60b4c0eb8bdd038e03f201bc189027211142b381410566002c1eb83e507c60e441da83d3091e))) (q (ReplayFast.packedGroup 6 0x4142f593a30fae090a004c417011e002459e80c8805b105c0478011006a3bfc1b58eb900463bf4748804706f20a2c01d802d0012004c0ca805480770c943b98eb9050a085c7178da90faa20843f087fd0f7222ec17c81870dce3abc0b186cb065e090c74c403586d61a7400d8417011e3ae418b83131d5e105c047801b1d723a4473d803b05ca008c77e85d925aa1f6444e811b1dca38dc0048117094e39a469b82811d41006e20b808f0022004c00180150036014c1848e9080371afc77f4011882e004400ac07d00fe0022008c08f15ad003600d850f002e004c0f7806108620fb400891ed002a00340048441045a088410b83c302ce20844b1886909e9003600981ef001a0da401a400d817e10c41f68015002607bc2c68b67019200f40d98b5b256a10dc02f959d001a016201ec051066a2dea00ad1ed002607bc01e806506d6086c1e1882110d2019cb8e84f309ae19dc00a40678cee0222032c36d006900f60048441042e144c1e186770165004600b806108620fb405f801b0a1e004c008805f007a0024220851300cd00f6009850f002e02fc02f836b06a607bc1e1882111761f94bf386e70d9a00f403c817511963b3a01ecb5f0d4e2dca008c061002602fc00d850f00221104110805f0079004603080bf0036004402fc57308dd0046030801303de02fc00d850f002e004402c805f075e0cd40328d5e80bf004c0088059043607bc2c681ff104a206c02f92b5086e56743268b7b00190166585893717d5003602c800d00cb04fc0ba4059ad561c72008c01500b20044036804e80bf004c03281a7033601a4234846f094210dc2b280592816017a036d6ab019101a65eb96ab16b500f6004812f007a0202033c0b3043200f40864065802211042508d9a80c3006c05f8289084a51fc05f801b053a0a7c14d806100ca012c1f3800f148e0dec1bc82cd098d019600d842528fe0a7c14d829d017e0184212850f002e004c1f180652a4a11ac2cc859b0ae627bc00783790062291a032c6a300ca12f426596f5148e00e2032c7530e9209ba030c425002e004c686813307ca1d242cc84bd1299011650391528037001c2878017002607bc06c843106a60fb400d804524920f0c410886901c21c4a00dc061002e001c218801b0a1e004c50c931701ae03640f786bf00ca04dcba18317110227844bd859b00ce2dec3d7401b80262864287955b2fd6006cace841080cb001c2688017000e018421880c701b20a040098a190a1e166c2b2845b256a32dc208843d04d6006c03281a90eb62954bc5406181b20182033c43f02ea211a030c353002607bc06b8007018e0a040308467068e0f0c41287c7104221a41bc80912d0a067c09196f511025d0c09b80b50a1e005c21883ed00ce148406d845b2b3a1be41a9804517661c4c72781b9031e3332033c0f712d10186034800f131e0dec1bc83f313120c84165892d0bce0e3202ec0d90039015e02880570022110452b84a7249d015e02b805100ba146a02bc05106ba000c1a3815102a6230c02b851b0a2e088c35186dd299605dc4e587d10bf20e3c22e40578022014452b8441094e1584028808f157901461ae80031186015c0a8815300a2071406281cb01a60bf4057820880a301841ae800300ae054c05f9249118601441a3806725224a3cb3f804711920cf404e883d1b0a0f8c073406786ba000c02b88c3008e054c0a882bd137a0bf413a858080c30d740018057118601441a3851501b215cc0a9804704461cac4f8872280af0d74001805100ae017428a405781b2011c1a380bf119257fa028c3470022230c22080510a1e005c6cb84a90b2e222c3d388c3068e4b5c16594cb088200441df8067003a034c2778d9c80a34b5c16594cb077e326c42e840501a62322026c16f02e6034c6f5404597c62c0c11480151bd22f6a01ec13f2d560ac40b380f480730c6c9418002806f004c28d40298106158200fc319037e000a007c6690646000a006cb8700262dfa004c00904f6004c0c18159001e23ba004c159001a00240618147003e052ca0c401f801a051c1d78009018605641a98b1d001f0024061800d028e15442ab8183002609ea004c00d028e002413d800f00060ec418e400f801209ec0068147003e506440e87f3001e0a64a0687c904ca00a2007c00904f600340a39419001e0562014c15f01f60634325823d0529002600681470026083c0c180fb003e0634325815927ca08cc01482ed02b200340a38009064e42cc00183570f920a62014c56b0026002c0ad8c590079007e00f827b01f6004c0ac818327f611d413f401f801a051ca0c8159001e2b3414c400f903e22840068147063e0bb2006c00d19ca09ea006c00f001a0bb2007c0d905da004c57593b504f60a64061855302b21a9c22083ee801b0034a3d8182801b03ec006818305ae1564007815b04fe19242ca400f87460a641d68003008e0374292400d874632fc14c40098d5a0024007801f005212cc2658039006e003404496970b2d0036356800f003e00a42598009099600e401b821d0d9a09a42b192c7095215340068054806f00dc0bf403985ca0bac4098aa6806f1b3437188bf111a21ac38a84f7001a0784963827a8053007c3b88029006e087402885972772161c2a68060806f003c356897502fd00a600786ad05ca222445d8029008a) (q (ReplayFast.packedGroup 6 0x16046a88da511da0a9402a4007808e0014008800b00ae001a005c00500030004818400789b6230c1b4836b16f60e8419a97b9167d00161c480150082002c0038005002a002428d801300b615cc700400b8006001cbbc8005008e00541bc800d006e002a006c2c904e6040c7434007800a017411d834706a6002400b81cf07a100160018047002a003400f800501b2001c1888494800f000c00a8047001a007c002813b05120a7c13b865106f20d1c02681db1312152c63980070c36014427e89cd0525001e00181d52ef25ebc190803d0fd20ccc01883a50ec614cc00740058002005400d800720a200140198e90800b0004001801f2f5e006c140852d0c0a005400390512ef2105c002801d0015001614083790592001200dc379008e005400682270006007cbbc828904e60a74005813b0e6200b47d3801b0215007e00083470476011c00a800d05ae053c41087e504bd007638488da80370c84398856b2fb1005e000825e802b0004839400f800239b47048e8a8017000423f8e90800b035c06383f306f225ec0028e868003003c000800b00260b94101400f802a000401180290016003c012802b007e377c3ee879f050e0a0c05f801f1752006c21188572b9a06dca1a8ea100fa02f200ac001004600945244005af32011a000c00f004a005c20b800101ae005400f80392f16016417294350056001c230845707c621540028814802b005c20b801505ca50d4010800101ae03640638281004a014c02f801d05420de41228a09004e089c0068434804f50d4007812d22364814878824723e900760108017082e0054172943500be00945fa4015800600546b1801c8043000406b80c70502005c0078025000e115c1f1885506f60de41f985ad0bf209444e289b10a42131409481a500423664bc8400180020a240128011008d000600b841706f60b94a1a82890002017c1448001002e003c1f283e3008e09d413b8042802f003c00b801f007226bc0318058802f005c01382e5001250d402980d9001e011c1bc802f00be09144bd885b0026146c8fd402f88ae00bc95a816d007603fa013c01700060364048801c802f003c00b802705ca1614030802a804f016400bc2890012005c01382e5286a000402f40278512005c0008009001e0094023827504ee014c3288379134e00d434e83170bca013c2a781b1009a009a01ac00f004a0c8401e804b00b6328c29e40178006007400b805305de003c896401d801e383200ac0530e5a003e00e868f001e005200ec00f006a2cd4007800313ea014a00ad4770069003e00783130622005401a8007131e0094495400f802a036401a8015001e17943478047004a5e2c1518281000e118c22b801d004217e442a401d802a00d4012800f0bca0c54bc5800700a60074865929710a9003e01a80490f6a003a00ec47f00890056012806506220c4c01180470512007402987e9009e5ebc01e86511c1203e44ab974100120054009805b001a24aa00ac047053e09cc012803506f20ccc00a861b03aa00c43b185330a6e27e200ac313004a011c14e8311044e0de41668331021608ac00a853513f101960238035004a5e2c01488c8808b014c4638eb8806b011401a80030046011c0128371065e5de418388ad009e049caab95872925013e012804e808b00d41bc8025006a008c60b82e506220f543ee883301160cbcbd7805f00124ca201ac04700c60114093801707920194aab8273051200d493f4065800600941ae8ba906124622031c02b05ca0186004943480bf017c12c90b680bf00947674059804a011400b8a48808b00940018b131f3a0c1c5d4402b808a009602080250976043a012c04123f60094172808f082e50d2012c00300d6009417d808f015a00aa02ac347008e070c1b5836906a21d6c3918b3880a3004c28a404f9eea3df412c8e7a80870de41dd853c80770ebc009805a805b005c1888023005a011c00e800d092900b628d801b8012004c02d802d07d6005c28b803b008e295ca3f8eb9022a1154353801b062a286496b978b04a60a84b0089da8077166c01d402d8b3600ec016403d80865de201dc0170622008c02385ed0542007402e89e0805b004c004805b07d6011c52b8eb901c2002400b85170a92140c1c389bc8037002452b9188802f006c3df801b002e024401689bd0a061452016c51b003602440e888830016005cb7785b3053a0a2200dc091003600b400581ea805b024400d8013040607aa00dc017000e10940148e410b6a006c0168091288a11ac111887b11f500b61eb802f0036005c2128029166a012c13180072b76000c07f846b088a02440719841014615a403b807b0981006e00b8b350096098c21295bb0006114c3a780e4802f0dec016801b002e10c201ac28101a60b6c17f8722805b006c05f8017000e2cd414480390022151200dc0910036001ca2281250a3615cc383401b811e000c00d85cf005a008c1ac873100a60eb402d402d811e33942e780030606016c6d38eb923121abc12e401b8ae6146a00ac5392fb1004614d978a8013005420b808f005a004400483691d720de4192801b0046085c00981ef008e0a2c17289551dfa3a4411d803d0076013c01a8154807b0da410b83c310421ee45f3822d006a018a01dc0231dfa269c18980530e1a3bfa01ac21706d2255425383c500e2) (ReplayFast.packedGroup 1 0x180050012295c000400580460012001c0bf000600141ae80008007000c0028047000e006402b84db00160a6c1398b61074209f2005c415008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37930 : (runProg 6 (evenMask 217) (s37930,get4 s37930 0) p37930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h32 h38 h44 h52 h76 h82 h84 h86 h88 h94 h96 h102 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37930 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R (R (R Z7185 u52 52) u82 82) u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),Z4640,(R (R Z7763 u52 52) u116 116),(R u79 Z750 79)⟩,⟨Z1798,(R Z5192 u124 124),Z1798,Z1798⟩,⟨(R u49 Z2705 49),(R Z6474 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z163,Z3749,Z7294,Z163⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4761 u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2002,(R Z5571 u106 106),Z2002,Z2002⟩,⟨Z2912,(R Z6751 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R Z374 u24 24),Z4020,(R (R Z7486 u52 52) u116 116),(R Z374 u24 24)⟩,⟨Z1302,(R Z4913 u76 76),Z1302,Z1302⟩,⟨Z2223,(R (R Z5772 u106 106) u124 124),Z2223,Z2223⟩,⟨(R u127 Z3164 127),(R Z6884 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4344 u106 106),(R (R Z7682 u52 52) u116 116),(R Z587 u44 44)⟩,⟨Z1456,(R Z5053 u76 76),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5871 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7067,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R (R Z7227 u82 82) u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4672 u106 106),(R (R Z7791 u52 52) u116 116),(R u79 Z786 79)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5465,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2755,Z6563,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R (R Z7340 u52 52) u116 116),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),Z4821,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2040,Z5595,Z2040,Z2040⟩,⟨Z2968,(R (R Z6790 u52 52) u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z426 1),(R Z4068 u76 76),(R Z7612 u104 104),(R u1 Z426 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4972 u76 76) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2312,(R Z5819 u106 106),Z2312,Z2312⟩,⟨Z3211,Z6919,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z657 79),(R Z4414 u124 124),(R (R Z7705 u94 94) u104 104),(R u79 Z657 79)⟩,⟨(R u32 Z1503 32),Z5110,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2502 u104 104),Z6007,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3380,(R Z7118 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R (R Z7244 u82 82) u94 94),(R u65 Z62 65)⟩,⟨Z935,(R Z4704 u124 124),Z7814,Z935⟩,⟨(R Z1896 u38 38),Z5502,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2797 86),Z6667,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3864,(R (R Z7374 u52 52) u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z1256,Z4865,Z1256,Z1256⟩,⟨Z2121,Z5668,Z2121,Z2121⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6833 u94 94),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z474,(R Z4118 u76 76),(R (R Z7638 u44 44) u94 94),Z474⟩,⟨Z1390,(R Z5001 u76 76),Z1390,Z1390⟩,⟨Z2342,Z5836,Z2342,Z2342⟩,⟨(R u63 Z3239 63),(R (R (R Z6989 u52 52) u94 94) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z696,(R Z4464 u124 124),(R (R Z7725 u44 44) u94 94),Z696⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z5150 u106 106),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u113 Z2531 113),Z6147,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3445,Z7144,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R (R (R Z7273 u44 44) u82 82) u104 104),(R u65 Z127 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R Z4737 u76 76),(R Z7833 u44 44),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R u102 Z1968 102),Z5546,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2847 127),(R Z6720 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3903,Z7432,(R u15 Z309 15)⟩,⟨Z1286,Z4891,Z1286,Z1286⟩,⟨Z2155,(R Z5700 u124 124),Z2155,Z2155⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6863 u104 104),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z512,Z4172,(R (R Z7664 u52 52) u116 116),Z512⟩,⟨(R u32 Z1407 32),(R (R Z5037 u76 76) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2369 u38 38),Z5853,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3261 127),(R (R Z7034 u52 52) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4510,Z7744,(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),(R Z5175 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2572 113),Z6326,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3498,(R Z7163 u44 44),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R (R Z7191 u82 82) u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z4648,Z7768,(R u79 Z757 79)⟩,⟨Z1808,(R Z5424 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6490,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3760,Z7301,(R Z189 u76 76)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4765,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2019,(R Z5575 u124 124),Z2019,Z2019⟩,⟨(R u113 Z2940 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4032,(R (R Z7575 u52 52) u116 116),(R Z378 u24 24)⟩,⟨Z1306,(R Z4918 u76 76),Z1306,Z1306⟩,⟨Z2238,Z5779,Z2238,Z2238⟩,⟨Z3177,(R Z6894 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z591 u44 44),Z4354,(R (R Z7686 u52 52) u116 116),(R Z591 u44 44)⟩,⟨(R Z1469 u31 31),Z5088,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5883,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,Z7099,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R (R Z7231 u82 82) u104 104),(R u65 Z32 65)⟩,⟨Z811,Z4682,(R (R Z7798 u44 44) u104 104),Z811⟩,⟨Z1853,(R Z5471 u124 124),Z1853,Z1853⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6610 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R (R Z7346 u94 94) u104 104),(R u65 Z232 65)⟩,⟨Z1168,Z4825,Z1168,Z1168⟩,⟨Z2050,Z5613,Z2050,Z2050⟩,⟨Z2978,Z6812,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),(R Z4076 u76 76),(R Z7618 u44 44),(R u65 Z441 65)⟩,⟨(R Z1363 u31 31),(R Z4976 u76 76),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2317,Z5823,Z2317,Z2317⟩,⟨Z3220,(R (R Z6929 u52 52) u116 116),Z3220,Z3220⟩⟩,⟨⟨Z669,Z4420,(R (R Z7712 u94 94) u104 104),Z669⟩,⟨Z1510,Z5114,Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z6026,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R (R (R Z7125 u52 52) u94 94) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R (R Z7250 u82 82) u104 104),(R u65 Z68 65)⟩,⟨Z962,Z4712,(R (R (R Z7820 u52 52) u104 104) u116 116),Z962⟩,⟨(R u102 Z1901 102),Z5517,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z6680 u44 44) u52 52) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3874,(R Z7388 u44 44),(R u86 Z285 86)⟩,⟨Z1262,Z4877,Z1262,Z1262⟩,⟨(R Z2131 u106 106),Z5683,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3019 63),(R Z6838 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z482,Z4138,(R Z7642 u94 94),Z482⟩,⟨(R u32 Z1395 32),(R Z5017 u76 76),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2347,(R Z5840 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R (R Z6998 u52 52) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z706,Z4484,(R (R (R Z7730 u52 52) u94 94) u116 116),Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5154,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z6162,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,(R (R Z7149 u52 52) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3719,(R (R Z7278 u44 44) u82 82),Z139⟩,⟨Z1038,(R Z4743 u76 76),Z7839,Z1038⟩,⟨(R (R u102 Z1973 102) u104 104),Z5550,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2855,Z6727,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),(R Z3976 u76 76),(R Z7440 u94 94),(R u79 Z328 79)⟩,⟨Z1290,(R Z4896 u124 124),Z1290,Z1290⟩,⟨(R Z2159 u44 44),(R Z5707 u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6868 u104 104),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z525 15),Z4180,(R Z7669 u104 104),(R u15 Z525 15)⟩,⟨(R u32 (R u20 Z1411 20) 32),(R (R Z5041 u76 76) u106 106),(R u32 (R u20 Z1411 20) 32),(R u32 (R u20 Z1411 20) 32)⟩,⟨Z2378,(R Z5858 u124 124),Z2378,Z2378⟩,⟨(R u63 Z3266 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4568,(R (R Z7749 u44 44) u104 104),(R u15 Z732 15)⟩,⟨(R u102 Z1757 102),Z5179,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2594,(R (R Z6339 u52 52) u116 116),Z2594,Z2594⟩,⟨Z3515,(R (R Z7167 u52 52) u116 116),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7215 u82 82),(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4658 u106 106),(R Z7776 u104 104),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1814,Z5431,Z1814,Z1814⟩,⟨(R u113 Z2733 113),(R Z6519 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3764,(R Z7321 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1145,(R Z4806 u106 106),Z1145,Z1145⟩,⟨(R Z2027 u104 104),(R Z5579 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R (R (R Z6761 u52 52) u82 82) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4040,(R Z7584 u94 94),(R u88 Z391 88)⟩,⟨Z1317,(R Z4953 u76 76),Z1317,Z1317⟩,⟨(R (R Z2289 u106 106) u124 124),Z5783,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3197,(R Z6905 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),(R Z4364 u124 124),(R (R Z7690 u94 94) u104 104),(R u15 Z622 15)⟩,⟨Z1491,(R Z5095 u106 106),Z1491,Z1491⟩,⟨(R Z2476 u44 44),Z5931,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3326,Z7106,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R (R (R Z7235 u52 52) u82 82) u116 116),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4692,(R Z7803 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5489 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u102 Z2787 102),(R (R Z6634 u44 44) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R Z7351 u94 94),(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),(R Z4842 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2056 u38 38),(R Z5630 u124 124),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2987,Z6816,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z450 65),(R Z4098 u76 76),Z7629,(R u65 Z450 65)⟩,⟨Z1370,(R Z4981 u76 76),Z1370,Z1370⟩,⟨Z2326,Z5827,Z2326,Z2326⟩,⟨(R Z3228 u94 94),(R Z6975 u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z688,(R Z4442 u106 106),(R (R Z7716 u94 94) u104 104),Z688⟩,⟨Z1519,Z5128,Z1519,Z1519⟩,⟨(R u49 Z2518 49),(R Z6082 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R Z7130 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R (R (R Z7254 u52 52) u82 82) u116 116),(R u1 Z91 1)⟩,⟨(R Z966 u84 84),Z4720,(R (R Z7825 u44 44) u104 104),(R Z966 u84 84)⟩,⟨Z1923,Z5522,Z1923,Z1923⟩,⟨(R u63 Z2823 63),Z6698,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3879,(R (R Z7395 u52 52) u116 116),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1268,(R Z4881 u124 124),Z1268,Z1268⟩,⟨Z2141,(R Z5690 u106 106),Z2141,Z2141⟩,⟨(R u63 Z3036 63),Z6847,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z491,Z4150,Z7648,Z491⟩,⟨(R u32 (R u20 Z1399 20) 32),(R (R Z5029 u76 76) u106 106),(R u32 (R u20 Z1399 20) 32),(R u32 (R u20 Z1399 20) 32)⟩,⟨Z2352,(R (R Z5845 u106 106) u124 124),Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R (R Z7017 u44 44) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z715,Z4494,(R Z7736 u44 44),Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5166,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R Z7154 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z148,Z3735,(R (R Z7283 u44 44) u82 82),Z148⟩,⟨(R Z1048 u22 22),(R Z4747 u76 76),(R Z7845 u44 44),(R Z1048 u22 22)⟩,⟨Z1977,Z5563,Z1977,Z1977⟩,⟨(R (R Z2881 u24 24) u52 52),Z6738,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z341 79),Z3992,(R (R Z7450 u52 52) u116 116),(R u79 Z341 79)⟩,⟨Z1294,Z4900,Z1294,Z1294⟩,⟨Z2209,Z5764,Z2209,Z2209⟩,⟨(R u63 Z3138 63),(R (R (R Z6875 u44 44) u52 52) u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4188,(R Z7673 u44 44),(R u79 Z551 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5045 u76 76) u124 124),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u102 Z2388 102),Z5863,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3270 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4586,(R Z7754 u44 44),(R (R u15 Z741 15) u31 31)⟩,⟨Z1771,Z5184,Z1771,Z1771⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z7175 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3604,(R (R Z7222 u44 44) u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R Z4664 u106 106),(R (R Z7784 u52 52) u116 116),(R u15 Z765 15)⟩,⟨Z1819,Z5446,Z1819,Z1819⟩,⟨(R u113 Z2744 113),(R Z6551 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3792,(R (R Z7329 u52 52) u116 116),(R u1 Z200 1)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4816,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2036,Z5583,Z2036,Z2036⟩,⟨(R u113 Z2958 113),(R (R Z6776 u52 52) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4048,(R Z7592 u44 44),Z406⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4964 u76 76) u124 124),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5787,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3201,(R (R Z6910 u82 82) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R Z4393 u106 106),(R (R (R Z7694 u52 52) u94 94) u116 116),(R u79 Z646 79)⟩,⟨(R Z1496 u94 94),Z5105,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2492,Z5982,Z2492,Z2492⟩,⟨Z3373,Z7112,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z7239 u82 82) u94 94),(R u1 Z42 1)⟩,⟨(R Z889 u22 22),Z4700,(R Z7808 u44 44),(R Z889 u22 22)⟩,⟨Z1885,(R Z5493 u106 106),Z1885,Z1885⟩,⟨(R u102 Z2793 102),(R Z6655 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z268 u22 22),Z3858,Z7360,(R Z268 u22 22)⟩,⟨Z1236,Z4860,Z1236,Z1236⟩,⟨Z2104,Z5643,Z2104,Z2104⟩,⟨Z3009,(R (R Z6826 u52 52) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z463,(R Z4108 u76 76),(R Z7634 u94 94),Z463⟩,⟨Z1381,(R (R Z4989 u76 76) u124 124),Z1381,Z1381⟩,⟨Z2330,Z5832,Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z692,Z4454,(R (R (R Z7720 u52 52) u94 94) u116 116),Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5135,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6110,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,(R (R Z7134 u52 52) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R (R Z7265 u82 82) u104 104),(R u65 Z116 65)⟩,⟨(R u20 Z973 20),(R Z4730 u124 124),(R Z7829 u104 104),(R u20 Z973 20)⟩,⟨(R u102 Z1958 102),(R Z5530 u124 124),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2837 127),Z6710,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3883,Z7426,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1280,(R Z4885 u106 106),Z1280,Z1280⟩,⟨Z2145,Z5694,Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z6858 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4162 u106 106),Z7656,(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1403 20),(R Z5033 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2360,(R Z5849 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3256 127),(R Z7027 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4502,Z7740,(R Z721 u94 94)⟩,⟨(R Z1733 u38 38),Z5171,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2548 49),(R (R Z6282 u52 52) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R Z7158 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3741,(R (R (R Z7287 u52 52) u82 82) u116 116),(R u20 Z158 20)⟩,⟨(R u86 Z1057 86),Z4754,(R (R Z7852 u52 52) u116 116),(R u86 Z1057 86)⟩,⟨Z1989,(R Z5567 u106 106),Z1989,Z1989⟩,⟨(R (R Z2885 u24 24) u52 52),Z6744,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z349,Z4002,(R (R (R Z7471 u52 52) u104 104) u116 116),Z349⟩,⟨Z1298,(R Z4906 u76 76),Z1298,Z1298⟩,⟨(R Z2214 u44 44),(R Z5768 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),Z6879,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4322,(R Z7678 u44 44),(R Z562 u76 76)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R Z5049 u76 76) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R Z2397 u106 106),Z5867,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7058,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4632,(R Z7759 u44 44),(R u79 Z745 79)⟩,⟨Z1789,(R Z5188 u124 124),Z1789,Z1789⟩,⟨(R u113 Z2636 113),(R Z6450 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R Z7180 u82 82),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R Z7186 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4642 u124 124),Z7765,(R u79 Z751 79)⟩,⟨Z1799,Z5418,Z1799,Z1799⟩,⟨(R u49 Z2706 49),(R Z6476 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z174,Z3756,(R Z7296 u94 94),Z174⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4762,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2003,Z5572,Z2003,Z2003⟩,⟨(R u49 Z2920 49),(R Z6752 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z375,(R Z4022 u106 106),(R Z7567 u94 94),Z375⟩,⟨Z1303,(R (R Z4914 u76 76) u106 106),Z1303,Z1303⟩,⟨Z2224,(R Z5773 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3165 127),Z6885,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4348,Z7683,(R Z588 u44 44)⟩,⟨Z1464,(R (R Z5054 u76 76) u124 124),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5872 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R (R Z7079 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R Z7228 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z4676,(R (R Z7794 u52 52) u116 116),(R u79 Z788 79)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5466 u106 106),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2764,Z6566,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),Z3826,Z7341,(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),Z4822,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2047,Z5597,Z2047,Z2047⟩,⟨Z2971,Z6808,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z434 65),(R Z4070 u76 76),(R (R Z7613 u44 44) u104 104),(R u65 Z434 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4973 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2313,(R Z5820 u106 106),Z2313,Z2313⟩,⟨Z3214,Z6920,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z658 79),(R Z4416 u124 124),(R (R Z7707 u44 44) u94 94),(R u79 Z658 79)⟩,⟨(R u32 Z1504 32),Z5111,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2503,(R Z6011 u44 44),Z2503,Z2503⟩,⟨Z3392,(R (R Z7121 u94 94) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R (R (R (R Z7245 u52 52) u82 82) u94 94) u116 116),(R u65 Z63 65)⟩,⟨Z943,Z4706,(R (R Z7815 u52 52) u116 116),Z943⟩,⟨Z1897,(R Z5504 u124 124),Z1897,Z1897⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6670,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3866,Z7375,(R u102 Z277 102)⟩,⟨Z1257,(R Z4866 u124 124),Z1257,Z1257⟩,⟨Z2122,Z5669,Z2122,Z2122⟩,⟨(R Z3016 u106 106),(R (R Z6834 u44 44) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z475,(R Z4120 u76 76),(R Z7639 u94 94),Z475⟩,⟨Z1392,(R Z5013 u76 76),Z1392,Z1392⟩,⟨Z2343,(R Z5837 u124 124),Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R Z6991 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z697,Z4466,(R (R Z7726 u44 44) u94 94),Z697⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5151,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2532 113),(R Z6150 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z7145 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R (R Z7274 u82 82) u104 104),(R u65 Z128 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),(R Z4738 u76 76),(R (R (R Z7834 u44 44) u52 52) u116 116),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨(R u102 Z1969 102),Z5547,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2849 127),Z6721,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3946 u106 106),(R Z7434 u94 94),(R u15 Z314 15)⟩,⟨Z1287,(R Z4892 u124 124),Z1287,Z1287⟩,⟨Z2156,Z5702,Z2156,Z2156⟩,⟨(R Z3094 u44 44),(R Z6865 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4174,Z7665,(R u15 Z517 15)⟩,⟨(R u20 Z1408 20),(R (R Z5038 u76 76) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2372 u38 38),(R Z5855 u124 124),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3263 127),(R Z7037 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4512,(R (R Z7745 u52 52) u116 116),(R u15 Z728 15)⟩,⟨(R u102 Z1750 102),(R (R Z5176 u106 106) u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2573 113),(R Z6330 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3500,(R (R (R Z7164 u44 44) u52 52) u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R (R Z7195 u82 82) u104 104),(R u1 Z12 1)⟩,⟨Z758,(R Z4652 u106 106),Z7770,Z758⟩,⟨Z1809,Z5427,Z1809,Z1809⟩,⟨(R u113 Z2727 113),(R Z6495 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3761,Z7303,(R Z190 u84 84)⟩,⟨Z1129,(R Z4766 u124 124),Z1129,Z1129⟩,⟨Z2022,Z5576,Z2022,Z2022⟩,⟨(R u113 Z2943 113),(R Z6758 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4034,Z7577,(R Z379 u24 24)⟩,⟨Z1307,(R (R Z4919 u76 76) u124 124),Z1307,Z1307⟩,⟨Z2240,Z5780,Z2240,Z2240⟩,⟨Z3194,(R (R Z6898 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z618,Z4356,Z7687,Z618⟩,⟨(R Z1470 u31 31),Z5090,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5895,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,(R Z7100 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7232 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4684,(R Z7799 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1859,(R Z5481 u106 106),Z1859,Z1859⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6618 u52 52) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R (R Z7348 u44 44) u94 94),(R u65 Z233 65)⟩,⟨Z1181,(R Z4831 u106 106),Z1181,Z1181⟩,⟨(R Z2051 u38 38),Z5614,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2979,(R Z6813 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),(R Z4084 u76 76),(R (R Z7620 u52 52) u116 116),(R u65 Z446 65)⟩,⟨(R Z1364 u31 31),(R (R Z4977 u76 76) u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2318,Z5824,Z2318,Z2318⟩,⟨(R Z3225 u94 94),Z6931,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z671,Z4422,(R (R (R Z7713 u44 44) u94 94) u104 104),Z671⟩,⟨(R u32 Z1512 32),Z5115,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2510 49),Z6030,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R Z7127 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R Z7251 u82 82),(R u65 Z70 65)⟩,⟨Z963,(R Z4714 u124 124),(R Z7822 u104 104),Z963⟩,⟨(R u102 Z1905 102),Z5518,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),(R Z6682 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3875,(R (R (R Z7389 u44 44) u52 52) u116 116),(R u102 Z286 102)⟩,⟨Z1264,Z4878,Z1264,Z1264⟩,⟨(R Z2133 u106 106),Z5684,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3023 63),Z6842,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z483,Z4140,(R Z7645 u104 104),Z483⟩,⟨(R u20 Z1396 20),(R Z5018 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2348,(R Z5842 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z7000,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,(R Z4486 u106 106),(R (R (R Z7731 u52 52) u94 94) u116 116),Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5155 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z6166,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,Z7151,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3722,(R Z7279 u82 82),Z141⟩,⟨(R Z1044 u22 22),(R (R Z4744 u76 76) u106 106),(R (R Z7840 u52 52) u116 116),(R Z1044 u22 22)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5559 u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2859,(R (R Z6728 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3978,(R (R (R Z7441 u52 52) u94 94) u116 116),(R u79 Z331 79)⟩,⟨Z1291,Z4897,Z1291,Z1291⟩,⟨(R Z2162 u44 44),(R Z5761 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3124,Z6870,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z530 15),(R Z4182 u124 124),(R (R (R Z7670 u52 52) u104 104) u116 116),(R u15 Z530 15)⟩,⟨(R u32 (R u20 Z1412 20) 32),(R Z5042 u76 76),(R u32 (R u20 Z1412 20) 32),(R u32 (R u20 Z1412 20) 32)⟩,⟨(R u102 Z2382 102),Z5859,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3267 63),(R Z7043 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4574,(R Z7750 u104 104),(R u15 Z734 15)⟩,⟨(R Z1762 u106 106),(R Z5181 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2607 49),Z6342,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3517,Z7169,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z7216 u82 82) u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R Z4660 u106 106),(R Z7778 u104 104),(R u15 Z762 15)⟩,⟨Z1815,(R Z5436 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2738 113),(R (R (R Z6522 u52 52) u94 94) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z194,Z3765,Z7322,Z194⟩,⟨(R (R Z1150 u24 24) u31 31),Z4809,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2028 u104 104),Z5580,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6763 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4042 u124 124),(R (R (R Z7585 u52 52) u94 94) u116 116),(R u88 Z393 88)⟩,⟨Z1318,(R Z4954 u76 76),Z1318,Z1318⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5784 u124 124),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3198,(R (R Z6906 u82 82) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),Z4366,(R Z7691 u94 94),(R u15 Z634 15)⟩,⟨Z1492,Z5098,Z1492,Z1492⟩,⟨(R Z2477 u44 44),Z5939,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3352,(R Z7107 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7236 u82 82),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4694,Z7804,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5490 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u86 Z2788 86),(R (R (R Z6642 u52 52) u104 104) u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z244,Z3848,Z7356,Z244⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4845,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2083,(R Z5633 u106 106),Z2083,Z2083⟩,⟨Z2989,Z6817,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z452 65),(R Z4100 u76 76),(R (R Z7630 u52 52) u116 116),(R u65 Z452 65)⟩,⟨Z1371,(R Z4983 u76 76),Z1371,Z1371⟩,⟨Z2327,Z5828,Z2327,Z2327⟩,⟨(R Z3229 u94 94),(R Z6977 u44 44),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z689,(R Z4444 u106 106),(R (R Z7717 u94 94) u104 104),Z689⟩,⟨(R Z1525 u22 22),(R Z5131 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2524 49),(R (R Z6090 u52 52) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z7131,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R Z7256 u82 82),(R u1 Z92 1)⟩,⟨(R Z967 u84 84),(R Z4724 u124 124),(R (R Z7826 u44 44) u104 104),(R Z967 u84 84)⟩,⟨(R u102 Z1955 102),(R Z5525 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2824 63),(R (R Z6702 u52 52) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3880,(R (R Z7396 u52 52) u116 116),(R u86 Z290 86)⟩,⟨Z1273,Z4882,Z1273,Z1273⟩,⟨Z2142,(R (R Z5691 u106 106) u124 124),Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R (R Z6853 u52 52) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z502,Z4151,(R (R Z7649 u52 52) u116 116),Z502⟩,⟨(R u32 Z1400 32),(R Z5030 u76 76),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2354,(R Z5846 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3253 127),(R Z7018 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4496,Z7737,(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5168,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R (R Z6214 u44 44) u82 82),Z2541,Z2541⟩,⟨Z3467,(R (R (R Z7155 u52 52) u104 104) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,Z3737,(R (R (R (R Z7284 u44 44) u52 52) u82 82) u116 116),Z152⟩,⟨(R u86 Z1051 86),(R Z4748 u76 76),(R (R (R Z7846 u44 44) u52 52) u116 116),(R u86 Z1051 86)⟩,⟨Z1978,(R Z5564 u124 124),Z1978,Z1978⟩,⟨(R (R Z2882 u24 24) u52 52),Z6740,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z343 79),Z3993,(R Z7461 u104 104),(R u79 Z343 79)⟩,⟨Z1295,(R Z4901 u124 124),Z1295,Z1295⟩,⟨(R Z2210 u44 44),Z5765,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6876 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4314,Z7674,(R u79 Z555 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5046 u76 76),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u102 Z2389 102),(R Z5864 u124 124),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7049 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4622 u106 106),Z7755,(R u79 Z742 79)⟩,⟨Z1782,(R Z5185 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2633 113),(R Z6430 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z7176 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7223 u82 82),(R u65 Z25 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R (R Z4666 u106 106) u124 124),Z7786,(R u32 (R u15 Z766 15) 32)⟩,⟨Z1822,(R Z5447 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2745 113),(R (R Z6558 u52 52) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R Z7332 u94 94),(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),Z4818,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2037,(R Z5584 u124 124),Z2037,Z2037⟩,⟨Z2961,Z6783,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),(R Z4050 u76 76),(R (R Z7594 u52 52) u116 116),(R u1 Z414 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4966 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5788 u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3203,(R (R Z6912 u44 44) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z647 79),(R Z4395 u106 106),(R Z7696 u94 94),(R u79 Z647 79)⟩,⟨(R Z1497 u94 94),Z5107,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2493,Z5991,Z2493,Z2493⟩,⟨Z3375,Z7114,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R (R Z7240 u82 82) u94 94),(R u1 Z43 1)⟩,⟨Z917,(R Z4701 u124 124),(R (R (R Z7809 u44 44) u52 52) u116 116),Z917⟩,⟨(R Z1892 u38 38),Z5498,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2794 86),Z6658,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3860,Z7361,(R (R Z270 u22 22) u38 38)⟩,⟨Z1241,(R Z4861 u106 106),Z1241,Z1241⟩,⟨Z2107,(R Z5645 u124 124),Z2107,Z2107⟩,⟨(R (R Z3012 u106 106) u124 124),Z6827,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z470,(R Z4110 u76 76),(R Z7635 u94 94),Z470⟩,⟨Z1382,(R (R Z4995 u76 76) u106 106),Z1382,Z1382⟩,⟨Z2331,(R Z5833 u124 124),Z2331,Z2331⟩,⟨(R u63 Z3235 63),(R Z6986 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z693,Z4456,(R Z7722 u94 94),Z693⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z5136 u124 124),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2528 113),Z6118,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3436,Z7136,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,(R (R Z7267 u44 44) u82 82),(R u65 Z117 65)⟩,⟨(R u20 Z978 20),(R Z4732 u124 124),(R (R (R Z7830 u52 52) u104 104) u116 116),(R u20 Z978 20)⟩,⟨(R u102 Z1959 102),Z5531,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2840 127),Z6713,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3885,(R Z7427 u104 104),Z300⟩,⟨Z1282,(R Z4886 u106 106),Z1282,Z1282⟩,⟨Z2146,Z5697,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z6859,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4164 u106 106),(R (R Z7657 u52 52) u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨Z1404,(R (R Z5034 u76 76) u124 124),Z1404,Z1404⟩,⟨Z2361,(R (R Z5850 u106 106) u124 124),Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R (R (R Z7028 u44 44) u52 52) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4504,(R Z7741 u104 104),(R Z722 u94 94)⟩,⟨(R Z1734 u38 38),(R Z5172 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2549 49),Z6302,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,Z7159,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,Z3742,(R Z7289 u82 82),Z159⟩,⟨(R u86 Z1058 86),Z4756,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1993,(R Z5568 u106 106),Z1993,Z1993⟩,⟨(R u88 Z2889 88),(R (R Z6745 u52 52) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z353,Z4004,Z7478,Z353⟩,⟨Z1299,(R Z4907 u76 76),Z1299,Z1299⟩,⟨Z2217,(R Z5769 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3154 127),Z6880,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,Z4338,(R (R (R Z7679 u44 44) u52 52) u116 116),Z567⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z5050 u76 76),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2401,(R Z5868 u124 124),Z2401,Z2401⟩,⟨(R u127 Z3292 127),Z7062,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4634,(R (R (R Z7760 u44 44) u52 52) u116 116),(R u79 Z747 79)⟩,⟨Z1791,Z5189,Z1791,Z1791⟩,⟨(R Z2645 u116 116),Z6454,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3543,(R (R Z7181 u82 82) u104 104),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,(R Z7187 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z752 79),(R Z4644 u124 124),(R (R Z7766 u52 52) u116 116),(R u79 Z752 79)⟩,⟨Z1800,Z5419,Z1800,Z1800⟩,⟨(R u49 Z2707 49),(R (R Z6482 u52 52) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z180,Z3758,Z7297,Z180⟩,⟨(R u86 Z1112 86),Z4763,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2015,Z5573,Z2015,Z2015⟩,⟨(R u49 Z2921 49),(R Z6754 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4024 u106 106),(R Z7571 u104 104),(R Z376 u24 24)⟩,⟨Z1304,(R Z4916 u76 76),Z1304,Z1304⟩,⟨Z2236,Z5775,Z2236,Z2236⟩,⟨(R u127 Z3166 127),Z6889,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4350,Z7684,(R Z589 u44 44)⟩,⟨Z1465,(R Z5055 u76 76),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5875,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,Z7095,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7229 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),Z4678,(R (R Z7795 u52 52) u116 116),(R u79 Z793 79)⟩,⟨Z1846,Z5469,Z1846,Z1846⟩,⟨(R Z2775 u22 22),(R (R Z6590 u52 52) u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3828,(R Z7343 u94 94),(R u65 Z226 65)⟩,⟨(R u88 Z1165 88),Z4823,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2048,Z5609,Z2048,Z2048⟩,⟨Z2976,Z6810,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),(R Z4072 u76 76),(R (R (R Z7615 u52 52) u104 104) u116 116),(R u65 Z437 65)⟩,⟨Z1341,(R Z4974 u76 76),Z1341,Z1341⟩,⟨Z2314,(R (R Z5821 u106 106) u124 124),Z2314,Z2314⟩,⟨Z3215,(R Z6921 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z659 79),Z4418,(R Z7708 u94 94),(R u79 Z659 79)⟩,⟨Z1506,Z5112,Z1506,Z1506⟩,⟨(R Z2504 u104 104),(R (R Z6018 u52 52) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3393,(R (R Z7123 u44 44) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R (R Z7246 u82 82) u94 94),(R u65 Z65 65)⟩,⟨Z960,Z4708,(R (R Z7818 u44 44) u104 104),Z960⟩,⟨(R u102 Z1899 102),Z5509,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6674 u44 44),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u86 Z281 86),Z3868,(R (R (R Z7380 u52 52) u104 104) u116 116),(R u86 Z281 86)⟩,⟨Z1259,Z4867,Z1259,Z1259⟩,⟨Z2125,Z5671,Z2125,Z2125⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6835 u94 94),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z478,Z4130,(R (R (R Z7640 u52 52) u94 94) u116 116),Z478⟩,⟨Z1393,(R (R Z5014 u76 76) u106 106),Z1393,Z1393⟩,⟨Z2344,(R Z5838 u106 106),Z2344,Z2344⟩,⟨(R u63 Z3242 63),(R Z6996 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z702,Z4468,(R (R (R Z7727 u52 52) u94 94) u116 116),Z702⟩,⟨Z1659,Z5152,Z1659,Z1659⟩,⟨(R u113 Z2533 113),(R Z6151 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3455,Z7146,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R (R (R (R Z7275 u52 52) u82 82) u104 104) u116 116),(R u65 Z129 65)⟩,⟨Z1023,(R Z4739 u76 76),(R Z7836 u44 44),Z1023⟩,⟨(R (R u102 Z1971 102) u104 104),Z5548,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2850 127),(R Z6724 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3959,(R Z7436 u94 94),(R u15 Z317 15)⟩,⟨Z1288,Z4893,Z1288,Z1288⟩,⟨(R Z2157 u44 44),Z5704,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R (R Z6866 u52 52) u104 104) u116 116),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z518 15),Z4176,(R Z7667 u104 104),(R u15 Z518 15)⟩,⟨(R u20 Z1409 20),(R (R Z5039 u76 76) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u102 Z2376 102),Z5856,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3264,(R Z7040 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z730 15),Z4558,Z7747,(R u15 Z730 15)⟩,⟨(R u102 Z1751 102),(R Z5177 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2575 113),Z6334,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3510,(R Z7165 u44 44),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R (R Z7197 u44 44) u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z4654 u106 106),(R (R Z7773 u52 52) u116 116),(R u15 Z759 15)⟩,⟨Z1812,(R Z5429 u124 124),Z1812,Z1812⟩,⟨(R u113 Z2731 113),(R Z6511 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3762,(R (R Z7304 u52 52) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1141,Z4767,Z1141,Z1141⟩,⟨(R Z2024 u104 104),Z5577,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4036,(R (R Z7581 u94 94) u104 104),(R u88 Z382 88)⟩,⟨Z1308,(R Z4920 u76 76),Z1308,Z1308⟩,⟨Z2241,(R Z5781 u124 124),Z2241,Z2241⟩,⟨Z3195,Z6900,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z620 15),Z4358,(R Z7688 u94 94),(R u15 Z620 15)⟩,⟨(R Z1471 u31 31),Z5092,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2454,Z5903,Z2454,Z2454⟩,⟨Z3324,(R Z7102 u44 44),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R (R Z7233 u44 44) u82 82),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4688 u124 124),(R (R (R Z7800 u52 52) u104 104) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5487,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6619 u52 52) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7349 u94 94),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4834,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2052 u38 38),Z5628,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2981,Z6814,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z447 65),(R Z4092 u76 76),(R (R (R Z7624 u44 44) u52 52) u116 116),(R u65 Z447 65)⟩,⟨(R Z1366 u31 31),(R Z4978 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2319,Z5825,Z2319,Z2319⟩,⟨(R Z3226 u94 94),(R (R Z6968 u52 52) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z676,Z4424,(R (R Z7714 u94 94) u104 104),Z676⟩,⟨(R u32 Z1513 32),(R Z5120 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2511 49),Z6054,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,Z7128,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3688,(R (R Z7252 u44 44) u82 82),(R Z87 u82 82)⟩,⟨(R Z964 u84 84),(R Z4716 u124 124),(R (R Z7823 u44 44) u104 104),(R Z964 u84 84)⟩,⟨(R u102 Z1906 102),(R Z5519 u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2820 63),(R Z6686 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3876,(R (R Z7392 u52 52) u116 116),(R u86 Z287 86)⟩,⟨Z1265,Z4879,Z1265,Z1265⟩,⟨(R Z2134 u106 106),(R Z5688 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),Z6844,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z484,Z4142,Z7646,Z484⟩,⟨Z1397,(R (R Z5019 u76 76) u124 124),Z1397,Z1397⟩,⟨Z2349,(R Z5843 u106 106),Z2349,Z2349⟩,⟨(R u127 Z3250 127),(R (R Z7006 u52 52) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,(R Z4488 u106 106),(R Z7734 u104 104),Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6182 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,(R Z7152 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z146,Z3724,(R (R (R Z7280 u52 52) u82 82) u116 116),Z146⟩,⟨(R Z1045 u22 22),(R Z4745 u76 76),(R (R Z7841 u52 52) u116 116),(R Z1045 u22 22)⟩,⟨(R u102 Z1975 102),Z5560,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2862,(R Z6731 u82 82),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z335 79),Z3980,(R Z7446 u104 104),(R u79 Z335 79)⟩,⟨Z1292,Z4898,Z1292,Z1292⟩,⟨Z2189,Z5762,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R (R Z6871 u52 52) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4184 u124 124),(R Z7671 u104 104),(R u15 Z531 15)⟩,⟨(R u32 Z1413 32),(R Z5043 u76 76),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u102 Z2383 102),(R Z5860 u124 124),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7046 u82 82) u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4578,(R (R (R Z7751 u52 52) u104 104) u116 116),(R u15 Z735 15)⟩,⟨Z1765,Z5182,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6346,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,(R (R Z7171 u52 52) u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7217 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R Z4662 u106 106),(R (R (R Z7779 u52 52) u104 104) u116 116),(R u15 Z763 15)⟩,⟨Z1817,Z5439,Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R (R (R Z6523 u52 52) u94 94) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,Z7324,(R u1 Z195 1)⟩,⟨(R (R Z1151 u24 24) u31 31),Z4813,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2029,Z5581,Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R Z6768 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4044 u124 124),(R Z7587 u94 94),(R u88 Z396 88)⟩,⟨Z1324,(R (R Z4959 u76 76) u106 106),Z1324,Z1324⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5785,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3199,(R Z6907 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z643,Z4368,(R (R Z7692 u44 44) u94 94),Z643⟩,⟨(R Z1494 u94 94),Z5102,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2478,(R (R Z5943 u52 52) u116 116),Z2478,Z2478⟩,⟨Z3359,Z7108,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z7237 u82 82),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4696,(R (R Z7805 u52 52) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5491 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R (R Z6643 u52 52) u104 104) u116 116),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z247,Z3849,(R Z7357 u44 44),Z247⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4847 u124 124),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2084,(R Z5635 u106 106),Z2084,Z2084⟩,⟨Z2990,(R Z6818 u94 94),Z2990,Z2990⟩⟩,⟨⟨Z455,(R Z4104 u76 76),(R (R Z7631 u52 52) u116 116),Z455⟩,⟨Z1375,(R Z4986 u76 76),Z1375,Z1375⟩,⟨Z2328,(R Z5830 u124 124),Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z6978,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,Z4450,(R (R Z7718 u44 44) u94 94),Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5132,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6091 u52 52) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,(R Z7132 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,(R (R Z7260 u44 44) u82 82),(R u1 Z104 1)⟩,⟨Z969,Z4726,(R (R (R Z7827 u52 52) u104 104) u116 116),Z969⟩,⟨(R u102 Z1956 102),Z5528,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2826 63),(R (R Z6703 u52 52) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3881,(R Z7416 u104 104),(R u102 Z291 102)⟩,⟨Z1274,(R Z4883 u106 106),Z1274,Z1274⟩,⟨Z2143,(R Z5692 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z6856 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4158,Z7650,(R Z506 u76 76)⟩,⟨(R u32 Z1401 32),(R Z5031 u76 76),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2355,(R Z5847 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3254 127),(R (R (R Z7019 u52 52) u104 104) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,Z4498,(R (R Z7738 u52 52) u116 116),Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5169,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),(R (R (R Z6222 u52 52) u82 82) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,(R Z7156 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3738,(R (R Z7285 u44 44) u82 82),(R u20 Z153 20)⟩,⟨(R u86 Z1052 86),(R (R Z4749 u76 76) u124 124),(R (R (R Z7847 u44 44) u52 52) u116 116),(R u86 Z1052 86)⟩,⟨Z1980,Z5565,Z1980,Z1980⟩,⟨(R Z2883 u24 24),(R Z6741 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3995,(R (R Z7469 u44 44) u104 104),(R u79 Z344 79)⟩,⟨Z1296,Z4902,Z1296,Z1296⟩,⟨(R Z2211 u44 44),(R Z5766 u124 124),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3151 127),(R Z6877 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4318,(R (R Z7675 u52 52) u116 116),(R u79 Z556 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5047 u76 76),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2390,Z5865,Z2390,Z2390⟩,⟨(R u63 Z3272 63),(R (R (R Z7050 u52 52) u82 82) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4624 u106 106),(R (R Z7756 u52 52) u116 116),(R u79 Z743 79)⟩,⟨Z1787,Z5186,Z1787,Z1787⟩,⟨(R u113 Z2634 113),(R (R Z6438 u52 52) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,(R (R Z7177 u82 82) u94 94),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R (R (R Z7224 u52 52) u82 82) u116 116),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),(R (R Z4668 u106 106) u124 124),(R Z7787 u44 44),(R u15 Z767 15)⟩,⟨Z1825,Z5451,Z1825,Z1825⟩,⟨Z2750,(R (R Z6559 u52 52) u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z207 1),Z3813,(R Z7338 u44 44),(R u1 Z207 1)⟩,⟨(R u88 Z1158 88),(R Z4819 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2038,Z5585,Z2038,Z2038⟩,⟨Z2965,(R Z6788 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),(R Z4052 u76 76),(R (R Z7602 u52 52) u116 116),(R u1 Z415 1)⟩,⟨(R Z1337 u94 94),(R Z4969 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,(R Z5817 u106 106),Z2295,Z2295⟩,⟨Z3208,(R (R (R Z6914 u52 52) u82 82) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z648 79),(R Z4396 u106 106),(R Z7701 u94 94),(R u79 Z648 79)⟩,⟨Z1499,(R Z5108 u106 106),Z1499,Z1499⟩,⟨Z2499,Z5995,Z2499,Z2499⟩,⟨Z3376,(R (R Z7115 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u1 Z44 1)⟩,⟨(R u20 Z922 20),(R Z4702 u124 124),(R Z7811 u44 44),(R u20 Z922 20)⟩,⟨(R Z1893 u38 38),Z5499,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z6663 u52 52) u116 116),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3861,(R (R Z7367 u52 52) u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨Z1247,Z4863,Z1247,Z1247⟩,⟨Z2108,Z5647,Z2108,Z2108⟩,⟨(R Z3013 u124 124),Z6828,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z471,(R Z4112 u76 76),(R (R Z7636 u94 94) u104 104),Z471⟩,⟨Z1388,(R Z4998 u76 76),Z1388,Z1388⟩,⟨Z2338,Z5834,Z2338,Z2338⟩,⟨(R u63 Z3237 63),(R (R Z6987 u44 44) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,Z4458,(R (R Z7723 u44 44) u94 94),Z694⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5137,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u113 Z2529 113),Z6122,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,Z7139,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R (R (R Z7269 u52 52) u82 82) u116 116),(R u65 Z118 65)⟩,⟨(R u20 Z984 20),(R Z4733 u76 76),(R (R (R Z7831 u52 52) u104 104) u116 116),(R u20 Z984 20)⟩,⟨(R u102 Z1960 102),Z5543,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2841 127),(R Z6714 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,(R Z7429 u44 44),(R u15 Z305 15)⟩,⟨Z1283,(R (R Z4887 u106 106) u124 124),Z1283,Z1283⟩,⟨Z2153,Z5698,Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R (R Z6860 u52 52) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4168,Z7658,(R Z510 u106 106)⟩,⟨(R u32 (R u20 Z1405 20) 32),(R Z5035 u76 76),(R u32 (R u20 Z1405 20) 32),(R u32 (R u20 Z1405 20) 32)⟩,⟨Z2364,(R Z5851 u106 106),Z2364,Z2364⟩,⟨(R u127 Z3259 127),(R Z7030 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4506 u124 124),Z7742,(R Z723 u94 94)⟩,⟨(R Z1735 u38 38),(R Z5173 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2550 49),Z6310,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R (R Z7160 u52 52) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3745,(R (R (R Z7290 u52 52) u82 82) u116 116),(R u20 Z160 20)⟩,⟨(R u86 Z1059 86),Z4758,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1999,(R Z5569 u106 106),Z1999,Z1999⟩,⟨(R u88 Z2900 88),Z6746,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z357,Z4010,(R Z7479 u44 44),Z357⟩,⟨Z1300,(R Z4909 u76 76),Z1300,Z1300⟩,⟨Z2218,(R Z5770 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3162 127),(R (R Z6881 u52 52) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z576,(R Z4341 u106 106),(R Z7680 u44 44),Z576⟩,⟨Z1447,(R Z5051 u76 76),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5869 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R (R Z7065 u52 52) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4636,(R Z7761 u44 44),(R u79 Z748 79)⟩,⟨Z1796,(R Z5190 u124 124),Z1796,Z1796⟩,⟨Z2700,Z6462,Z2700,Z2700⟩,⟨Z3553,(R (R Z7183 u44 44) u82 82),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R Z7190 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z754 79),Z4646,(R (R Z7767 u52 52) u116 116),(R u79 Z754 79)⟩,⟨Z1801,Z5421,Z1801,Z1801⟩,⟨(R u49 Z2712 49),Z6486,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3759,Z7299,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4764,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2016,Z5574,Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R Z6756 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z377 u24 24),Z4028,(R Z7573 u44 44),(R Z377 u24 24)⟩,⟨Z1305,(R Z4917 u76 76),Z1305,Z1305⟩,⟨Z2237,Z5776,Z2237,Z2237⟩,⟨Z3175,Z6891,Z3175,Z3175⟩⟩,⟨⟨(R Z590 u44 44),Z4352,(R (R Z7685 u52 52) u116 116),(R Z590 u44 44)⟩,⟨Z1467,(R (R Z5056 u76 76) u124 124),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5879,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7096 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R Z7230 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4680,(R Z7797 u104 104),(R (R Z810 u76 76) u96 96)⟩,⟨Z1848,Z5470,Z1848,Z1848⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6591 u52 52) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R Z7345 u94 94),(R u65 Z227 65)⟩,⟨Z1167,(R Z4824 u124 124),Z1167,Z1167⟩,⟨Z2049,Z5612,Z2049,Z2049⟩,⟨Z2977,(R Z6811 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R Z4074 u76 76),(R Z7617 u104 104),(R u65 Z440 65)⟩,⟨Z1343,(R Z4975 u76 76),Z1343,Z1343⟩,⟨Z2316,(R Z5822 u106 106),Z2316,Z2316⟩,⟨Z3217,Z6924,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z660 79),Z4419,(R (R (R Z7709 u52 52) u94 94) u116 116),(R u79 Z660 79)⟩,⟨Z1507,(R Z5113 u124 124),Z1507,Z1507⟩,⟨(R Z2505 u104 104),(R (R Z6019 u52 52) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3395,(R Z7124 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R (R Z7247 u82 82) u94 94),(R u65 Z66 65)⟩,⟨Z961,Z4710,(R Z7819 u104 104),Z961⟩,⟨(R u102 Z1900 102),Z5515,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2806,(R (R (R Z6679 u44 44) u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3873,Z7387,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1260,(R Z4876 u106 106),Z1260,Z1260⟩,⟨(R Z2130 u106 106),(R Z5680 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,(R (R (R Z6836 u52 52) u94 94) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z480,Z4134,(R Z7641 u94 94),Z480⟩,⟨Z1394,(R Z5016 u76 76),Z1394,Z1394⟩,⟨Z2345,(R Z5839 u106 106),Z2345,Z2345⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6997,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z704,Z4482,(R Z7729 u94 94),Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5153,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R (R Z6159 u52 52) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R Z7147 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R (R Z7277 u82 82) u104 104),(R u65 Z130 65)⟩,⟨Z1037,(R Z4741 u76 76),(R (R Z7837 u52 52) u116 116),Z1037⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5549 u124 124),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2852 127),(R Z6726 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3970,(R (R Z7437 u94 94) u104 104),(R u15 Z320 15)⟩,⟨Z1289,Z4894,Z1289,Z1289⟩,⟨(R Z2158 u44 44),Z5706,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6867 u104 104),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z519 15),Z4178,(R (R Z7668 u44 44) u104 104),(R u15 Z519 15)⟩,⟨Z1410,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1410,Z1410⟩,⟨Z2377,Z5857,Z2377,Z2377⟩,⟨(R u63 Z3265 63),(R Z7041 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4564 u106 106),(R Z7748 u104 104),(R u15 Z731 15)⟩,⟨Z1754,Z5178,Z1754,Z1754⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6338 u52 52) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3512,(R Z7166 u44 44),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R (R (R Z7199 u52 52) u82 82) u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z4656 u106 106),Z7775,(R u15 Z760 15)⟩,⟨Z1813,Z5430,Z1813,Z1813⟩,⟨(R u113 Z2732 113),(R (R Z6514 u44 44) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3763,Z7305,(R (R Z192 u76 76) u84 84)⟩,⟨Z1142,Z4799,Z1142,Z1142⟩,⟨(R Z2025 u104 104),Z5578,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6760 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4038,(R (R Z7583 u44 44) u94 94),(R u88 Z385 88)⟩,⟨Z1309,(R Z4952 u76 76),Z1309,Z1309⟩,⟨Z2273,Z5782,Z2273,Z2273⟩,⟨Z3196,(R Z6901 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),(R Z4362 u124 124),(R Z7689 u94 94),(R u15 Z621 15)⟩,⟨Z1490,Z5094,Z1490,Z1490⟩,⟨(R Z2475 u44 44),Z5907,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3325,(R (R Z7104 u52 52) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R Z7234 u82 82),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4690,(R Z7802 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1866 u104 104),(R Z5488 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u86 Z2783 86),Z6626,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R (R (R Z7350 u52 52) u94 94) u116 116),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4836 u124 124),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2053 u38 38),Z5629,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2984,(R (R Z6815 u52 52) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4096 u76 76) u106 106),(R (R Z7627 u52 52) u116 116),(R u65 Z449 65)⟩,⟨Z1369,(R Z4979 u76 76),Z1369,Z1369⟩,⟨Z2321,(R Z5826 u124 124),Z2321,Z2321⟩,⟨(R Z3227 u94 94),(R Z6971 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z685,Z4440,(R (R (R (R Z7715 u52 52) u94 94) u104 104) u116 116),Z685⟩,⟨(R u32 Z1516 32),Z5126,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2514 49),Z6078,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,Z7129,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3689,(R Z7253 u82 82),Z88⟩,⟨(R Z965 u84 84),Z4718,(R (R (R (R Z7824 u44 44) u52 52) u104 104) u116 116),(R Z965 u84 84)⟩,⟨Z1911,Z5520,Z1911,Z1911⟩,⟨(R u63 Z2821 63),(R (R Z6691 u52 52) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3878,Z7393,(R u102 Z288 102)⟩,⟨Z1267,Z4880,Z1267,Z1267⟩,⟨Z2135,(R Z5689 u106 106),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R (R Z6845 u52 52) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z485,Z4144,(R Z7647 u44 44),Z485⟩,⟨Z1398,(R Z5020 u76 76),Z1398,Z1398⟩,⟨Z2351,(R Z5844 u106 106),Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z7010,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,Z4492,Z7735,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5165 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2539 113),(R Z6186 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3464,(R (R Z7153 u44 44) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3733,(R Z7282 u82 82),(R u20 Z147 20)⟩,⟨(R Z1046 u22 22),(R Z4746 u76 76),(R (R (R Z7843 u44 44) u52 52) u116 116),(R Z1046 u22 22)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5562,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2880 u52 52),(R Z6737 u94 94),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u79 Z340 79),Z3990,(R Z7448 u44 44),(R u79 Z340 79)⟩,⟨Z1293,(R Z4899 u124 124),Z1293,Z1293⟩,⟨Z2205,Z5763,Z2205,Z2205⟩,⟨(R u63 Z3128 63),Z6873,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4186,(R Z7672 u104 104),(R u79 Z550 79)⟩,⟨(R u20 Z1414 20),(R Z5044 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2384,Z5861,Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R Z7047 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4584 u124 124),(R Z7753 u104 104),(R u15 Z737 15)⟩,⟨Z1770,Z5183,Z1770,Z1770⟩,⟨(R Z2619 u52 52),Z6402,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3522,(R Z7173 u82 82),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R (R Z7220 u82 82) u104 104),(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4663 u106 106),(R Z7781 u104 104),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1818,(R Z5441 u124 124),Z1818,Z1818⟩,⟨(R u113 Z2743 113),Z6535,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3774,(R Z7325 u104 104),(R u1 Z199 1)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4814,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2035,(R Z5582 u124 124),Z2035,Z2035⟩,⟨(R u113 Z2956 113),(R Z6772 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4046,(R Z7590 u104 104),(R Z401 u104 104)⟩,⟨Z1330,(R Z4962 u76 76),Z1330,Z1330⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5786 u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3200,(R Z6909 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),Z4374,(R Z7693 u94 94),(R u79 Z645 79)⟩,⟨(R Z1495 u94 94),Z5103,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2479 u44 44),Z5958,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3372,(R Z7111 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R (R Z7238 u82 82) u94 94),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4698,Z7807,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R (R Z5492 u106 106) u124 124),Z1871,Z1871⟩,⟨(R u86 Z2792 86),(R Z6654 u44 44),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z249,Z3854,(R (R Z7359 u52 52) u116 116),Z249⟩,⟨Z1235,Z4848,Z1235,Z1235⟩,⟨Z2089,Z5640,Z2089,Z2089⟩,⟨Z2998,Z6823,Z2998,Z2998⟩⟩,⟨⟨Z459,(R Z4106 u76 76),(R Z7633 u94 94),Z459⟩,⟨Z1376,(R Z4988 u76 76),Z1376,Z1376⟩,⟨Z2329,Z5831,Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R (R Z6979 u52 52) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,Z4452,(R Z7719 u94 94),Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5134,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6098,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3433,Z7133,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R (R (R Z7262 u52 52) u82 82) u116 116),(R u65 Z115 65)⟩,⟨(R u20 Z972 20),Z4728,(R Z7828 u104 104),(R u20 Z972 20)⟩,⟨(R u102 Z1957 102),Z5529,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2834 127),(R (R Z6707 u52 52) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3882,(R Z7423 u94 94),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1277,(R Z4884 u106 106),Z1277,Z1277⟩,⟨Z2144,Z5693,Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z6857,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4160,Z7651,(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1402 20),(R Z5032 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2358,(R (R Z5848 u106 106) u124 124),Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R (R Z7024 u52 52) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4500,Z7739,(R Z720 u94 94)⟩,⟨Z1712,(R Z5170 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2547 49),(R (R (R Z6223 u52 52) u82 82) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,(R Z7157 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3739,(R (R Z7286 u44 44) u82 82),(R u20 Z155 20)⟩,⟨(R u86 Z1053 86),(R Z4750 u76 76),(R (R Z7850 u52 52) u116 116),(R u86 Z1053 86)⟩,⟨Z1983,(R Z5566 u106 106),Z1983,Z1983⟩,⟨(R (R Z2884 u24 24) u52 52),Z6742,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z346 79),Z4000,(R Z7470 u104 104),(R u79 Z346 79)⟩,⟨Z1297,(R Z4903 u124 124),Z1297,Z1297⟩,⟨(R Z2212 u44 44),Z5767,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z6878 u52 52) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4320,Z7677,(R u79 Z557 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5048 u76 76),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u102 Z2394 102),(R Z5866 u124 124),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7052 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4628,Z7758,(R u79 Z744 79)⟩,⟨Z1788,Z5187,Z1788,Z1788⟩,⟨(R u113 Z2635 113),(R (R Z6439 u52 52) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R Z7178 u82 82),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7226 u82 82),(R u65 Z27 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4670 u106 106),(R (R (R Z7788 u44 44) u52 52) u116 116),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1831,Z5453,Z1831,Z1831⟩,⟨Z2753,Z6562,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z211 1),Z3817,Z7339,(R u1 Z211 1)⟩,⟨(R u88 Z1159 88),Z4820,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2039,(R Z5586 u124 124),Z2039,Z2039⟩,⟨Z2966,Z6789,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z424 1),(R Z4062 u76 76),(R (R Z7609 u52 52) u116 116),(R u1 Z424 1)⟩,⟨(R Z1338 u82 82),(R Z4971 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2300,(R Z5818 u106 106),Z2300,Z2300⟩,⟨Z3209,Z6917,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z656 79),Z4408,(R (R (R Z7702 u52 52) u94 94) u116 116),(R u79 Z656 79)⟩,⟨(R u32 Z1501 32),Z5109,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2501 u104 104),Z6006,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3378,Z7117,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R (R (R Z7243 u44 44) u82 82) u94 94),(R u1 Z45 1)⟩,⟨Z934,(R Z4703 u124 124),(R (R Z7812 u52 52) u116 116),Z934⟩,⟨(R Z1894 u38 38),(R Z5501 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),Z6666,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3863,Z7371,(R (R Z272 u22 22) u38 38)⟩,⟨Z1248,Z4864,Z1248,Z1248⟩,⟨Z2109,(R Z5650 u124 124),Z2109,Z2109⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z6832 u94 94) u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z472,(R (R Z4116 u76 76) u124 124),(R Z7637 u94 94),Z472⟩,⟨Z1389,(R (R Z5000 u76 76) u124 124),Z1389,Z1389⟩,⟨Z2339,(R Z5835 u124 124),Z2339,Z2339⟩,⟨(R u63 Z3238 63),(R Z6988 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z695,Z4460,(R (R (R (R Z7724 u44 44) u52 52) u94 94) u116 116),Z695⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5149,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2530 113),Z6130,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3439,Z7143,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R (R Z7272 u82 82) u104 104),(R u65 Z126 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),(R Z4736 u76 76),(R Z7832 u104 104),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R u102 Z1967 102),(R Z5544 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2846 127),Z6718,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3895,(R (R Z7431 u52 52) u116 116),(R u15 Z308 15)⟩,⟨Z1285,(R Z4888 u106 106),Z1285,Z1285⟩,⟨Z2154,Z5699,Z2154,Z2154⟩,⟨(R Z3068 u124 124),Z6861,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4170,(R Z7660 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨(R u32 Z1406 32),(R (R Z5036 u76 76) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2367,(R (R Z5852 u106 106) u124 124),Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R (R Z7031 u52 52) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4508 u124 124),(R Z7743 u44 44),(R u15 Z726 15)⟩,⟨Z1736,(R Z5174 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2551 49),Z6318,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,Z7162,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3747,(R (R (R Z7291 u52 52) u82 82) u116 116),(R u20 Z161 20)⟩,⟨Z1075,Z4760,Z1075,Z1075⟩,⟨Z2001,(R (R Z5570 u106 106) u124 124),Z2001,Z2001⟩,⟨(R (R Z2906 u104 104) u116 116),Z6747,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z366,Z4018,(R (R Z7483 u52 52) u116 116),Z366⟩,⟨Z1301,(R Z4911 u76 76),Z1301,Z1301⟩,⟨Z2219,(R Z5771 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3163 127),(R (R Z6882 u52 52) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z586,(R Z4342 u106 106),(R Z7681 u44 44),Z586⟩,⟨Z1452,(R (R Z5052 u76 76) u124 124),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5870,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),Z7066,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4638,(R Z7762 u44 44),(R u79 Z749 79)⟩,⟨Z1797,Z5191,Z1797,Z1797⟩,⟨(R u49 Z2701 49),Z6470,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3557,(R Z7184 u82 82),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37930 ok37930)
